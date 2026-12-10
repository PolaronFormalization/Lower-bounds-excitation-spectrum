module

public import MathPhys.Analysis.Fourier.Physical
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fourier uniqueness for exponentially integrable functions
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter
open scoped Topology

namespace StrongCoupling.Oscillator

open scoped FourierTransform ContDiff
open MeasureTheory.Measure

/-- An integrable function with vanishing Fourier integral annihilates every
smooth compactly supported function, by Fourier inversion on Schwartz tests. -/
theorem ae_eq_zero_of_fourierIntegral_eq_zero (f : ℝ → ℂ) (hf : Integrable f volume)
    (hz : ∀ k, (∫ x, MathPhys.L2.fourierPhase k x • f x ∂volume) = 0) :
    f =ᵐ[volume] 0 := by
  have hF (v : ℝ) : 𝓕 f v = 0 := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    convert hz (2 * Real.pi * v) using 1
    apply integral_congr_ae
    filter_upwards with x
    simp only [MathPhys.L2.fourierPhase, Real.inner_apply]
    push_cast
    ring_nf
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable
  intro g hs hc
  have hc' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc.comp_left rfl
  have hs' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let φ := hc'.toSchwartzMap hs'
  have hp (ψ : SchwartzMap ℝ ℂ) : (∫ x, 𝓕 ψ x • f x) = 0 := by
    have hi : (∫ x, 𝓕 ψ x • f x) = ∫ x, ψ x • 𝓕 f x := by
      simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
        Real.continuous_fourierChar continuous_inner ψ.integrable hf
    simp only [hi, hF, smul_zero, integral_zero]
  have h := hp (𝓕⁻ φ)
  rw [FourierTransform.fourier_fourierInv_eq] at h
  convert h using 1
  apply integral_congr_ae
  filter_upwards with x
  change g x • f x = (g x : ℂ) • f x
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

/-- Vanishing polynomial moments force the Fourier transform to vanish. Exponential integrability
allows dominated convergence for the Taylor polynomials of the Fourier phase. -/
theorem ae_eq_zero_of_exponential_moments (g : ℝ → ℂ)
    (hg : Integrable g volume)
    (hExp : ∀ a : ℝ, 0 ≤ a → Integrable
      (fun x : ℝ => ‖g x‖ * Real.exp (a * |x|)) volume)
    (hMomInt : ∀ n : ℕ, Integrable (fun x : ℝ => (x : ℂ) ^ n * g x) volume)
    (hMom : ∀ n : ℕ, (∫ x : ℝ, (x : ℂ) ^ n * g x) = 0) :
    g =ᵐ[volume] 0 := by
  apply ae_eq_zero_of_fourierIntegral_eq_zero g hg
  intro k
  let c : ℂ := (-k : ℝ) * Complex.I
  let term : ℕ → ℝ → ℂ := fun n x => ((c * (x : ℂ)) ^ n / n.factorial) * g x
  have ht (n : ℕ) : term n = fun x : ℝ =>
      (c ^ n / n.factorial) * ((x : ℂ) ^ n * g x) := by
    funext x
    dsimp [term]
    rw [mul_pow]
    ring
  have hi (n : ℕ) : Integrable (term n) volume := by
    rw [ht]
    exact (hMomInt n).const_mul _
  have hz (n : ℕ) : (∫ x : ℝ, term n x) = 0 := by
    rw [ht, integral_const_mul, hMom, mul_zero]
  have hnorm (x : ℝ) : ‖c * (x : ℂ)‖ = |k| * |x| := by
    simp [c, Complex.norm_real, Real.norm_eq_abs]
  have hb (N : ℕ) (x : ℝ) :
      ‖∑ n ∈ Finset.range N, term n x‖ ≤ ‖g x‖ * Real.exp (|k| * |x|) := by
    simp only [term, ← Finset.sum_mul, norm_mul]
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    calc
      _ ≤ ∑ n ∈ Finset.range N, ‖(c * (x : ℂ)) ^ n / (n.factorial : ℂ)‖ :=
        norm_sum_le _ _
      _ = ∑ n ∈ Finset.range N, ‖c * (x : ℂ)‖ ^ n / n.factorial := by
        simp only [norm_div, norm_pow, Complex.norm_natCast]
      _ ≤ Real.exp ‖c * (x : ℂ)‖ := Real.sum_le_exp_of_nonneg (norm_nonneg _) N
      _ = _ := by rw [hnorm]
  have hp (x : ℝ) : Tendsto
      (fun N => ∑ n ∈ Finset.range N, term n x) atTop
      (𝓝 (Complex.exp (c * (x : ℂ)) * g x)) := by
    have h := (Complex.exp' (c * (x : ℂ))).tendsto_limit
    simpa only [term, ← Finset.sum_mul, Complex.exp_def, Complex.exp', CauSeq.mk_apply] using h.mul_const (g x)
  have hd := tendsto_integral_of_dominated_convergence
    (fun x : ℝ => ‖g x‖ * Real.exp (|k| * |x|))
    (fun N => (integrable_finsetSum _ (fun n _ => hi n)).aestronglyMeasurable)
    (hExp |k| (abs_nonneg k))
    (fun N => Filter.Eventually.of_forall (hb N))
    (Filter.Eventually.of_forall hp)
  have hzsum (N : ℕ) : (∫ x : ℝ, ∑ n ∈ Finset.range N, term n x) = 0 := by
    rw [integral_finsetSum _ (fun n _ => hi n)]
    simp only [hz, Finset.sum_const_zero]
  have he : (∫ x : ℝ, Complex.exp (c * (x : ℂ)) * g x) = 0 := by
    exact (tendsto_nhds_unique hd (by simpa only [hzsum] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))))
  convert he using 1
  congr 1
  funext x
  simp only [MathPhys.L2.fourierPhase, Real.inner_apply, smul_eq_mul]
  congr 2
  dsimp [c]
  push_cast
  ring

end StrongCoupling.Oscillator
