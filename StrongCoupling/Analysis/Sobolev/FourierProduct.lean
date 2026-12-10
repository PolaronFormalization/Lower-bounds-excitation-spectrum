module

public import MathPhys.Analysis.Fourier.Physical
public import Mathlib.Analysis.Fourier.Convolution
public import StrongCoupling.Analysis.Riesz.Transform
public import StrongCoupling.Analysis.Sobolev

/-!
# Fourier transform of a product of Schwartz functions
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory
open scoped FourierTransform Convolution ENNReal
namespace StrongCoupling.Analysis.Sobolev
local notation "E" => ℝ³

/-- Unscaled Schwartz Fourier multiplication, proved from the existing
Schwartz convolution and both inversion identities. -/
theorem schwartz_fourier_product (f g : SchwartzMap E ℂ) :
    𝓕 (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g) =
      SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (𝓕 f) (𝓕 g) := by
  have hdouble (h : SchwartzMap E ℂ) (x : E) : (𝓕 (𝓕 h)) (-x) = h x := by
    change (𝓕⁻ (𝓕 h)) x = h x
    rw [FourierTransform.fourierInv_fourier_eq]
  have hi : 𝓕⁻ (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (𝓕 f) (𝓕 g)) =
      SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g := by
    ext x
    change (𝓕 (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (𝓕 f) (𝓕 g))) (-x) =
      f x * g x
    rw [SchwartzMap.fourier_convolution]
    change (𝓕 (𝓕 f)) (-x) * (𝓕 (𝓕 g)) (-x) = f x * g x
    rw [hdouble, hdouble]
  have h := congrArg (fun h : SchwartzMap E ℂ => 𝓕 h) hi
  simpa only [FourierTransform.fourier_fourierInv_eq] using h.symm

lemma schwartz_convolution_product_integrable (f g : SchwartzMap E ℂ) (k : E) :
    Integrable (fun q => f q * g (k - q)) volume := by
  have hf : Integrable (f : E → ℂ) (volume : Measure E) := f.integrable (μ := (volume : Measure E))
  have hb : MemLp (fun q : E => g (k - q)) ∞ (volume : Measure E) :=
    memLp_top_of_bound (μ := (volume : Measure E))
      (g.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (SchwartzMap.seminorm ℝ 0 0 g)
      (Filter.Eventually.of_forall fun q => SchwartzMap.norm_le_seminorm ℝ g (k - q))
  have hi : Integrable ((fun q : E => g (k - q)) * (f : E → ℂ)) (volume : Measure E) :=
    hf.mul_of_top_right (μ := (volume : Measure E)) hb
  change Integrable (fun q : E => g (k - q) * f q) (volume : Measure E) at hi
  simpa only [mul_comm] using hi

theorem schwartz_fourier_product_apply (f g : SchwartzMap E ℂ) (k : E) :
    𝓕 (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g) k =
      ∫ q, (𝓕 f) q * (𝓕 g) (k - q) := by
  rw [schwartz_fourier_product, SchwartzMap.convolution_apply]
  rfl

private lemma physical_amplitude_square (c : ℝ) (hc : 0 < c) :
    dilationAmplitude ℝ³ c ^ 2 = |(c ^ 3)⁻¹| := by
  rw [abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hc.le 3)), ← one_div]
  exact (eq_div_iff (pow_ne_zero 3 hc.ne')).mpr (by simpa using (dilationAmplitude_sq (V := ℝ³) c hc))

lemma physicalFourier_product_integrand_integrable (f g : SchwartzMap E ℂ) (k : E) :
    Integrable (fun q => fourierIntegral f q * fourierIntegral g (k - q)) volume := by
  simpa only [schwartzFourier_apply] using
    schwartz_convolution_product_integrable (schwartzFourier f) (schwartzFourier g) k

/-- The exact physical Fourier product formula, including its coefficient A.
The ordinary integral is integrable by the preceding theorem. -/
theorem fourierIntegral_product (f g : SchwartzMap E ℂ) (k : E) :
    fourierIntegral (fun x => f x * g x) k =
      (dilationAmplitude ℝ³ (2 * Real.pi) : ℂ) *
        ∫ q, fourierIntegral f q * fourierIntegral g (k - q) := by
  let c : ℝ := 2 * Real.pi
  let A : ℂ := (dilationAmplitude ℝ³ c : ℂ)
  let H : E → ℂ := fun q => fourierIntegral f q * fourierIntegral g (k - q)
  let I : ℂ := ∫ q, (𝓕 f) q * (𝓕 g) (c⁻¹ • k - q)
  have hc : 0 < c := fourierScale_pos
  have hforward (h : SchwartzMap E ℂ) (p : E) :
      fourierIntegral h p = A * (𝓕 h) (c⁻¹ • p) := by
    have he := schwartzDilation_apply c hc (𝓕 h) p
    change schwartzFourier h p = (dilationAmplitude ℝ³ c : ℂ) • (𝓕 h) (c⁻¹ • p) at he
    rw [schwartzFourier_apply] at he
    simpa only [smul_eq_mul] using he
  have hscaled (q : E) : H (c • q) = A ^ 2 * ((𝓕 f) q * (𝓕 g) (c⁻¹ • k - q)) := by
    dsimp only [H]
    rw [hforward f, hforward g]
    rw [inv_smul_smul₀ hc.ne', smul_sub, inv_smul_smul₀ hc.ne']
    ring
  have hscale := Measure.integral_comp_smul volume H c
  rw [show Module.finrank ℝ ℝ³ = 3 by simp, ← Complex.coe_smul] at hscale
  have hleft : (∫ q, H (c • q)) = A ^ 2 * I := by
    simp_rw [hscaled]
    exact integral_const_mul _ _
  rw [hleft] at hscale
  have hA : A ^ 2 = ((|(c ^ 3)⁻¹| : ℝ) : ℂ) := by
    dsimp only [A]
    norm_cast
    exact physical_amplitude_square c hc
  rw [← hA, smul_eq_mul] at hscale
  have hAne : A ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact (Real.rpow_pos_of_pos hc _).ne'
  have hI : I = ∫ q, H q := (mul_left_cancel₀ (pow_ne_zero 2 hAne)) hscale
  calc
    fourierIntegral (fun x => f x * g x) k =
        A * (𝓕 (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g)) (c⁻¹ • k) := by
      have he : (fun x : E => f x * g x) =
          (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g : E → ℂ) := by
        funext x
        rw [SchwartzMap.pairing_apply_apply, ContinuousLinearMap.mul_apply']
      exact (congrArg (fun F : E → ℂ => fourierIntegral F k) he).trans
        (hforward (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g) k)
    _ = A * I := by rw [schwartz_fourier_product_apply]
    _ = A * ∫ q, H q := congrArg (fun z : ℂ => A * z) hI

theorem fourierIntegral_test_product (f g : Test) (k : E) :
    fourierIntegral (fun x => f.val x * g.val x) k =
      (dilationAmplitude ℝ³ (2 * Real.pi) : ℂ) *
        ∫ q, fourierIntegral f.val q * fourierIntegral g.val (k - q) :=
  fourierIntegral_product f.val g.val k

end StrongCoupling.Analysis.Sobolev

end
