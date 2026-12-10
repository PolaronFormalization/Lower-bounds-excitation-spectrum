module

public import MathPhys.Analysis.Fourier.Physical
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import StrongCoupling.Analysis.Riesz.Compatibility
public import StrongCoupling.Analysis.Riesz.Representation
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.YukawaLimit
public import StrongCoupling.Analysis.Sobolev.YukawaResolvent

/-!
# Inverse Fourier representation for the Coulomb potential

For densities in L¹ ∩ L², the inverse-square singularity is locally integrable
and the Fourier transform controls the tail. The Yukawa formula then passes
to the Coulomb limit for L¹ ∩ L² ∩ L³ densities.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter Set Metric
namespace StrongCoupling.Analysis.Sobolev

private lemma inverse_square_memLp_two_outside_unitBall :
    MemLp (fun k : ℝ³ => (‖k‖⁻¹) ^ 2) 2
      ((volume : Measure ℝ³).restrict (ball 0 1)ᶜ) := by
  obtain ⟨C, hC, htail⟩ := exterior_power_integrable_bound 4 (by norm_num)
  have hi4 : IntegrableOn (fun k : ℝ³ => ‖k‖ ^ (-(4 : ℝ)))
      (ball 0 1)ᶜ volume := by
    apply ((htail (1 / 2) (by norm_num)).1).mono_set
    intro k hk
    have hn : 1 ≤ ‖k‖ := le_of_not_gt (fun h => hk (mem_ball_zero_iff.mpr h))
    change (1 / 2 : ℝ) < ‖k‖
    linarith
  have hm : Measurable (fun k : ℝ³ => (‖k‖⁻¹) ^ (2 : ℕ)) :=
    measurable_norm.fun_inv.pow_const 2
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable.restrict).mpr
  have he (k : ℝ³) : ‖k‖ ^ (-(4 : ℝ)) = ((‖k‖⁻¹) ^ 2) ^ 2 := by
    norm_num [inv_pow, pow_mul]
    ring
  change Integrable (fun k : ℝ³ => ‖k‖ ^ (-(4 : ℝ)))
    ((volume : Measure ℝ³).restrict (ball 0 1)ᶜ) at hi4
  rw [show (fun k : ℝ³ => ‖k‖ ^ (-(4 : ℝ))) =
    (fun k => ((‖k‖⁻¹) ^ 2) ^ 2) from funext he] at hi4
  exact hi4

/-- The physical Fourier integral of an L¹∩L² density can be multiplied
by the totalized inverse-square radius to give a genuine integrable function. -/
theorem integrable_inverse_sq_fourierIntegral
    (ρ : ℝ³ → ℂ) (h1 : Integrable ρ volume)
    (h2 : MemLp ρ 2 volume) :
    Integrable (fun k => ((‖k‖⁻¹) ^ 2 : ℝ) • fourierIntegral ρ k) volume := by
  let F := fourierIntegral ρ
  let C := dilationAmplitude ℝ³ (2 * Real.pi) * ∫ x, ‖ρ x‖
  have hF (k : ℝ³) : ‖F k‖ ≤ C :=
    fourierIntegral_norm_bound ρ h1 k
  have hm : AEStronglyMeasurable
      (fun k : ℝ³ => ((‖k‖⁻¹) ^ 2 : ℝ) • F k) volume := by
    have hK : Measurable (fun k : ℝ³ => (‖k‖⁻¹) ^ (2 : ℕ)) :=
      measurable_norm.fun_inv.pow_const 2
    simpa only [Pi.smul_def'] using hK.aestronglyMeasurable.smul
      (fourierIntegral_continuous ρ h1).aestronglyMeasurable
  obtain ⟨Cnear, hCnear, hnear⟩ := interior_power_integrable_bound 2 (by norm_num) (by norm_num)
  have hlocal : IntegrableOn
      (fun k : ℝ³ => ((‖k‖⁻¹) ^ 2 : ℝ) • F k) (ball 0 1) volume := by
    apply (((hnear 1 (by norm_num)).1).const_mul C).mono' hm.restrict
    exact Eventually.of_forall (fun k => by
      change ‖((‖k‖⁻¹) ^ 2 : ℝ) • F k‖ ≤ C * ‖k‖ ^ (-(2 : ℝ))
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
      have he : ‖k‖ ^ (-(2 : ℝ)) = (‖k‖⁻¹) ^ 2 := by norm_num [inv_pow]
      rw [he]
      exact (mul_le_mul_of_nonneg_left (hF k) (sq_nonneg _)).trans_eq (mul_comm _ _))
  have hfar : IntegrableOn
      (fun k : ℝ³ => ((‖k‖⁻¹) ^ 2 : ℝ) • F k) (ball 0 1)ᶜ volume := by
    have hp : Integrable (fun k : ℝ³ =>
        (((‖k‖⁻¹) ^ 2 : ℝ) : ℂ) * F k)
        ((volume : Measure ℝ³).restrict (ball 0 1)ᶜ) :=
      inverse_square_memLp_two_outside_unitBall.ofReal.integrable_mul
        ((fourierIntegral_memLp ρ h1 h2).restrict _)
    exact hp.congr (Eventually.of_forall (fun k => by
      change ((((‖k‖⁻¹) ^ 2 : ℝ) : ℂ) * F k) = ((‖k‖⁻¹) ^ 2 : ℝ) • F k
      rw [Complex.real_smul]))
  simpa only [union_compl_self, integrableOn_univ] using hlocal.union hfar

/-- The same integrable multiplier on the unitary image of the given
density class; the ordinary Fourier identification is used only on L¹∩L². -/
theorem integrable_inverse_sq_physicalFourier
    (ρ : ℝ³ → ℂ) (h1 : Integrable ρ volume)
    (h2 : MemLp ρ 2 volume) :
    Integrable (fun k => ((‖k‖⁻¹) ^ 2 : ℝ) • (physicalFourier ℝ³ ℂ) (h2.toLp ρ) k) volume := by
  apply (integrable_inverse_sq_fourierIntegral ρ h1 h2).congr
  filter_upwards [fourierIntegral_compat ρ h1 h2] with k hk
  exact congrArg (fun z : ℂ => ((‖k‖⁻¹) ^ 2 : ℝ) • z) hk

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter
open scoped Topology
namespace StrongCoupling.Analysis.Sobolev

def coulombResolventFourier (ρ : ℝ³ → ℂ) (μ : ℝ)
    (k : ℝ³) : ℂ :=
  (‖k‖ ^ 2 + μ)⁻¹ • fourierIntegral ρ k

private lemma coulombResolventFourier_aestronglyMeasurable
    (ρ : ℝ³ → ℂ) (h1 : Integrable ρ volume) (μ : ℝ) :
    AEStronglyMeasurable (coulombResolventFourier ρ μ) volume := by
  have hm : Measurable (fun k : ℝ³ => (‖k‖ ^ 2 + μ)⁻¹) :=
    ((measurable_norm.pow_const (2 : ℕ)).add_const μ).fun_inv
  change AEStronglyMeasurable
    (fun k => (‖k‖ ^ 2 + μ)⁻¹ • fourierIntegral ρ k) volume
  simpa only [Pi.smul_def'] using hm.aestronglyMeasurable.smul
    (fourierIntegral_continuous ρ h1).aestronglyMeasurable

private lemma coulombResolventFourier_norm_le
    (ρ : ℝ³ → ℂ) {μ : ℝ} (hμ : 0 < μ)
    (k : ℝ³) (hk : k ≠ 0) :
    ‖coulombResolventFourier ρ μ k‖ ≤
      ‖((‖k‖⁻¹) ^ 2 : ℝ) • fourierIntegral ρ k‖ := by
  have hs : 0 < ‖k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk)
  have hi : (‖k‖ ^ 2 + μ)⁻¹ ≤ (‖k‖⁻¹) ^ 2 := by
    simpa only [inv_pow] using inv_anti₀ hs (le_add_of_nonneg_right hμ.le)
  change ‖(‖k‖ ^ 2 + μ)⁻¹ • fourierIntegral ρ k‖ ≤ _
  rw [norm_smul, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (add_nonneg (sq_nonneg _) hμ.le)),
    Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)

private lemma ae_frequency_ne_zero : ∀ᵐ k : ℝ³ ∂volume, k ≠ 0 := by
  rw [ae_iff]
  simp

theorem integrable_coulombResolventFourier
    (ρ : ℝ³ → ℂ) (h1 : Integrable ρ volume)
    (h2 : MemLp ρ 2 volume) {μ : ℝ} (hμ : 0 < μ) :
    Integrable (coulombResolventFourier ρ μ) volume := by
  apply (integrable_inverse_sq_fourierIntegral ρ h1 h2).norm.mono'
    (coulombResolventFourier_aestronglyMeasurable ρ h1 μ)
  filter_upwards [ae_frequency_ne_zero] with k hk
  exact coulombResolventFourier_norm_le ρ hμ k hk

/-- Pointwise convergence of the ordinary inverse Fourier integrals,
with the exact existing physical phase and normalization amplitude. -/
theorem inverseFourierIntegral_coulombResolvent_tendsto
    (ρ : ℝ³ → ℂ) (h1 : Integrable ρ volume)
    (h2 : MemLp ρ 2 volume) (μ : ℕ → ℝ) (hμ : ∀ n, 0 < μ n)
    (ht : Tendsto μ atTop (𝓝 0)) (x : ℝ³) :
    Tendsto (fun n => inverseFourierIntegral (coulombResolventFourier ρ (μ n)) x)
      atTop (𝓝 (inverseFourierIntegral
        (fun k => ((‖k‖⁻¹) ^ 2 : ℝ) • fourierIntegral ρ k) x)) := by
  have hm (n : ℕ) : AEStronglyMeasurable (fun k : ℝ³ =>
      fourierPhase (-x) k • coulombResolventFourier ρ (μ n) k) volume := by
    simpa only [Pi.smul_def'] using (fourierPhase_continuous (-x)).aestronglyMeasurable.smul
      (coulombResolventFourier_aestronglyMeasurable ρ h1 (μ n))
  have hb (n : ℕ) : ∀ᵐ k : ℝ³ ∂volume,
      ‖fourierPhase (-x) k • coulombResolventFourier ρ (μ n) k‖ ≤
        ‖((‖k‖⁻¹) ^ 2 : ℝ) • fourierIntegral ρ k‖ := by
    filter_upwards [ae_frequency_ne_zero] with k hk
    rw [norm_smul, fourierPhase_norm, one_mul]
    exact coulombResolventFourier_norm_le ρ (hμ n) k hk
  have hl : ∀ᵐ k : ℝ³ ∂volume,
      Tendsto (fun n => fourierPhase (-x) k • coulombResolventFourier ρ (μ n) k) atTop
        (𝓝 (fourierPhase (-x) k •
          (((‖k‖⁻¹) ^ 2 : ℝ) • fourierIntegral ρ k))) := by
    filter_upwards [ae_frequency_ne_zero] with k hk
    have hs : 0 < ‖k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk)
    have hbase : Tendsto (fun n => ‖k‖ ^ 2 + μ n) atTop (𝓝 (‖k‖ ^ 2)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := ‖k‖ ^ 2)).add ht
    have hinv := hbase.inv₀ hs.ne'
    have hp := (tendsto_const_nhds (x := fourierPhase (-x) k)).smul
      (hinv.smul_const (fourierIntegral ρ k))
    simpa only [coulombResolventFourier, inv_pow] using hp
  have hlim := tendsto_integral_of_dominated_convergence
    (fun k => ‖((‖k‖⁻¹) ^ 2 : ℝ) • fourierIntegral ρ k‖) hm
    (integrable_inverse_sq_fourierIntegral ρ h1 h2).norm hb hl
  simpa only [inverseFourierIntegral, fourierIntegral] using hlim.const_smul (dilationAmplitude ℝ³ (2 * Real.pi) : ℂ)

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter
open scoped Topology
namespace StrongCoupling.Analysis.Sobolev

theorem coulombPotential_eq_fourierInvIntegral (ρ : ℝ³ → ℂ)
    (h1 : Integrable ρ volume) (h2 : MemLp ρ 2 volume) (h3 : MemLp ρ 3 volume)
    (x : ℝ³) :
    coulombPotential ρ x = (4 * Real.pi : ℝ) •
      inverseFourierIntegral (fun k => (‖k‖⁻¹ ^ 2 : ℝ) • fourierIntegral ρ k) x := by
  let μ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hp (n : ℕ) : 0 < μ n := by dsimp [μ]; positivity
  have ht : Tendsto μ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hf := inverseFourierIntegral_coulombResolvent_tendsto ρ h1 h2 μ hp ht x
  have he (n : ℕ) : inverseFourierIntegral (coulombResolventFourier ρ (μ n)) x =
      yukawaConvolution (μ n) ρ x := by
    exact congrFun (inverseFourierIntegral_yukawa (μ n) (hp n) ρ h1 h2
      (integrable_coulombResolventFourier ρ h1 h2 (hp n))) x
  have hs := yukawaConvolution_tendsto_coulomb μ ht
    (memLp_one_iff_integrable.mpr h1) h3 x
  have hid := tendsto_nhds_unique (hf.congr' (Eventually.of_forall he)) hs
  rw [hid, smul_smul, mul_inv_cancel₀ (by positivity : (4 * Real.pi : ℝ) ≠ 0), one_smul]

end StrongCoupling.Analysis.Sobolev

end
