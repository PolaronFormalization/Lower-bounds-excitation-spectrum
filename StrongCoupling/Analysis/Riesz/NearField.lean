module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Riesz.Fourier
public import StrongCoupling.Analysis.Riesz.RadialIntegration
public import StrongCoupling.Analysis.Sobolev

/-!
# The local Coulomb singularity and pointwise potential bounds
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Set Metric
open scoped ENNReal NNReal
namespace StrongCoupling.Analysis.Riesz

private lemma lintegral_half_power (R : ℝ) (hR : 0 < R) :
    (∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ (1 / 2 : ℝ))) =
      ENNReal.ofReal ((2 / 3 : ℝ) * R ^ (3 / 2 : ℝ)) := by
  have hi : IntegrableOn (fun r : ℝ => r ^ (1 / 2 : ℝ)) (Ioo 0 R) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hR).mpr (by norm_num)
  have hn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) R)] (fun r => r ^ (1 / 2 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact Real.rpow_nonneg hr.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn]
  have he := integral_rpow (a := (0 : ℝ)) (b := R)
    (r := (1 / 2 : ℝ)) (Or.inl (by norm_num))
  rw [intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo] at he
  rw [he]
  congr 1
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
    Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), sub_zero]
  ring

/-- The source's exact near-field inverse-three-halves moment. -/
theorem lintegral_ball_inverse_three_halves (R : ℝ) (hR : 0 < R) :
    (∫⁻ x : ℝ³ in ball 0 R,
      ENNReal.ofReal (‖x‖ ^ (-(3 / 2 : ℝ)))) =
      ENNReal.ofReal ((8 * Real.pi / 3) * R ^ (3 / 2 : ℝ)) := by
  let F : ℝ → ℝ≥0∞ := (Iio R).indicator
    (fun r => ENNReal.ofReal (r ^ (-(3 / 2 : ℝ))))
  have hF : Measurable F := Measurable.indicator
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const (-(3 / 2 : ℝ))))
    measurableSet_Iio
  have hprofile : (∫⁻ x : ℝ³, F ‖x‖) =
      ∫⁻ x : ℝ³ in ball 0 R,
        ENNReal.ofReal (‖x‖ ^ (-(3 / 2 : ℝ))) := by
    rw [← lintegral_indicator measurableSet_ball]
    apply lintegral_congr
    intro x
    change (Iio R).indicator (fun r => ENNReal.ofReal (r ^ (-(3 / 2 : ℝ)))) ‖x‖ =
      (ball (0 : ℝ³) R).indicator
        (fun x => ENNReal.ofReal (‖x‖ ^ (-(3 / 2 : ℝ)))) x
    by_cases hx : ‖x‖ < R
    · rw [indicator_of_mem (show ‖x‖ ∈ Iio R from hx),
        indicator_of_mem (mem_ball_zero_iff.mpr hx)]
    · rw [indicator_of_notMem (show ‖x‖ ∉ Iio R from hx),
        indicator_of_notMem (show x ∉ ball (0 : ℝ³) R from
          fun h => hx (mem_ball_zero_iff.mp h))]
  rw [← hprofile, lintegral_radial_spatial F hF]
  have hrad : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * F r) =
      ∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ (1 / 2 : ℝ)) := by
    calc
      _ = ∫⁻ r in Ioi (0 : ℝ), (Iio R).indicator
          (fun r => ENNReal.ofReal (r ^ (1 / 2 : ℝ))) r := by
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro r hr
        by_cases hlt : r < R
        · simp only [F, indicator_of_mem (show r ∈ Iio R from hlt)]
          rw [← ENNReal.ofReal_mul (sq_nonneg r)]
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_add hr]
          norm_num
        · simp only [F, indicator_of_notMem (show r ∉ Iio R from hlt), mul_zero]
      _ = _ := by
        rw [setLIntegral_indicator measurableSet_Iio, Set.inter_comm, Ioi_inter_Iio]
  rw [hrad, lintegral_half_power R hR,
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * Real.pi)]
  congr 1
  ring

lemma integrableOn_ball_inverse_three_halves (R : ℝ) (hR : 0 < R) :
    IntegrableOn (fun x : ℝ³ => ‖x‖ ^ (-(3 / 2 : ℝ)))
      (ball 0 R) volume := by
  have hn : 0 ≤ᵐ[volume.restrict (ball (0 : ℝ³) R)]
      (fun x => ‖x‖ ^ (-(3 / 2 : ℝ))) :=
    Filter.Eventually.of_forall (fun x => Real.rpow_nonneg (norm_nonneg x) _)
  refine ⟨(measurable_norm.pow_const (-(3 / 2 : ℝ))).aestronglyMeasurable, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal hn).mpr
  rw [lintegral_ball_inverse_three_halves R hR]
  exact ENNReal.ofReal_lt_top

theorem integral_ball_inverse_three_halves (R : ℝ) (hR : 0 < R) :
    (∫ x : ℝ³ in ball 0 R, ‖x‖ ^ (-(3 / 2 : ℝ))) =
      (8 * Real.pi / 3) * R ^ (3 / 2 : ℝ) := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (fun x => Real.rpow_nonneg (norm_nonneg x) _))
    (integrableOn_ball_inverse_three_halves R hR).aestronglyMeasurable,
    lintegral_ball_inverse_three_halves R hR, ENNReal.toReal_ofReal (by positivity)]

/-- The near kernel on the original Euclidean volume. -/
def localCoulombKernel (R : ℝ) (x : ℝ³) : ℝ :=
  (ball 0 R).indicator (fun x => ‖x‖⁻¹) x

lemma localCoulombKernel_nonneg (R : ℝ) (x : ℝ³) :
    0 ≤ localCoulombKernel R x := by
  exact indicator_nonneg (fun x _ => inv_nonneg.mpr (norm_nonneg x)) x

lemma measurable_localCoulombKernel (R : ℝ) : Measurable (localCoulombKernel R) :=
  measurable_norm.inv.indicator measurableSet_ball

lemma localCoulombKernel_moment (R : ℝ) (hR : 0 < R) :
    (∫⁻ x, ‖localCoulombKernel R x‖ₑ ^ (3 / 2 : ℝ)) =
      ENNReal.ofReal ((8 * Real.pi / 3) * R ^ (3 / 2 : ℝ)) := by
  rw [← lintegral_ball_inverse_three_halves R hR, ← lintegral_indicator measurableSet_ball]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ ball (0 : ℝ³) R
  · simp only [localCoulombKernel, indicator_of_mem hx]
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      ENNReal.ofReal_rpow_of_nonneg (p := (3 / 2 : ℝ))
        (inv_nonneg.mpr (norm_nonneg x)) (by norm_num),
      ← Real.rpow_neg_eq_inv_rpow]
  · simp only [localCoulombKernel, indicator_of_notMem hx, eNorm_zero,
      ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]

private lemma threeHalves_ne_zero : (3 / 2 : ℝ≥0∞) ≠ 0 := by
  exact ENNReal.div_ne_zero.mpr ⟨by norm_num, by norm_num⟩
private lemma threeHalves_ne_top : (3 / 2 : ℝ≥0∞) ≠ ⊤ := by finiteness

/-- Exact extended norm; no singular-integrability assumption is required. -/
theorem eLpNorm_localCoulombKernel (R : ℝ) (hR : 0 < R) :
    eLpNorm (localCoulombKernel R) (3 / 2) volume =
      ENNReal.ofReal (((8 * Real.pi / 3) ^ (2 / 3 : ℝ)) * R) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal threeHalves_ne_zero threeHalves_ne_top
    (measurable_localCoulombKernel R).aestronglyMeasurable]
  norm_num only [ENNReal.toReal_div, ENNReal.toReal_ofNat]
  rw [localCoulombKernel_moment R hR,
    ENNReal.ofReal_rpow_of_nonneg (p := (2 / 3 : ℝ)) (by positivity) (by norm_num)]
  congr 1
  rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 8 * Real.pi / 3)
    (Real.rpow_nonneg hR.le _), ← Real.rpow_mul hR.le]
  norm_num

/-- The near Coulomb kernel belongs to the finite-exponent Lp space. -/
theorem memLp_localCoulombKernel (R : ℝ) (hR : 0 < R) :
    MemLp (localCoulombKernel R) (3 / 2) volume := by
  rw [MemLp, eLpNorm_localCoulombKernel R hR]
  exact ENNReal.ofReal_lt_top

/-- The exact real norm used in the near-field Hölder estimate. -/
theorem toReal_eLpNorm_localCoulombKernel (R : ℝ) (hR : 0 < R) :
    (eLpNorm (localCoulombKernel R) (3 / 2) volume).toReal =
      (8 * Real.pi / 3) ^ (2 / 3 : ℝ) * R := by
  rw [eLpNorm_localCoulombKernel R hR, ENNReal.toReal_ofReal (by positivity)]

end StrongCoupling.Analysis.Riesz

end

section

open MeasureTheory Set
open scoped ENNReal NNReal
namespace StrongCoupling.Analysis.Riesz

local instance nearFieldThree : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
private lemma threeHalves_coe : ((3 / 2 : ℝ≥0) : ℝ≥0∞) = (3 / 2 : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (2 : ℝ≥0) ≠ 0)]
  norm_num
local instance nearFieldHolder : ENNReal.HolderTriple (3 / 2) 3 1 := by
  constructor
  rw [← threeHalves_coe, ← ENNReal.coe_inv (by norm_num : (3 / 2 : ℝ≥0) ≠ 0)]
  have h3 : ((3 : ℝ≥0) : ℝ≥0∞) = 3 := by norm_num
  rw [← h3, ← ENNReal.coe_inv (by norm_num : (3 : ℝ≥0) ≠ 0), ← ENNReal.coe_add]
  norm_num

/-- The complex Coulomb integral, with the totalized inverse at its single singularity. -/
def coulombPotential (ρ : ℝ³ → ℂ) (x : ℝ³) : ℂ :=
  ∫ y, (‖x - y‖⁻¹ : ℂ) * ρ y

def farCoulombKernel (R : ℝ) (z : ℝ³) : ℝ :=
  if ‖z‖ < R then 0 else ‖z‖⁻¹

lemma farCoulombKernel_nonneg (R : ℝ) (z : ℝ³) :
    0 ≤ farCoulombKernel R z := by
  unfold farCoulombKernel
  split_ifs <;> positivity

lemma farCoulombKernel_le {R : ℝ} (hR : 0 < R) (z : ℝ³) :
    farCoulombKernel R z ≤ R⁻¹ := by
  unfold farCoulombKernel
  split_ifs with hz
  · positivity
  · exact inv_anti₀ hR (le_of_not_gt hz)

lemma measurable_farCoulombKernel (R : ℝ) : Measurable (farCoulombKernel R) :=
  Measurable.ite (measurableSet_lt measurable_norm measurable_const)
    measurable_const measurable_norm.inv

lemma local_add_farCoulombKernel (R : ℝ) (z : ℝ³) :
    localCoulombKernel R z + farCoulombKernel R z = ‖z‖⁻¹ := by
  by_cases hz : ‖z‖ < R
  · simp only [localCoulombKernel, Set.indicator_of_mem (mem_ball_zero_iff.mpr hz),
      farCoulombKernel, ite_eq_left hz, add_zero]
  · simp only [localCoulombKernel, Set.indicator_of_notMem
      (show z ∉ Metric.ball (0 : ℝ³) R from
        fun h => hz (mem_ball_zero_iff.mp h)), farCoulombKernel, ite_eq_right hz, zero_add]

lemma integrable_nearCoulomb_norm (R : ℝ) (hR : 0 < R)
    {ρ : ℝ³ → ℂ} (hρ : MemLp ρ 3 volume)
    (x : ℝ³) :
    Integrable (fun y => localCoulombKernel R (x - y) * ‖ρ y‖) volume := by
  exact ((memLp_localCoulombKernel R hR).comp_measurePreserving
    (volume.measurePreserving_sub_left x)).integrable_mul hρ.norm

lemma integral_nearCoulomb_norm_le (R : ℝ) (hR : 0 < R)
    {ρ : ℝ³ → ℂ} (hρ : MemLp ρ 3 volume)
    (x : ℝ³) :
    (∫ y, localCoulombKernel R (x - y) * ‖ρ y‖) ≤
      ((8 * Real.pi / 3) ^ (2 / 3 : ℝ) * R) * ‖hρ.toLp ρ‖ := by
  have hK := (memLp_localCoulombKernel R hR).comp_measurePreserving
    (volume.measurePreserving_sub_left x)
  have hh := eLpNorm_smul_le_mul_eLpNorm (p := (3 / 2 : ℝ≥0∞))
    (q := (3 : ℝ≥0∞)) (r := (1 : ℝ≥0∞))
    hK.aestronglyMeasurable hρ.norm.aestronglyMeasurable
  change eLpNorm (fun y => localCoulombKernel R (x - y) * ‖ρ y‖) 1 volume ≤ _ at hh
  have hOne := eLpNorm_one_eq_lintegral_eNorm
    (f := fun y => localCoulombKernel R (x - y) * ‖ρ y‖)
    (hK.aestronglyMeasurable.mul hρ.norm.aestronglyMeasurable)
  rw [hOne, eLpNorm_norm _ hρ.aestronglyMeasurable,
    eLpNorm_comp_measurePreserving (measurable_localCoulombKernel R).aestronglyMeasurable
      (volume.measurePreserving_sub_left x)] at hh
  have he := (eNorm_integral_le_lintegral_eNorm
    (fun y => localCoulombKernel R (x - y) * ‖ρ y‖)).trans hh
  have ht := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (memLp_localCoulombKernel R hR).eLpNorm_ne_top hρ.eLpNorm_ne_top) he
  have hb : ‖∫ y, localCoulombKernel R (x - y) * ‖ρ y‖‖ ≤
      ((8 * Real.pi / 3) ^ (2 / 3 : ℝ) * R) * ‖hρ.toLp ρ‖ := by
    simpa only [toReal_eNorm, ENNReal.toReal_mul,
      toReal_eLpNorm_localCoulombKernel R hR, Lp.norm_toLp] using ht
  exact (le_abs_self _).trans hb

lemma integrable_farCoulomb_norm (R : ℝ) (hR : 0 < R)
    {ρ : ℝ³ → ℂ} (hρ : MemLp ρ 1 volume)
    (x : ℝ³) :
    Integrable (fun y => farCoulombKernel R (x - y) * ‖ρ y‖) volume := by
  apply (memLp_one_iff_integrable.mp hρ).norm.bdd_mul (c := R⁻¹)
    ((measurable_farCoulombKernel R).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun y => by
    change ‖farCoulombKernel R (x - y)‖ ≤ R⁻¹
    rw [Real.norm_eq_abs, abs_of_nonneg (farCoulombKernel_nonneg R _)]
    exact farCoulombKernel_le hR _)

lemma integral_farCoulomb_norm_le (R : ℝ) (hR : 0 < R)
    {ρ : ℝ³ → ℂ} (hρ : MemLp ρ 1 volume)
    (x : ℝ³) :
    (∫ y, farCoulombKernel R (x - y) * ‖ρ y‖) ≤ R⁻¹ * ‖hρ.toLp ρ‖ := by
  calc
    _ ≤ ∫ y, R⁻¹ * ‖ρ y‖ := integral_mono
      (integrable_farCoulomb_norm R hR hρ x) ((memLp_one_iff_integrable.mp hρ).norm.const_mul _)
      (fun y => mul_le_mul_of_nonneg_right (farCoulombKernel_le hR _) (norm_nonneg _))
    _ = _ := by rw [integral_const_mul, L1.norm_eq_integral_norm (hρ.toLp ρ)]
                congr 1
                exact integral_congr_ae ((hρ.coeFn_toLp.fun_comp norm).symm)

/-- The defining integral is absolutely convergent at every spatial point. -/
theorem integrable_coulombPotential {ρ : ℝ³ → ℂ}
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume) (x : ℝ³) :
    Integrable (fun y => (‖x - y‖⁻¹ : ℂ) * ρ y) volume := by
  have hs : Measurable (fun y : ℝ³ => x - y) :=
    measurable_const.sub measurable_id
  have hn : Measurable (fun y : ℝ³ => ‖x - y‖) := hs.norm
  have hc : Measurable (fun y : ℝ³ => (‖x - y‖ : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp hn
  have hk : AEStronglyMeasurable
      (fun y : ℝ³ => (‖x - y‖ : ℂ)⁻¹) volume :=
    hc.inv.aestronglyMeasurable
  have hm : AEStronglyMeasurable (fun y => (‖x - y‖⁻¹ : ℂ) * ρ y) volume :=
    hk.mul h₁.aestronglyMeasurable
  apply (integrable_norm_iff hm).mp
  have hi := (integrable_nearCoulomb_norm 1 (by norm_num) h₃ x).add
    (integrable_farCoulomb_norm 1 (by norm_num) h₁ x)
  convert hi using 1
  funext y
  simp only [Pi.add_apply, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _)]
  rw [← add_mul, local_add_farCoulombKernel]

/-- The exact source near/far estimate for every radius and the same density representative. -/
theorem norm_coulombPotential_le {ρ : ℝ³ → ℂ}
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume)
    (R : ℝ) (hR : 0 < R) (x : ℝ³) :
    ‖coulombPotential ρ x‖ ≤
      ((8 * Real.pi / 3) ^ (2 / 3 : ℝ) * R) * ‖h₃.toLp ρ‖ +
        R⁻¹ * ‖h₁.toLp ρ‖ := by
  have he : (fun y => ‖(‖x - y‖⁻¹ : ℂ) * ρ y‖) =
      (fun y => localCoulombKernel R (x - y) * ‖ρ y‖ +
        farCoulombKernel R (x - y) * ‖ρ y‖) := by
    funext y
    rw [← add_mul, local_add_farCoulombKernel, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  calc
    _ ≤ ∫ y, ‖(‖x - y‖⁻¹ : ℂ) * ρ y‖ := norm_integral_le_integral_norm _
    _ ≤ _ := by
      rw [he, integral_add (integrable_nearCoulomb_norm R hR h₃ x)
        (integrable_farCoulomb_norm R hR h₁ x)]
      exact add_le_add (integral_nearCoulomb_norm_le R hR h₃ x)
        (integral_farCoulomb_norm_le R hR h₁ x)

end StrongCoupling.Analysis.Riesz

end
