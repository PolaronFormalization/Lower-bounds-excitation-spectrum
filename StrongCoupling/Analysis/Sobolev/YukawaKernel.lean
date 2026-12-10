module

public import MathPhys.Analysis.Fourier.Physical
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.WeightIntegral

/-!
# Radial Yukawa kernel and its L¹ and L² norms

The kernel exp(−√μ |x|) / (4π|x|) has integral 1 / μ for μ > 0. Its square
is integrable, including near the origin.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2 StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Set Filter
open scoped ENNReal
namespace StrongCoupling.Analysis.Sobolev

def yukawaRadialProfile (μ r : ℝ) : ℝ := Real.exp (-(Real.sqrt μ * r)) / (4 * Real.pi * r)

/-- Real division totalizes the singularity at zero to zero. -/
def yukawaKernel (μ : ℝ) (x : ℝ³) : ℝ := yukawaRadialProfile μ ‖x‖

@[simp] lemma yukawaKernel_zero (μ : ℝ) : yukawaKernel μ 0 = 0 := by
  simp [yukawaKernel, yukawaRadialProfile]

lemma measurable_yukawaRadialProfile (μ : ℝ) : Measurable (yukawaRadialProfile μ) := by
  unfold yukawaRadialProfile
  fun_prop

lemma measurable_yukawaKernel (μ : ℝ) : Measurable (yukawaKernel μ) :=
  (measurable_yukawaRadialProfile μ).comp continuous_norm.measurable

lemma yukawaRadialProfile_nonneg (μ r : ℝ) (hr : 0 ≤ r) : 0 ≤ yukawaRadialProfile μ r :=
  div_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hr)

lemma yukawaKernel_nonneg (μ : ℝ) (x : ℝ³) : 0 ≤ yukawaKernel μ x :=
  yukawaRadialProfile_nonneg μ ‖x‖ (norm_nonneg _)

lemma yukawaKernel_pos (μ : ℝ) {x : ℝ³} (hx : x ≠ 0) :
    0 < yukawaKernel μ x :=
  div_pos (Real.exp_pos _) (mul_pos (mul_pos (by norm_num) Real.pi_pos) (norm_pos_iff.mpr hx))

private lemma integrable_nonnegative_spatialRadial (F : ℝ → ℝ) (hF : Measurable F)
    (hn : ∀ r, 0 ≤ r → 0 ≤ F r)
    (hi : IntegrableOn (fun r => r ^ 2 * F r) (Ioi 0) volume) :
    Integrable (fun x : ℝ³ => F ‖x‖) volume := by
  refine ⟨(hF.comp continuous_norm.measurable).aestronglyMeasurable, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun x => hn _ (norm_nonneg x)))).mpr
  rw [lintegral_radial_spatial (fun r => ENNReal.ofReal (F r)) hF.ennreal_ofReal]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun r => r ^ 2 * F r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (sq_nonneg _) (hn r hr.le)
  have he : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (F r)) =
      ENNReal.ofReal (∫ r in Ioi (0 : ℝ), r ^ 2 * F r) := by
    simp_rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    exact (ofReal_integral_eq_lintegral_ofReal hi hnn).symm
  rw [he]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma integrableOn_radius_exp {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun r : ℝ => r * Real.exp (-(a * r))) (Ioi 0) volume := by
  simpa only [Real.rpow_one, neg_mul] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (s := (1 : ℝ)) (p := (1 : ℝ)) (b := a)
      (by norm_num) (by norm_num) ha

private lemma integral_radius_exp {a : ℝ} (ha : 0 < a) :
    (∫ r in Ioi (0 : ℝ), r * Real.exp (-(a * r))) = (a ^ 2)⁻¹ := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (2 : ℝ)) (r := a) (by norm_num) ha
  have hgamma : Real.Gamma 2 = 1 := by simp
  simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two,
    hgamma, mul_one, one_div, inv_pow] using h

lemma yukawaRadialProfile_density (μ : ℝ) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * yukawaRadialProfile μ r = (4 * Real.pi)⁻¹ *
      (r * Real.exp (-(Real.sqrt μ * r))) := by
  unfold yukawaRadialProfile
  field_simp [hr.ne', Real.pi_ne_zero]

lemma yukawaRadialProfile_sq_density (μ : ℝ) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * yukawaRadialProfile μ r ^ 2 = (16 * Real.pi ^ 2)⁻¹ *
      Real.exp (-((2 * Real.sqrt μ) * r)) := by
  unfold yukawaRadialProfile
  rw [div_pow, ← Real.exp_nat_mul]
  push_cast
  have he : (2 : ℝ) * -(Real.sqrt μ * r) = -((2 * Real.sqrt μ) * r) := by ring
  rw [he]
  field_simp [hr.ne', Real.pi_ne_zero]
  ring

lemma integrableOn_yukawaRadialProfile_density {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (fun r => r ^ 2 * yukawaRadialProfile μ r) (Ioi 0) volume := by
  apply ((integrableOn_radius_exp (Real.sqrt_pos.mpr hμ)).const_mul ((4 * Real.pi)⁻¹)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact (yukawaRadialProfile_density μ hr).symm

lemma integrableOn_yukawaRadialProfile_sq_density {μ : ℝ} (hμ : 0 < μ) :
    IntegrableOn (fun r => r ^ 2 * yukawaRadialProfile μ r ^ 2) (Ioi 0) volume := by
  have ha : 0 < 2 * Real.sqrt μ := mul_pos (by norm_num) (Real.sqrt_pos.mpr hμ)
  have hi := (integrableOn_exp_mul_Ioi (a := -(2 * Real.sqrt μ)) (neg_neg_of_pos ha) 0).const_mul
    ((16 * Real.pi ^ 2)⁻¹)
  apply hi.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  simpa only [neg_mul] using (yukawaRadialProfile_sq_density μ hr).symm

lemma yukawaKernel_integrable {μ : ℝ} (hμ : 0 < μ) : Integrable (yukawaKernel μ) volume :=
  integrable_nonnegative_spatialRadial (yukawaRadialProfile μ) (measurable_yukawaRadialProfile μ)
    (yukawaRadialProfile_nonneg μ) (integrableOn_yukawaRadialProfile_density hμ)

lemma yukawaKernel_sq_integrable {μ : ℝ} (hμ : 0 < μ) :
    Integrable (fun x : ℝ³ => yukawaKernel μ x ^ 2) volume :=
  integrable_nonnegative_spatialRadial (fun r => yukawaRadialProfile μ r ^ 2)
    ((measurable_yukawaRadialProfile μ).pow_const 2) (fun _ _ => sq_nonneg _)
    (integrableOn_yukawaRadialProfile_sq_density hμ)

/-- The exact spatial L¹ mass is `1/μ`. -/
theorem integral_yukawaKernel {μ : ℝ} (hμ : 0 < μ) :
    (∫ x : ℝ³, yukawaKernel μ x) = μ⁻¹ := by
  have he := integral_radial_spatial_real (yukawaRadialProfile μ) (yukawaKernel_integrable hμ)
  have hrad : (∫ r in Ioi (0 : ℝ), r ^ 2 * yukawaRadialProfile μ r) =
      (4 * Real.pi)⁻¹ * ((Real.sqrt μ) ^ 2)⁻¹ := by
    calc
      _ = ∫ r in Ioi (0 : ℝ), (4 * Real.pi)⁻¹ *
          (r * Real.exp (-(Real.sqrt μ * r))) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        exact yukawaRadialProfile_density μ hr
      _ = _ := by rw [integral_const_mul, integral_radius_exp (Real.sqrt_pos.mpr hμ)]
  rw [hrad, Real.sq_sqrt hμ.le] at he
  simpa only [yukawaKernel, ← mul_assoc,
    mul_inv_cancel₀ (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) Real.pi_ne_zero), one_mul] using he

/-- The exact square mass, including the singularity's local L² integrability. -/
theorem integral_yukawaKernel_sq {μ : ℝ} (hμ : 0 < μ) :
    (∫ x : ℝ³, yukawaKernel μ x ^ 2) =
      (8 * Real.pi * Real.sqrt μ)⁻¹ := by
  have ha : 0 < 2 * Real.sqrt μ := mul_pos (by norm_num) (Real.sqrt_pos.mpr hμ)
  have he := integral_radial_spatial_real (fun r => yukawaRadialProfile μ r ^ 2)
    (yukawaKernel_sq_integrable hμ)
  have hrad : (∫ r in Ioi (0 : ℝ), r ^ 2 * yukawaRadialProfile μ r ^ 2) =
      (16 * Real.pi ^ 2)⁻¹ * (2 * Real.sqrt μ)⁻¹ := by
    calc
      _ = ∫ r in Ioi (0 : ℝ), (16 * Real.pi ^ 2)⁻¹ *
          Real.exp (-((2 * Real.sqrt μ) * r)) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro r hr
        exact yukawaRadialProfile_sq_density μ hr
      _ = _ := by
        rw [integral_const_mul]
        have hx := integral_exp_mul_Ioi (a := -(2 * Real.sqrt μ)) (neg_neg_of_pos ha) 0
        simpa only [neg_mul, mul_zero, Real.exp_zero, neg_div_neg_eq, one_div] using
          congrArg (fun z : ℝ => (16 * Real.pi ^ 2)⁻¹ * z) hx
  rw [hrad] at he
  calc
    _ = (4 * Real.pi) * ((16 * Real.pi ^ 2)⁻¹ * (2 * Real.sqrt μ)⁻¹) := he
    _ = _ := by
      field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr hμ).ne']
      ring

lemma yukawaKernel_memLp_one {μ : ℝ} (hμ : 0 < μ) :
    MemLp (yukawaKernel μ) 1 (volume : Measure ℝ³) :=
  memLp_one_iff_integrable.mpr (yukawaKernel_integrable hμ)

lemma yukawaKernel_memLp_two {μ : ℝ} (hμ : 0 < μ) :
    MemLp (yukawaKernel μ) 2 (volume : Measure ℝ³) :=
  (memLp_two_iff_integrable_sq (measurable_yukawaKernel μ).aestronglyMeasurable).mpr
    (yukawaKernel_sq_integrable hμ)

theorem norm_yukawaKernel_L1 {μ : ℝ} (hμ : 0 < μ) :
    ‖(yukawaKernel_memLp_one hμ).toLp (yukawaKernel μ)‖ = μ⁻¹ := by
  rw [L1.norm_eq_integral_norm]
  calc
    _ = ∫ x : ℝ³, yukawaKernel μ x := by
      apply integral_congr_ae
      filter_upwards [(yukawaKernel_memLp_one hμ).coeFn_toLp] with x hx
      rw [hx, Real.norm_of_nonneg (yukawaKernel_nonneg μ x)]
    _ = _ := integral_yukawaKernel hμ

theorem norm_sq_yukawaKernel_L2 {μ : ℝ} (hμ : 0 < μ) :
    ‖(yukawaKernel_memLp_two hμ).toLp (yukawaKernel μ)‖ ^ 2 =
      (8 * Real.pi * Real.sqrt μ)⁻¹ := by
  rw [MathPhys.L2.norm_sq (𝕜 := ℝ)]
  calc
    _ = ∫ x : ℝ³, yukawaKernel μ x ^ 2 := by
      apply integral_congr_ae
      filter_upwards [(yukawaKernel_memLp_two hμ).coeFn_toLp] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    _ = _ := integral_yukawaKernel_sq hμ

end StrongCoupling.Analysis.Sobolev

end
