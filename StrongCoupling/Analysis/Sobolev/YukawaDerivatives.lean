module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import StrongCoupling.Analysis.Riesz
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Test
public import StrongCoupling.Analysis.Sobolev.YukawaKernel

/-!
# Derivatives of the Yukawa kernel
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory
namespace StrongCoupling.Analysis.Sobolev

/-- The nonnegative radial density of the first derivative away from zero,
with totalized inverse powers at zero. -/
def yukawaGradientRadialDensity (μ : ℝ) (x : ℝ³) : ℝ :=
  (4 * Real.pi)⁻¹ * Real.exp (-(Real.sqrt μ * ‖x‖)) *
    ((‖x‖ ^ 2)⁻¹ + Real.sqrt μ * ‖x‖⁻¹)

lemma yukawaGradientRadialDensity_nonneg (μ : ℝ) (x : ℝ³) :
    0 ≤ yukawaGradientRadialDensity μ x := by
  unfold yukawaGradientRadialDensity
  positivity

lemma measurable_yukawaGradientRadialDensity (μ : ℝ) :
    Measurable (yukawaGradientRadialDensity μ) := by
  unfold yukawaGradientRadialDensity
  fun_prop

/-- Exponential weighting changes the decay rate to `√μ-a` exactly. -/
lemma weighted_yukawaKernel_eq {μ a : ℝ} (ha : a < Real.sqrt μ)
    (x : ℝ³) :
    Real.exp (a * ‖x‖) * yukawaKernel μ x = yukawaKernel ((Real.sqrt μ - a) ^ 2) x := by
  have hb : 0 < Real.sqrt μ - a := sub_pos.mpr ha
  unfold yukawaKernel yukawaRadialProfile
  rw [Real.sqrt_sq hb.le, ← mul_div_assoc, ← Real.exp_add]
  congr 1
  congr 1
  ring

/-- Weighted derivative density is a sum of two already integrated Yukawa
profiles. This identity retains the `√μ` in the derivative coefficient. -/
lemma weighted_yukawaGradientRadialDensity_eq {μ a : ℝ} (ha : a < Real.sqrt μ)
    (x : ℝ³) :
    Real.exp (a * ‖x‖) * yukawaGradientRadialDensity μ x =
      (4 * Real.pi) * yukawaKernel (((Real.sqrt μ - a) / 2) ^ 2) x ^ 2 +
        Real.sqrt μ * yukawaKernel ((Real.sqrt μ - a) ^ 2) x := by
  have hb : 0 < Real.sqrt μ - a := sub_pos.mpr ha
  have hbhalf : 0 < (Real.sqrt μ - a) / 2 := div_pos hb (by norm_num)
  by_cases hx : x = 0
  · subst x
    simp [yukawaGradientRadialDensity]
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hexp : Real.exp (a * ‖x‖) * Real.exp (-(Real.sqrt μ * ‖x‖)) =
      Real.exp (-((Real.sqrt μ - a) * ‖x‖)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hsq : Real.exp (-(((Real.sqrt μ - a) / 2) * ‖x‖)) ^ (2 : ℕ) =
      Real.exp (-((Real.sqrt μ - a) * ‖x‖)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  unfold yukawaGradientRadialDensity yukawaKernel yukawaRadialProfile
  rw [Real.sqrt_sq hbhalf.le, Real.sqrt_sq hb.le, div_pow, hsq]
  calc
    _ = (4 * Real.pi)⁻¹ *
        (Real.exp (a * ‖x‖) * Real.exp (-(Real.sqrt μ * ‖x‖))) *
          ((‖x‖ ^ 2)⁻¹ + Real.sqrt μ * ‖x‖⁻¹) := by ring
    _ = _ := by
      rw [hexp]
      field_simp [hn, Real.pi_ne_zero]

/-- The weighted Yukawa kernel is integrable for the entire
range `0<a<√μ`. Integrability reuses the established exact radial exponential moments. -/
theorem integrable_exp_mul_yukawaKernel {μ a : ℝ} (_hμ : 0 < μ) (_ha : 0 < a)
    (haμ : a < Real.sqrt μ) :
    Integrable (fun x : ℝ³ => Real.exp (a * ‖x‖) * yukawaKernel μ x) volume := by
  have hb : 0 < Real.sqrt μ - a := sub_pos.mpr haμ
  have he : (fun x : ℝ³ => Real.exp (a * ‖x‖) * yukawaKernel μ x) =
      yukawaKernel ((Real.sqrt μ - a) ^ 2) :=
    funext (weighted_yukawaKernel_eq haμ)
  rw [he]
  exact yukawaKernel_integrable (sq_pos_of_pos hb)

/-- The explicit radial gradient density has a genuine integrable exponential
weight. Identifying it with a distributional gradient requires a separate boundary proof. -/
theorem integrable_exp_mul_yukawaGradientRadialDensity {μ a : ℝ}
    (_hμ : 0 < μ) (_ha : 0 < a) (haμ : a < Real.sqrt μ) :
    Integrable (fun x : ℝ³ =>
      Real.exp (a * ‖x‖) * yukawaGradientRadialDensity μ x) volume := by
  have hb : 0 < Real.sqrt μ - a := sub_pos.mpr haμ
  have hhalf : 0 < (Real.sqrt μ - a) / 2 := div_pos hb (by norm_num)
  have hi := ((yukawaKernel_sq_integrable (sq_pos_of_pos hhalf)).const_mul (4 * Real.pi)).add
    ((yukawaKernel_integrable (sq_pos_of_pos hb)).const_mul (Real.sqrt μ))
  have he : (fun x : ℝ³ =>
      Real.exp (a * ‖x‖) * yukawaGradientRadialDensity μ x) =
      (fun x => (4 * Real.pi) * yukawaKernel (((Real.sqrt μ - a) / 2) ^ 2) x ^ 2 +
        Real.sqrt μ * yukawaKernel ((Real.sqrt μ - a) ^ 2) x) :=
    funext (weighted_yukawaGradientRadialDensity_eq haμ)
  rw [he]
  exact hi

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter
namespace StrongCoupling.Analysis.Sobolev

private lemma hasFDerivAt_euclideanNorm {x : ℝ³} (hx : x ≠ 0) :
    HasFDerivAt (fun y : ℝ³ => ‖y‖)
      (fderiv ℝ (fun y : ℝ³ => ‖y‖) x) x := by
  have hh := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  have hn : (fun y : ℝ³ => Real.sqrt (‖y‖ ^ 2)) =
      (fun y => ‖y‖) := funext (fun y => Real.sqrt_sq (norm_nonneg y))
  rw [hn] at hh
  exact hh.differentiableAt.hasFDerivAt

/-- The source radial derivative, before composition with the spatial norm. -/
lemma hasDerivAt_yukawaRadialProfile (μ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (yukawaRadialProfile μ)
      (-((4 * Real.pi)⁻¹ * Real.exp (-(Real.sqrt μ * r)) *
        ((r ^ 2)⁻¹ + Real.sqrt μ * r⁻¹))) r := by
  have hn : HasDerivAt (fun t : ℝ => Real.exp (-(Real.sqrt μ * t)))
      (Real.exp (-(Real.sqrt μ * r)) * (-Real.sqrt μ)) r := by
    simpa only [Pi.neg_def, id_eq, mul_one] using
      (((hasDerivAt_id r).const_mul (Real.sqrt μ)).neg).exp
  have hd : HasDerivAt (fun t : ℝ => (4 * Real.pi) * t) (4 * Real.pi) r := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id r).const_mul (4 * Real.pi)
  have hh := hn.div hd (mul_ne_zero
    (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) Real.pi_ne_zero) hr.ne')
  change HasDerivAt (yukawaRadialProfile μ)
    ((Real.exp (-(Real.sqrt μ * r)) * (-Real.sqrt μ) * (4 * Real.pi * r) -
      Real.exp (-(Real.sqrt μ * r)) * (4 * Real.pi)) / (4 * Real.pi * r) ^ 2) r at hh
  have hcoef :
      (Real.exp (-(Real.sqrt μ * r)) * (-Real.sqrt μ) * (4 * Real.pi * r) -
        Real.exp (-(Real.sqrt μ * r)) * (4 * Real.pi)) / (4 * Real.pi * r) ^ 2 =
      -((4 * Real.pi)⁻¹ * Real.exp (-(Real.sqrt μ * r)) *
        ((r ^ 2)⁻¹ + Real.sqrt μ * r⁻¹)) := by
    field_simp [hr.ne', Real.pi_ne_zero]
    ring
  rw [hcoef] at hh
  exact hh

/-- Actual off-origin Fréchet derivative; the derivative of the norm is the
canonical real continuous linear functional on the same Euclidean carrier. -/
theorem hasFDerivAt_yukawaKernel {μ : ℝ} (_hμ : 0 < μ)
    {x : ℝ³} (hx : x ≠ 0) :
    HasFDerivAt (yukawaKernel μ)
      ((-yukawaGradientRadialDensity μ x) •
        fderiv ℝ (fun y : ℝ³ => ‖y‖) x) x := by
  have hp := hasDerivAt_yukawaRadialProfile μ (norm_pos_iff.mpr hx)
  exact hp.comp_hasFDerivAt x (hasFDerivAt_euclideanNorm hx)

lemma fderiv_yukawaKernel {μ : ℝ} (hμ : 0 < μ)
    {x : ℝ³} (hx : x ≠ 0) :
    fderiv ℝ (yukawaKernel μ) x = (-yukawaGradientRadialDensity μ x) •
      fderiv ℝ (fun y : ℝ³ => ‖y‖) x :=
  (hasFDerivAt_yukawaKernel hμ hx).fderiv

/-- The ordinary derivative has exactly the source radial norm, not merely a bound. -/
theorem norm_fderiv_yukawaKernel {μ : ℝ} (hμ : 0 < μ)
    {x : ℝ³} (hx : x ≠ 0) :
    ‖fderiv ℝ (yukawaKernel μ) x‖ = yukawaGradientRadialDensity μ x := by
  rw [fderiv_yukawaKernel hμ hx, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (yukawaGradientRadialDensity_nonneg μ x),
    norm_fderiv_norm (hasFDerivAt_euclideanNorm hx).differentiableAt, mul_one]

/-- Unweighted integrability of the derivative's radial norm follows
from the accepted exact Yukawa square and first moments. -/
theorem integrable_yukawaGradientRadialDensity {μ : ℝ} (hμ : 0 < μ) :
    Integrable (yukawaGradientRadialDensity μ) volume := by
  have hb : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hhalf : 0 < Real.sqrt μ / 2 := div_pos hb (by norm_num)
  have hi := ((yukawaKernel_sq_integrable (sq_pos_of_pos hhalf)).const_mul (4 * Real.pi)).add
    ((yukawaKernel_integrable (sq_pos_of_pos hb)).const_mul (Real.sqrt μ))
  apply hi.congr
  exact Eventually.of_forall (fun x => by
    simpa only [zero_mul, Real.exp_zero, one_mul, sub_zero, Pi.add_apply] using
      (weighted_yukawaGradientRadialDensity_eq (μ := μ) (a := 0) hb x).symm)

/-- Each off-origin coordinate derivative is dominated by this same L¹ radial density. -/
lemma norm_fderiv_yukawaKernel_axis_le {μ : ℝ} (hμ : 0 < μ)
    {x : ℝ³} (hx : x ≠ 0) (j : Fin 3) :
    ‖fderiv ℝ (yukawaKernel μ) x (axis j)‖ ≤ yukawaGradientRadialDensity μ x := by
  calc
    _ ≤ ‖fderiv ℝ (yukawaKernel μ) x‖ * ‖axis j‖ :=
      (fderiv ℝ (yukawaKernel μ) x).le_opNorm _
    _ = _ := by rw [norm_fderiv_yukawaKernel hμ hx, axis_norm, mul_one]

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter
open scoped InnerProductSpace
namespace StrongCoupling.Analysis.Sobolev

lemma yukawaGradient_component (μ : ℝ) (x : ℝ³) (j : Fin 3) :
    gradient (yukawaKernel μ) x j = fderiv ℝ (yukawaKernel μ) x (axis j) := by
  have he : ⟪gradient (yukawaKernel μ) x, axis j⟫_ℝ =
      fderiv ℝ (yukawaKernel μ) x (axis j) := inner_gradient_left
  simpa only [axis, EuclideanSpace.inner_single_right, mul_one, one_mul,
    starRingEnd_apply, star_trivial] using he

theorem norm_gradient_yukawaKernel {μ : ℝ} (hμ : 0 < μ)
    {x : ℝ³} (hx : x ≠ 0) :
    ‖gradient (yukawaKernel μ) x‖ = yukawaGradientRadialDensity μ x := by
  change ‖(InnerProductSpace.toDual ℝ ℝ³).symm
    (fderiv ℝ (yukawaKernel μ) x)‖ = _
  rw [(InnerProductSpace.toDual ℝ ℝ³).symm.norm_map]
  exact norm_fderiv_yukawaKernel hμ hx

/-- The exact weighted integrability assertion for the Euclidean
gradient. Its weak-derivative interpretation is supplied separately by the
cutoff integration-by-parts argument. -/
theorem integrable_exp_mul_yukawa_and_gradient {μ a : ℝ} (hμ : 0 < μ)
    (ha : 0 < a) (haμ : a < Real.sqrt μ) :
    Integrable (fun x : ℝ³ => Real.exp (a * ‖x‖) *
      (‖yukawaKernel μ x‖ + ‖gradient (yukawaKernel μ) x‖)) volume := by
  have hi := (integrable_exp_mul_yukawaKernel hμ ha haμ).add
    (integrable_exp_mul_yukawaGradientRadialDensity hμ ha haμ)
  have hn : ∀ᵐ x : ℝ³ ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp
  apply hi.congr
  filter_upwards [hn] with x hx
  change Real.exp (a * ‖x‖) * yukawaKernel μ x +
    Real.exp (a * ‖x‖) * yukawaGradientRadialDensity μ x =
      Real.exp (a * ‖x‖) * (‖yukawaKernel μ x‖ + ‖gradient (yukawaKernel μ) x‖)
  rw [Real.norm_of_nonneg (yukawaKernel_nonneg μ x), norm_gradient_yukawaKernel hμ hx]
  ring

end StrongCoupling.Analysis.Sobolev

end
