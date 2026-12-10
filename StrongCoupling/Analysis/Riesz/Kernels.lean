module

public import StrongCoupling.Analysis.Riesz.TimeIntegrals
public import MathPhys.Analysis.Measure.Radial
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Riesz and Coulomb kernels in three dimensions

The heat representation fixes the normalization of both kernels. The
dimension threshold for local integrability comes from
`MathPhys.locallyIntegrable_norm_rpow`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Metric Filter
open scoped Topology ENNReal

namespace StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The order-one kernel `v`, with its totalized value zero at the origin. -/
def rieszKernel (x : ℝ³) : ℝ :=
  1 / (2 * Real.pi ^ 2 * ‖x‖ ^ 2)

/-- The order-two Coulomb kernel `w`, with the exact factor `1/(4π)`. -/
def coulombKernel (x : ℝ³) : ℝ :=
  1 / (4 * Real.pi * ‖x‖)

@[simp] lemma rieszKernel_zero : rieszKernel 0 = 0 := by simp [rieszKernel]
@[simp] lemma coulombKernel_zero : coulombKernel 0 = 0 := by simp [coulombKernel]

lemma rieszKernel_nonneg (x : ℝ³) : 0 ≤ rieszKernel x := by
  unfold rieszKernel
  positivity

lemma coulombKernel_nonneg (x : ℝ³) : 0 ≤ coulombKernel x := by
  unfold coulombKernel
  positivity

lemma rieszKernel_pos {x : ℝ³} (hx : x ≠ 0) :
    0 < rieszKernel x := by
  unfold rieszKernel
  have hn := norm_pos_iff.mpr hx
  positivity

lemma coulombKernel_pos {x : ℝ³} (hx : x ≠ 0) :
    0 < coulombKernel x := by
  unfold coulombKernel
  have hn := norm_pos_iff.mpr hx
  positivity

lemma measurable_rieszKernel : Measurable rieszKernel :=
  measurable_const.div (measurable_const.mul (measurable_norm.pow_const (2 : ℕ)))

lemma measurable_coulombKernel : Measurable coulombKernel :=
  measurable_const.div (measurable_const.mul measurable_norm)

/-- Exact ordinary heat representation of `v` away from its singular point. -/
theorem rieszKernel_eq_heat {x : ℝ³} (hx : x ≠ 0) :
    rieszKernel x = (1 / Real.sqrt Real.pi) *
      (∫ t in Ioi (0 : ℝ), t ^ (-(1 : ℝ) / 2) * heatKernel t x) :=
  (integral_heatKernel_weighted_time hx).symm

/-- Exact ordinary heat representation of `w` away from its singular point. -/
theorem coulombKernel_eq_heat {x : ℝ³} (hx : x ≠ 0) :
    coulombKernel x = ∫ t in Ioi (0 : ℝ), heatKernel t x :=
  (integral_heatKernel_time hx).symm

/-- The positive extended-integral form is suitable for Tonelli without a prior
spatial integrability assertion. The exceptional origin is explicitly excluded. -/
theorem ofReal_rieszKernel_eq_heat {x : ℝ³} (hx : x ≠ 0) :
    ENNReal.ofReal (rieszKernel x) = ENNReal.ofReal (1 / Real.sqrt Real.pi) *
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal
        (t ^ (-(1 : ℝ) / 2) * heatKernel t x) := by
  rw [rieszKernel_eq_heat hx, ENNReal.ofReal_mul (by positivity)]
  congr 1
  apply ofReal_integral_eq_lintegral_ofReal (integrableOn_heatKernel_weighted_time hx)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact mul_nonneg (Real.rpow_nonneg ht.le _) (heatKernel_nonneg ht x)

theorem ofReal_coulombKernel_eq_heat {x : ℝ³} (hx : x ≠ 0) :
    ENNReal.ofReal (coulombKernel x) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (heatKernel t x) := by
  rw [coulombKernel_eq_heat hx]
  apply ofReal_integral_eq_lintegral_ofReal (integrableOn_heatKernel_time hx)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact heatKernel_nonneg ht x

lemma rieszKernel_eq_radial_power : rieszKernel =
    fun x : ℝ³ => (2 * Real.pi ^ 2)⁻¹ * ‖x‖ ^ (-(2 : ℝ)) := by
  funext x
  have hp : ‖x‖ ^ (-(2 : ℝ)) = (‖x‖ ^ 2)⁻¹ := by norm_num
  rw [hp]
  simp only [rieszKernel, one_div, mul_inv_rev]
  ring

lemma coulombKernel_eq_radial_power : coulombKernel =
    fun x : ℝ³ => (4 * Real.pi)⁻¹ * ‖x‖ ^ (-(1 : ℝ)) := by
  funext x
  rw [Real.rpow_neg_one]
  simp only [coulombKernel, one_div, mul_inv_rev]
  ring

theorem locallyIntegrable_rieszKernel : LocallyIntegrable rieszKernel volume := by
  rw [rieszKernel_eq_radial_power]
  exact (MathPhys.locallyIntegrable_norm_rpow (E := ℝ³) (μ := volume)
    (s := -(2 : ℝ)) (by norm_num)).smul ((2 * Real.pi ^ 2)⁻¹)

theorem locallyIntegrable_coulombKernel : LocallyIntegrable coulombKernel volume := by
  rw [coulombKernel_eq_radial_power]
  exact (MathPhys.locallyIntegrable_norm_rpow (E := ℝ³) (μ := volume)
    (s := -(1 : ℝ)) (by norm_num)).smul ((4 * Real.pi)⁻¹)

lemma integrableOn_ball_rieszKernel (R : ℝ) (_hR : 0 < R) :
    IntegrableOn rieszKernel (ball 0 R) volume :=
  (locallyIntegrable_rieszKernel.integrableOn_isCompact
    (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

lemma integrableOn_ball_coulombKernel (R : ℝ) (_hR : 0 < R) :
    IntegrableOn coulombKernel (ball 0 R) volume :=
  (locallyIntegrable_coulombKernel.integrableOn_isCompact
    (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

end StrongCoupling.Analysis.Riesz
