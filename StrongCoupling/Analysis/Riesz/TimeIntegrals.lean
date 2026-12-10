module

public import StrongCoupling.Analysis.Riesz.HeatKernel
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Time integrals of the heat kernel

The integral with respect to time gives the Coulomb kernel. Weighting time
by `t^(-1/2) / √π` gives the order-one Riesz kernel. All spatial evaluation
points in these identities lie away from the origin.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Set

namespace StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private def heatTimePrefactor : ℝ := (4 * Real.pi) ^ (-(3 : ℝ) / 2)

private lemma heatTimePrefactor_eq :
    heatTimePrefactor = (8 * Real.pi * Real.sqrt Real.pi)⁻¹ := by
  have hA : 0 < 4 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have he : -(3 : ℝ) / 2 = -(1 + 1 / 2) := by norm_num
  unfold heatTimePrefactor
  rw [he, Real.rpow_neg hA.le, Real.rpow_add hA, Real.rpow_one, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num
  field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr Real.pi_pos).ne']
  ring

private lemma heat_substitution_neg_two (x : ℝ³) {z : ℝ} (hz : 0 < z) :
    (|(-2 : ℝ)| * z ^ ((-2 : ℝ) - 1)) * heatKernel (z ^ (-2 : ℝ)) x =
      (2 * heatTimePrefactor) * Real.exp (-(‖x‖ ^ 2 / 4) * z ^ 2) := by
  have hpow : (z ^ (-2 : ℝ)) ^ (-(3 : ℝ) / 2) = z ^ 3 := by
    rw [← Real.rpow_mul hz.le]
    norm_num
  have hzm2 : z ^ (-2 : ℝ) = (z ^ 2)⁻¹ := by norm_num
  have hzm3 : z ^ ((-2 : ℝ) - 1) = (z ^ 3)⁻¹ := by norm_num
  have he : -‖x‖ ^ 2 / (4 * z ^ (-2 : ℝ)) = -(‖x‖ ^ 2 / 4) * z ^ 2 := by
    rw [hzm2]
    field_simp [hz.ne']
  unfold heatKernel
  rw [Real.mul_rpow (by positivity : 0 ≤ 4 * Real.pi) (Real.rpow_nonneg hz.le _),
    hpow, he, hzm3]
  change _ = 2 * (4 * Real.pi) ^ (-(3 : ℝ) / 2) * _
  norm_num
  field_simp [hz.ne']

private lemma heat_substitution_neg_one (x : ℝ³) {z : ℝ} (hz : 0 < z) :
    (|(-1 : ℝ)| * z ^ ((-1 : ℝ) - 1)) *
        ((z ^ (-1 : ℝ)) ^ (-(1 : ℝ) / 2) * heatKernel (z ^ (-1 : ℝ)) x) =
      heatTimePrefactor * Real.exp (-(‖x‖ ^ 2 / 4) * z) := by
  have hzpow : 0 < z ^ (-1 : ℝ) := Real.rpow_pos_of_pos hz _
  have hcoeff : (z ^ (-1 : ℝ)) ^ (-(1 : ℝ) / 2) *
      (z ^ (-1 : ℝ)) ^ (-(3 : ℝ) / 2) = z ^ 2 := by
    rw [← Real.rpow_add hzpow, ← Real.rpow_mul hz.le]
    norm_num
  have hzm1 : z ^ (-1 : ℝ) = z⁻¹ := Real.rpow_neg_one z
  have hzm2 : z ^ ((-1 : ℝ) - 1) = (z ^ 2)⁻¹ := by norm_num
  have he : -‖x‖ ^ 2 / (4 * z ^ (-1 : ℝ)) = -(‖x‖ ^ 2 / 4) * z := by
    rw [hzm1]
    field_simp [hz.ne']
  unfold heatKernel
  rw [Real.mul_rpow (by positivity : 0 ≤ 4 * Real.pi) hzpow.le, he]
  calc
    _ = z ^ ((-1 : ℝ) - 1) * heatTimePrefactor *
        ((z ^ (-1 : ℝ)) ^ (-(1 : ℝ) / 2) *
          (z ^ (-1 : ℝ)) ^ (-(3 : ℝ) / 2)) * Real.exp (-(‖x‖ ^ 2 / 4) * z) := by
      norm_num [heatTimePrefactor]
      ring
    _ = _ := by
      rw [hcoeff, hzm2]
      field_simp [hz.ne']

lemma integrableOn_heatKernel_time {x : ℝ³} (hx : x ≠ 0) :
    IntegrableOn (fun t : ℝ => heatKernel t x) (Ioi 0) volume := by
  have hc : 0 < ‖x‖ ^ 2 / 4 := div_pos (sq_pos_of_pos (norm_pos_iff.mpr hx)) (by norm_num)
  apply (integrableOn_Ioi_comp_rpow_iff (fun t => heatKernel t x)
    (p := (-2 : ℝ)) (by norm_num)).mp
  have hg := ((integrable_exp_neg_mul_sq hc).integrableOn (s := Ioi (0 : ℝ))).const_mul
    (2 * heatTimePrefactor)
  apply hg.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  change (2 * heatTimePrefactor) * Real.exp (-(‖x‖ ^ 2 / 4) * z ^ 2) = _
  exact (heat_substitution_neg_two x hz).symm

lemma integrableOn_heatKernel_weighted_time {x : ℝ³} (hx : x ≠ 0) :
    IntegrableOn (fun t : ℝ => t ^ (-(1 : ℝ) / 2) * heatKernel t x) (Ioi 0) volume := by
  have hc : 0 < ‖x‖ ^ 2 / 4 := div_pos (sq_pos_of_pos (norm_pos_iff.mpr hx)) (by norm_num)
  apply (integrableOn_Ioi_comp_rpow_iff
    (fun t => t ^ (-(1 : ℝ) / 2) * heatKernel t x)
    (p := (-1 : ℝ)) (by norm_num)).mp
  have hg := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) 0).const_mul heatTimePrefactor
  apply hg.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  change heatTimePrefactor * Real.exp (-(‖x‖ ^ 2 / 4) * z) = _
  exact (heat_substitution_neg_one x hz).symm

/-- Integrating the heat kernel in time gives the Coulomb kernel. -/
theorem integral_heatKernel_time {x : ℝ³} (hx : x ≠ 0) :
    (∫ t in Ioi (0 : ℝ), heatKernel t x) = 1 / (4 * Real.pi * ‖x‖) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hc : 0 < ‖x‖ ^ 2 / 4 := by positivity
  have hsub := integral_comp_rpow_Ioi (fun t => heatKernel t x)
    (p := (-2 : ℝ)) (by norm_num)
  have hroot : Real.sqrt (Real.pi / (‖x‖ ^ 2 / 4)) = 2 * Real.sqrt Real.pi / ‖x‖ := by
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq_eq_abs, abs_of_pos hr]
    norm_num
    field_simp [hr.ne']
  calc
    (∫ t in Ioi (0 : ℝ), heatKernel t x) =
        ∫ z in Ioi (0 : ℝ), (|(-2 : ℝ)| * z ^ ((-2 : ℝ) - 1)) *
          heatKernel (z ^ (-2 : ℝ)) x := hsub.symm
    _ = ∫ z in Ioi (0 : ℝ), (2 * heatTimePrefactor) *
        Real.exp (-(‖x‖ ^ 2 / 4) * z ^ 2) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro z hz
      dsimp only
      exact heat_substitution_neg_two x hz
    _ = (2 * heatTimePrefactor) * (Real.sqrt (Real.pi / (‖x‖ ^ 2 / 4)) / 2) := by
      rw [integral_const_mul, integral_gaussian_Ioi]
    _ = _ := by
      rw [hroot, heatTimePrefactor_eq]
      field_simp [hr.ne', Real.pi_ne_zero, (Real.sqrt_pos.mpr Real.pi_pos).ne']
      ring

/-- The weighted heat representation of the order-one Riesz kernel, with the
factor `1/√π` outside the time integral. -/
theorem integral_heatKernel_weighted_time {x : ℝ³} (hx : x ≠ 0) :
    (1 / Real.sqrt Real.pi) *
      (∫ t in Ioi (0 : ℝ), t ^ (-(1 : ℝ) / 2) * heatKernel t x) =
        1 / (2 * Real.pi ^ 2 * ‖x‖ ^ 2) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hc : 0 < ‖x‖ ^ 2 / 4 := by positivity
  have hsub := integral_comp_rpow_Ioi
    (fun t => t ^ (-(1 : ℝ) / 2) * heatKernel t x)
    (p := (-1 : ℝ)) (by norm_num)
  have hi : (∫ t in Ioi (0 : ℝ), t ^ (-(1 : ℝ) / 2) * heatKernel t x) =
      heatTimePrefactor / (‖x‖ ^ 2 / 4) := by
    calc
      _ = ∫ z in Ioi (0 : ℝ), (|(-1 : ℝ)| * z ^ ((-1 : ℝ) - 1)) *
          ((z ^ (-1 : ℝ)) ^ (-(1 : ℝ) / 2) * heatKernel (z ^ (-1 : ℝ)) x) := hsub.symm
      _ = ∫ z in Ioi (0 : ℝ), heatTimePrefactor * Real.exp (-(‖x‖ ^ 2 / 4) * z) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro z hz
        dsimp only
        exact heat_substitution_neg_one x hz
      _ = _ := by
        rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hc) 0]
        simp
        ring
  rw [hi, heatTimePrefactor_eq]
  field_simp [hr.ne', Real.pi_ne_zero, (Real.sqrt_pos.mpr Real.pi_pos).ne']
  ring_nf
  rw [Real.sq_sqrt Real.pi_pos.le]

end StrongCoupling.Analysis.Riesz
