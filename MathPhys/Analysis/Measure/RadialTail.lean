module

public import MathPhys.Analysis.Measure.Radial
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Radial inverse fourth powers at infinity

In dimension three, the inverse fourth power of the radius is integrable
outside every positive-radius ball. Its integral is the area of the unit
sphere divided by the cutoff radius. This is the scalar estimate behind
the ultraviolet tails of the Fröhlich interaction.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory

namespace MathPhys

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

private theorem radial_tail_identity (R r : ℝ) (hr : 0 < r) :
    r ^ 2 * (Ioi R).indicator (fun t : ℝ => (t ^ 4)⁻¹) r =
      (Ioi R).indicator (fun t : ℝ => t ^ (-2 : ℝ)) r := by
  by_cases hR : R < r
  · simp only [Set.indicator_of_mem (show r ∈ Ioi R from hR)]
    rw [Real.rpow_neg hr.le, Real.rpow_ofNat]
    field_simp
  · simp only [Set.indicator_of_notMem (show r ∉ Ioi R from hR), mul_zero]

/-- Integrability of the inverse fourth power outside a positive closed ball. -/
theorem integrableOn_compl_closedBall_inv_norm_pow_four
    (hd : Module.finrank ℝ E = 3) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun x : E => (‖x‖ ^ 4)⁻¹) (closedBall 0 R)ᶜ μ := by
  rw [← integrable_indicator_iff measurableSet_closedBall.compl]
  have he : (closedBall (0 : E) R)ᶜ.indicator (fun x => (‖x‖ ^ 4)⁻¹) =
      (fun x : E => (Ioi R).indicator (fun r : ℝ => (r ^ 4)⁻¹) ‖x‖) := by
    funext x
    simp [Set.indicator, not_le]
  rw [he, integrable_fun_norm_addHaar μ]
  simp only [hd, Nat.reduceSub, smul_eq_mul]
  have hi : Integrable ((Ioi R).indicator (fun r : ℝ => r ^ (-2 : ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR)
  refine (hi.mono_measure Measure.restrict_le_self).congr ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr
  exact (radial_tail_identity R r hr).symm

/-- The exact inverse fourth-power tail integral in dimension three. -/
theorem integral_compl_closedBall_inv_norm_pow_four
    (hd : Module.finrank ℝ E = 3) {R : ℝ} (hR : 0 < R) :
    (∫ x in (closedBall (0 : E) R)ᶜ, (‖x‖ ^ 4)⁻¹ ∂μ) =
      3 * μ.real (ball 0 1) / R := by
  have he : (closedBall (0 : E) R)ᶜ.indicator (fun x => (‖x‖ ^ 4)⁻¹) =
      (fun x : E => (Ioi R).indicator (fun r : ℝ => (r ^ 4)⁻¹) ‖x‖) := by
    funext x
    simp [Set.indicator, not_le]
  rw [← integral_indicator measurableSet_closedBall.compl, he,
    integral_fun_norm_addHaar μ]
  simp only [hd, Nat.reduceSub, Nat.cast_ofNat, nsmul_eq_mul, smul_eq_mul]
  have hc : (fun r : ℝ => r ^ 2 * (Ioi R).indicator (fun t : ℝ => (t ^ 4)⁻¹) r)
      =ᵐ[volume.restrict (Ioi 0)] (Ioi R).indicator (fun r : ℝ => r ^ (-2 : ℝ)) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr
    exact radial_tail_identity R r hr
  rw [integral_congr_ae hc, integral_indicator measurableSet_Ioi,
    Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi hR.le),
    integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR]
  norm_num [Real.rpow_neg_one, div_eq_mul_inv, mul_assoc]

end MathPhys
