module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Radial inverse powers

Powers `‖x‖^s` are locally integrable in dimension `d` when `-d < s`.
In dimension three, the inverse-square integral over a closed ball of radius
`R` is `3 * volume (ball 0 1) * max R 0`. The point value at the origin is
zero, in accordance with Lean's totalized inverse, and has no effect on the
integral. The normalization is valid for an arbitrary additive Haar measure.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory

namespace MathPhys

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  {μ : Measure E} [μ.IsAddHaarMeasure]

/-- A radial power is locally integrable above the dimension threshold. -/
theorem locallyIntegrable_norm_rpow {s : ℝ} (hs : -(Module.finrank ℝ E : ℝ) < s) :
    LocallyIntegrable (fun x : E => ‖x‖ ^ s) μ := by
  apply locallyIntegrable_of_norm_le_rpow (C := 1) (α := -s)
    (Nat.one_le_iff_ne_zero.mpr Module.finrank_pos.ne') (by linarith)
  · exact Filter.Eventually.of_forall fun x => by
      simp [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) s)]
  · exact (measurable_norm.pow measurable_const).aestronglyMeasurable

/-- The same radial powers are integrable on every closed ball. -/
theorem integrableOn_closedBall_norm_rpow {s : ℝ}
    (hs : -(Module.finrank ℝ E : ℝ) < s) (R : ℝ) :
    IntegrableOn (fun x : E => ‖x‖ ^ s) (closedBall 0 R) μ :=
  (locallyIntegrable_norm_rpow hs).integrableOn_isCompact (isCompact_closedBall _ _)

/-- Exact inverse-square integral in a three-dimensional normed space. -/
theorem integral_closedBall_inv_norm_sq (hd : Module.finrank ℝ E = 3) (R : ℝ) :
    (∫ x in closedBall (0 : E) R, (‖x‖ ^ 2)⁻¹ ∂μ) =
      3 * μ.real (ball 0 1) * max R 0 := by
  have hrad : (fun x : E => (closedBall (0 : E) R).indicator
      (fun x => (‖x‖ ^ 2)⁻¹) x) =
      (fun x : E => (Iic R).indicator (fun r : ℝ => (r ^ 2)⁻¹) ‖x‖) := by
    funext x
    simp [Set.indicator]
  rw [← integral_indicator measurableSet_closedBall, hrad, integral_fun_norm_addHaar μ]
  simp only [hd, Nat.reduceSub, Nat.cast_ofNat, nsmul_eq_mul, smul_eq_mul]
  have hcongr : (fun r : ℝ => r ^ 2 * (Iic R).indicator (fun t => (t ^ 2)⁻¹) r)
      =ᵐ[volume.restrict (Ioi 0)] (Ioc 0 R).indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with r hr
    have hr' : 0 < r := hr
    by_cases hR : r ≤ R
    · simp [Set.indicator, hr', hR, ne_of_gt hr']
    · simp [Set.indicator, hR]
  rw [integral_congr_ae hcongr, integral_indicator measurableSet_Ioc]
  simp [Measure.restrict_restrict measurableSet_Ioc, Ioc_inter_Ioi,
    measureReal_def, ENNReal.toReal_ofReal', mul_assoc]

end MathPhys
