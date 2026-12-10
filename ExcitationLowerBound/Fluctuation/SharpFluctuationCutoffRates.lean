import ExcitationLowerBound.Ground.Quadrature.CoarseCutoffRates

/-!
# Sharp Fluctuation Cutoff Rates
-/

section

/-! Rational exponent comparisons used in the zero-momentum lower bound.
-/
namespace Real

/-- On the large-coupling range, a larger decay exponent gives a smaller error. -/
theorem neg_rpow_le_neg_rpow_of_one_le {α r s : ℝ}
    (hα : 1 ≤ α) (hrs : s ≤ r) : α ^ (-r) ≤ α ^ (-s) := by
  exact rpow_le_rpow_of_exponent_le hα (neg_le_neg hrs)

/-- The shifted cutoff contributes at most twice the larger of its two costs. -/
theorem shifted_cutoff_error_le {α : ℝ} (hα : 1 ≤ α) :
    α ^ (-(2 : ℝ)) * (α ^ (-(1 / 29 : ℝ)) + α ^ (-(56 / 29 : ℝ))) ≤
      2 * α ^ (-(2 : ℝ) - 1 / 29) := by
  have hp : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have h₂ := neg_rpow_le_neg_rpow_of_one_le hα
    (show (1 / 29 : ℝ) ≤ 56 / 29 by norm_num)
  calc
    _ ≤ α ^ (-(2 : ℝ)) * (α ^ (-(1 / 29 : ℝ)) + α ^ (-(1 / 29 : ℝ))) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl h₂) (rpow_nonneg hp.le _)
    _ = 2 * α ^ (-(2 : ℝ) - 1 / 29) := by
      rw [mul_add, ← rpow_add hp, sub_eq_add_neg]
      ring

/-- The shifted cutoff decays faster than the final comparison error. -/
theorem comparison_error_le_final_error {α : ℝ} (hα : 1 ≤ α) :
    α ^ (-(2 : ℝ) - 1 / 29) ≤ α ^ (-(2 : ℝ) - 1 / 58) := by
  apply rpow_le_rpow_of_exponent_le hα
  norm_num

end Real

end

section

noncomputable section
namespace Spatial.Analysis

lemma sharpFluctuationCutoff_mass_rate (α : ℝ) (ha : 1 ≤ α) :
    α^(-(2:ℝ)/29)/sharpQuadratureCutoffFraction α=α^(-(1:ℝ)/29) := by
  have hp : 0 < α := lt_of_lt_of_le zero_lt_one ha
  unfold sharpQuadratureCutoffFraction
  rw [←Real.rpow_sub hp]
  congr 1
  norm_num

lemma sharpFluctuationCutoff_energy_rate (α : ℝ) (ha : 1 ≤ α) :
    α^(-(2:ℝ)-2/29)/sharpQuadratureCutoffFraction α+
      α⁻¹^4/(sharpQuadratureCutoffFraction α)^2 =
    α^(-(2:ℝ))*(α^(-(1:ℝ)/29)+α^(-(56:ℝ)/29)) := by
  have hp : 0 < α := lt_of_lt_of_le zero_lt_one ha
  unfold sharpQuadratureCutoffFraction
  rw [←Real.rpow_sub hp,←Real.rpow_natCast,←Real.rpow_natCast,
    ←Real.rpow_mul hp.le,←Real.rpow_neg_one,←Real.rpow_mul hp.le,←Real.rpow_sub hp]
  rw [mul_add,←Real.rpow_add hp,←Real.rpow_add hp]
  congr 1 <;> congr 1 <;> norm_num

lemma sharpFluctuationCutoff_scaled_energy_rate (α : ℝ) (ha : 1 ≤ α) :
    α^2*(α^(-(2:ℝ)-2/29)/sharpQuadratureCutoffFraction α+
      α⁻¹^4/(sharpQuadratureCutoffFraction α)^2) ≤ 2*sharpQuadratureErrorRate α := by
  have hp : 0 < α := lt_of_lt_of_le zero_lt_one ha
  rw [sharpFluctuationCutoff_energy_rate α ha]
  have hcancel : α^2*α^(-(2:ℝ))=1 := by
    rw [←Real.rpow_two,←Real.rpow_add hp]
    norm_num
  rw [←mul_assoc,hcancel,one_mul]
  have h₁ := (sharpQuadrature_faster_rates α ha).1
  have h₂ : α^(-(56:ℝ)/29) ≤ sharpQuadratureErrorRate α :=
    Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
  linarith

end Spatial.Analysis

end
end
