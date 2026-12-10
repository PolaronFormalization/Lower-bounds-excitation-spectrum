module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.NormNum

/-!
# Interpolation of an integrable L³ density

The exponent 6/5 is dual to the Sobolev exponent 6 in three dimensions.
The argument only uses measurability and the two endpoint integrals.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal NNReal

namespace StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma sixFifths_ofReal : ENNReal.ofReal (6 / 5 : ℝ) = (6 / 5 : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

private lemma sixFifths_ne_top : (6 / 5 : ℝ≥0∞) ≠ ⊤ := by
  rw [← sixFifths_ofReal]
  exact ENNReal.ofReal_ne_top

/-- Split the density at magnitude one to obtain the intermediate exponent. -/
theorem memLp_sixFifths_of_one_three {ρ : ℝ³ → ℝ}
    (h1 : MemLp ρ 1 volume) (h3 : MemLp ρ 3 volume) :
    MemLp ρ (6 / 5) volume := by
  have hi1 : Integrable (fun x => ‖ρ x‖) volume :=
    (memLp_one_iff_integrable.mp h1).norm
  have hi3 : Integrable (fun x => ‖ρ x‖ ^ (3 : ℕ)) volume :=
    h3.integrable_norm_pow (by norm_num)
  apply (integrable_norm_rpow_iff h1.aestronglyMeasurable (by norm_num) sixFifths_ne_top).mp
  have hpow : (6 / 5 : ℝ≥0∞).toReal = (6 / 5 : ℝ) := by norm_num
  rw [hpow]
  apply (hi1.add hi3).mono'
    ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 6 / 5)).comp_aestronglyMeasurable
      h1.aestronglyMeasurable.norm)
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  change ‖ρ x‖ ^ (6 / 5 : ℝ) ≤ ‖ρ x‖ + ‖ρ x‖ ^ (3 : ℕ)
  by_cases hx : ‖ρ x‖ ≤ 1
  · have h := Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg (ρ x)) hx
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 6 / 5)
    rw [Real.rpow_one] at h
    exact h.trans (le_add_of_nonneg_right (pow_nonneg (norm_nonneg (ρ x)) 3))
  · have h := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx)
      (by norm_num : (6 / 5 : ℝ) ≤ 3)
    have h' : ‖ρ x‖ ^ (6 / 5 : ℝ) ≤ ‖ρ x‖ ^ (3 : ℕ) := by
      simpa only [Real.rpow_ofNat] using h
    exact h'.trans (le_add_of_nonneg_left (norm_nonneg (ρ x)))

end StrongCoupling.Analysis.Riesz
