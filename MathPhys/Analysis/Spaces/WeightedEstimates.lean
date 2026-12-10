module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Elementary estimates for normalized weights

Dividing a numerator by a positive weight bounded below by one is stable
under changes of both numerator and weight. The estimate below is useful
for operator-norm continuity of bounded normalized multipliers.
-/

@[expose] public section

namespace MathPhys

/-- Normalized coefficients vary by at most the numerator and denominator changes. -/
theorem normalized_sub_le (a b s t : ℝ) (hs : 1 ≤ s) (ht : 0 < t) (hb : |b| ≤ t) :
    |a / s - b / t| ≤ |a - b| + |s - t| := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have he : a / s - b / t = (a - b) / s + (b / t) * ((t - s) / s) := by
    field_simp
    ring
  have h₁ : |(a - b) / s| ≤ |a - b| := by
    rw [abs_div, abs_of_pos hs0]
    exact (div_le_iff₀ hs0).mpr (le_mul_of_one_le_right (abs_nonneg _) hs)
  have h₂ : |b / t| ≤ 1 := by
    rw [abs_div, abs_of_pos ht]
    exact (div_le_one ht).mpr hb
  have h₃ : |(t - s) / s| ≤ |s - t| := by
    rw [abs_div, abs_of_pos hs0, abs_sub_comm t s]
    exact (div_le_iff₀ hs0).mpr (le_mul_of_one_le_right (abs_nonneg _) hs)
  rw [he]
  calc
    _ ≤ |(a - b) / s| + |(b / t) * ((t - s) / s)| := abs_add_le _ _
    _ = |(a - b) / s| + |b / t| * |(t - s) / s| := by rw [abs_mul]
    _ ≤ |a - b| + 1 * |s - t| :=
      add_le_add h₁ (mul_le_mul h₂ h₃ (abs_nonneg _) zero_le_one)
    _ = _ := by rw [one_mul]

end MathPhys
