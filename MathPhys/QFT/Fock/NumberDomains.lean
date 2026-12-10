module

public import MathPhys.QFT.Fock.NumberPower
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith

/-!
# Shifted and unshifted number domains

For every nonnegative exponent, adding one to the number operator
preserves its maximal domain. This is a weighted summability comparison,
including the vacuum sector, and applies to arbitrary Fock vectors.
-/

@[expose] public section

noncomputable section

namespace Fock

theorem numberPower_domain_le_shifted (r : ℝ) (hr : 0 ≤ r) :
    (numberPower r).domain ≤ (shiftedNumberPower r).domain := by
  intro u hu
  have hs := (numberPower_domain_iff r u).mp hu
  rw [shiftedNumberPower_domain_iff]
  apply (summable_nat_add_iff 1).mp
  have ht := ((summable_nat_add_iff 1).mpr hs).mul_left ((2 : ℝ) ^ (2 * r))
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg
    (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)) _ ht
  intro n
  have hp : (0 : ℝ) ≤ (n + 1 : ℕ) := by positivity
  have h : (((n + 1 : ℕ) : ℝ) + 1) ^ (2 * r) ≤
      (2 : ℝ) ^ (2 * r) * ((n + 1 : ℕ) : ℝ) ^ (2 * r) := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hp]
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h (sq_nonneg ‖u (n + 1)‖)

theorem shiftedNumberPower_domain_le (r : ℝ) (hr : 0 ≤ r) :
    (shiftedNumberPower r).domain ≤ (numberPower r).domain := by
  intro u hu
  rw [numberPower_domain_iff]
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg n) _) (sq_nonneg _))
    (fun n => mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (Nat.cast_nonneg n) (by linarith : (n : ℝ) ≤ n + 1)
        (by positivity : 0 ≤ 2 * r)) (sq_nonneg _))
  exact (shiftedNumberPower_domain_iff r u).mp hu

theorem numberPower_domain_eq_shifted (r : ℝ) (hr : 0 ≤ r) :
    (numberPower r).domain = (shiftedNumberPower r).domain :=
  le_antisymm (numberPower_domain_le_shifted r hr) (shiftedNumberPower_domain_le r hr)

end Fock
