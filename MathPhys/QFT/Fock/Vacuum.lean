module

public import MathPhys.QFT.Fock.Basic

/-!
# Vacuum vector

The normalized vacuum is the vector with zero-particle component equal to
one and all positive-particle components equal to zero.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace Fock

/-- The normalized vacuum vector. -/
def vacuum : Space := lp.single 2 0 (1 : ℂ)

@[simp] theorem vacuum_zero : vacuum 0 = (1 : ℂ) :=
  lp.single_apply_self (E := Sector) 2 0 (1 : ℂ)

@[simp] theorem vacuum_succ (n : ℕ) : vacuum (n + 1) = 0 :=
  lp.single_apply_ne (E := Sector) 2 0 (1 : ℂ) (Nat.succ_ne_zero n)

@[simp] theorem vacuum_norm : ‖vacuum‖ = 1 := by
  have h := lp.norm_single (E := Sector) (by norm_num : (0 : ℝ≥0∞) < 2) 0 (1 : ℂ)
  exact h.trans (norm_one : ‖(1 : ℂ)‖ = 1)

end Fock
