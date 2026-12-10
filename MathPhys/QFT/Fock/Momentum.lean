module

public import MathPhys.QFT.Fock.Configuration
public import Mathlib.Tactic.FunProp

/-!
# Sector momentum

On a bosonic configuration the field momentum has the symbol `Σ kᵢ`.
This function is measurable and symmetric under permutations of the
particles. The unbounded multiplication operator is constructed separately.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Fock

/-- Sum of the individual boson momenta. -/
def sectorMomentum (n : ℕ) (k : Configuration n) : Momentum := ∑ i, k i

@[simp] theorem sectorMomentum_zero (k : Configuration 0) : sectorMomentum 0 k = 0 := by
  simp [sectorMomentum]

/-- Splitting off one particle adds its momentum to the remaining sector. -/
theorem sectorMomentum_succ (n : ℕ) (k : Configuration (n + 1)) :
    sectorMomentum (n + 1) k = sectorMomentum n (fun i => k i.succ) + k 0 := by
  rw [sectorMomentum, Fin.sum_univ_succ, add_comm]
  rfl

/-- Permuting particles does not change their total momentum. -/
theorem sectorMomentum_permutation (n : ℕ) (τ : Equiv.Perm (Fin n)) (k : Configuration n) :
    sectorMomentum n (fun i => k (τ i)) = sectorMomentum n k := Equiv.sum_comp τ k

/-- The sector momentum symbol is measurable. -/
theorem sectorMomentum_measurable (n : ℕ) : Measurable (sectorMomentum n) := by
  unfold sectorMomentum
  fun_prop

end Fock
