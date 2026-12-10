module

public import MathPhys.QFT.ParticleField.Basic
public import MathPhys.QFT.Fock.Momentum
public import Mathlib.Tactic.Positivity

/-!
# Free fiber energy

At fixed total momentum `P`, the free energy in the `n`-boson sector is
`‖Σ kᵢ - P‖² + n`. This equals `‖P - Σ kᵢ‖² + n` and is a measurable,
permutation-invariant nonnegative symbol. Its maximal multiplication
operator will give the free fiber Hamiltonian.
-/

@[expose] public section

noncomputable section

namespace Froehlich.Fiber

/-- The free fiber energy symbol. -/
def freeSymbol (P : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) : ℝ :=
  ‖Fock.sectorMomentum n k - P‖ ^ 2 + (n : ℝ)

theorem freeSymbol_nonneg (P : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) :
    0 ≤ freeSymbol P n k := by unfold freeSymbol; positivity

@[simp] theorem freeSymbol_vacuum (P : Fock.Momentum) (k : Fock.Configuration 0) :
    freeSymbol P 0 k = ‖P‖ ^ 2 := by simp [freeSymbol]

theorem freeSymbol_measurable (P : Fock.Momentum) (n : ℕ) : Measurable (freeSymbol P n) :=
  (((Fock.sectorMomentum_measurable n).sub measurable_const).norm.pow_const 2).add measurable_const

theorem freeSymbol_permutation (P : Fock.Momentum) (n : ℕ) (τ : Equiv.Perm (Fin n))
    (k : Fock.Configuration n) : freeSymbol P n (fun i => k (τ i)) = freeSymbol P n k := by
  simp only [freeSymbol, Fock.sectorMomentum_permutation]

end Froehlich.Fiber
