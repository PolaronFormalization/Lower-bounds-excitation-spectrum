module

public import Froehlich.Fiber.Symbol
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith

/-!
# Fiber energy and graph weights

The form-domain weight is `√(1 + h₀)`, where `h₀` is the free energy symbol.
The graph-domain weight is `√(1 + h₀²)`. These weights are measurable,
permutation-invariant, and bounded below by one. The complete weighted
Hilbert spaces and maximal operators require further construction.
-/

@[expose] public section

noncomputable section

namespace Froehlich.Fiber

/-- The weight for the free energy norm. -/
def energyWeight (P : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) : ℝ :=
  Real.sqrt (1 + freeSymbol P n k)

/-- The weight for the free graph norm. -/
def graphWeight (P : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) : ℝ :=
  Real.sqrt (1 + freeSymbol P n k ^ 2)

theorem energyWeight_measurable (P : Fock.Momentum) (n : ℕ) : Measurable (energyWeight P n) :=
  (measurable_const.add (freeSymbol_measurable P n)).sqrt

theorem graphWeight_measurable (P : Fock.Momentum) (n : ℕ) : Measurable (graphWeight P n) :=
  (measurable_const.add ((freeSymbol_measurable P n).pow_const 2)).sqrt

theorem one_le_energyWeight (P : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) :
    1 ≤ energyWeight P n k := by
  apply Real.le_sqrt_of_sq_le
  linarith [freeSymbol_nonneg P n k]

theorem one_le_graphWeight (P : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) :
    1 ≤ graphWeight P n k := by
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (freeSymbol P n k)]

theorem energyWeight_sq (P : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) :
    energyWeight P n k ^ 2 = 1 + freeSymbol P n k :=
  Real.sq_sqrt (by linarith [freeSymbol_nonneg P n k])

theorem energyWeight_permutation (P : Fock.Momentum) (n : ℕ) (τ : Equiv.Perm (Fin n))
    (k : Fock.Configuration n) : energyWeight P n (fun i => k (τ i)) = energyWeight P n k := by
  simp only [energyWeight, freeSymbol_permutation]

theorem graphWeight_permutation (P : Fock.Momentum) (n : ℕ) (τ : Equiv.Perm (Fin n))
    (k : Fock.Configuration n) : graphWeight P n (fun i => k (τ i)) = graphWeight P n k := by
  simp only [graphWeight, freeSymbol_permutation]

end Froehlich.Fiber
