module

public import MathPhys.Analysis.Operators.Adjoint

/-!
# Self-adjoint operators

For unbounded operators, self-adjointness includes equality of domains.
Mathlib's `IsSelfAdjoint` already entails density of the operator domain.
In particular, one self-adjoint operator cannot properly extend another.
-/

@[expose] public section

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- Self-adjointness is equivalent to density together with adjoint equality. -/
theorem isSelfAdjoint_iff_dense_adjoint_eq (A : H →ₗ.[ℂ] H) :
    IsSelfAdjoint A ↔ Dense (A.domain : Set H) ∧ A.adjoint = A := by
  constructor
  · intro h
    exact ⟨h.dense_domain, LinearPMap.isSelfAdjoint_def.mp h⟩
  · intro h
    exact LinearPMap.isSelfAdjoint_def.mpr h.2

/-- A self-adjoint extension of a self-adjoint operator is equal to it. -/
theorem eq_of_le_of_isSelfAdjoint {A B : H →ₗ.[ℂ] H}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (h : A ≤ B) : A = B := by
  apply le_antisymm h
  have hab := adjoint_le_of_le hA.dense_domain hB.dense_domain h
  rw [LinearPMap.isSelfAdjoint_def.mp hA, LinearPMap.isSelfAdjoint_def.mp hB] at hab
  exact hab

end LinearPMap
