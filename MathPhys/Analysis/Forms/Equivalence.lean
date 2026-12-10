module

public import MathPhys.Analysis.Forms.Unitary

/-!
# Identifying independently constructed form operators

Two forms may use different complete energy coordinates and different
ambient Hilbert spaces. If a bijective change of energy coordinates
preserves the form and intertwines the embeddings with an ambient
unitary, their associated operators are unitarily conjugate. The proof
compares the complete weak graphs, so it includes the domains.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace MathPhys.CoerciveForm

variable {Q R H K : Type*}
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Equality of physical forms under an energy-coordinate equivalence determines the operators. -/
theorem associatedOperator_unitaryConj_eq
    (q : CoerciveForm Q H) (r : CoerciveForm R K)
    (T : Q ≃ₗ[ℂ] R) (U : H ≃ₗᵢ[ℂ] K)
    (hJ : ∀ u, r.embedding (T u) = U (q.embedding u))
    (hq : ∀ u v, r.form (T u) (T v) = q.form u v) :
    q.associatedOperator.unitaryConj U = r.associatedOperator := by
  apply LinearPMap.eq_of_eq_graph
  apply Submodule.ext
  rintro ⟨x, y⟩
  rw [LinearPMap.unitaryConj_graph_iff, q.associatedOperator_isAssociatedWith,
    r.associatedOperator_isAssociatedWith]
  constructor
  · rintro ⟨u, hu, he⟩
    refine ⟨T u, ?_, ?_⟩
    · rw [hJ, hu, U.apply_symm_apply]
    · intro w
      obtain ⟨v, rfl⟩ := T.surjective w
      rw [hq, he, hJ, U.inner_map_eq_flip]
  · rintro ⟨w, hw, he⟩
    obtain ⟨u, rfl⟩ := T.surjective w
    refine ⟨u, ?_, ?_⟩
    · rw [hJ] at hw
      exact (U.symm_apply_apply _).symm.trans (congrArg U.symm hw)
    · intro v
      have h := he (T v)
      rw [hq, hJ, U.inner_map_eq_flip] at h
      exact h

omit [CompleteSpace Q] [CompleteSpace R] [CompleteSpace H] [CompleteSpace K] in
/-- The physical form domains transform under the same ambient unitary. -/
theorem domain_unitary_eq
    (q : CoerciveForm Q H) (r : CoerciveForm R K)
    (T : Q ≃ₗ[ℂ] R) (U : H ≃ₗᵢ[ℂ] K)
    (hJ : ∀ u, r.embedding (T u) = U (q.embedding u)) :
    r.domain = q.domain.map U.toLinearMap := by
  ext x
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨u, rfl⟩ := T.surjective w
    exact ⟨q.embedding u, ⟨u, rfl⟩, (hJ u).symm⟩
  · rintro ⟨y, ⟨u, rfl⟩, rfl⟩
    exact ⟨T u, hJ u⟩

end MathPhys.CoerciveForm
