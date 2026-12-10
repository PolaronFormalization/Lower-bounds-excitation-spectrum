module

public import MathPhys.Analysis.Forms.Representation

/-!
# Real structures and associated operator graphs

If antiunitary energy and ambient involutions intertwine the physical
embedding and conjugate the form values, the complete associated operator
graph is invariant. The proof uses the exact weak graph characterization
and therefore includes operator-domain membership.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace MathPhys.CoerciveForm

variable {Q H : Type*}
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A real physical form determines an operator invariant under its actual conjugation. -/
theorem associatedOperator_graph_conjugation
    (q : CoerciveForm Q H) (T : Q ≃ₗᵢ⋆[ℂ] Q) (C : H ≃ₗᵢ⋆[ℂ] H)
    (hC : ∀ u, C (C u) = u)
    (hinner : ∀ u v, ⟪C u, C v⟫_ℂ = (starRingEnd ℂ) ⟪u, v⟫_ℂ)
    (hJ : ∀ u, q.embedding (T u) = C (q.embedding u))
    (hq : ∀ u v, q.form (T u) (T v) = (starRingEnd ℂ) (q.form u v))
    (u v : H) :
    (C u, C v) ∈ q.associatedOperator.graph ↔ (u, v) ∈ q.associatedOperator.graph := by
  have forward (x y : H) (h : (x, y) ∈ q.associatedOperator.graph) :
      (C x, C y) ∈ q.associatedOperator.graph := by
    obtain ⟨a, ha, hw⟩ := (q.associatedOperator_isAssociatedWith x y).mp h
    apply (q.associatedOperator_isAssociatedWith (C x) (C y)).mpr
    refine ⟨T a, (hJ a).trans (congrArg C ha), ?_⟩
    intro b
    obtain ⟨c, rfl⟩ := T.surjective b
    rw [hq, hw, hJ, hinner]
  constructor
  · intro h
    simpa only [hC] using forward (C u) (C v) h
  · exact forward u v

end MathPhys.CoerciveForm
