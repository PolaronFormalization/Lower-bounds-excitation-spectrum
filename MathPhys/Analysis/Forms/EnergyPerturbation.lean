module

public import MathPhys.Analysis.Forms.EnergyRestriction

/-!
# Identifying an energy-form perturbation with an operator sum

Suppose a closed form on the same energy space is the free form plus the
pairing with a symmetric bounded energy-space map. Kato–Rellich constructs
the operator sum on the full free operator domain. The representation
identity then identifies that sum with the form-associated operator, so
the equality includes the complete operator domain and its action.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace MathPhys.EnergyForm

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace Q] [CompleteSpace H]

/-- A bounded symmetric energy-space perturbation has exactly the free operator domain. -/
theorem associatedOperator_eq_perturb (q : EnergyForm Q H) (V : Q →L[ℂ] H)
    (hV : ∀ u v, ⟪V u, q.embedding v⟫_ℂ = ⟪q.embedding u, V v⟫_ℂ)
    (r : CoerciveForm Q H) (hJ : r.embedding = q.embedding)
    (hr : ∀ u v, r.form u v = q.form u v + ⟪q.embedding u, V v⟫_ℂ) :
    r.associatedOperator = q.toCoerciveForm.associatedOperator.perturb (q.operatorRestriction V) := by
  symm
  apply r.associatedOperator_eq_of_form_identity _
    (q.operatorRestriction_perturb_isSelfAdjoint V hV)
  intro x
  change q.toCoerciveForm.associatedOperator.domain at x
  refine ⟨q.toCoerciveForm.formCoordinate x, ?_, ?_⟩
  · rw [hJ]
    exact q.toCoerciveForm.formCoordinate_embedding x
  · intro v
    rw [hr, hJ]
    change q.toCoerciveForm.form v (q.toCoerciveForm.formCoordinate x) +
      ⟪q.embedding v, V (q.toCoerciveForm.formCoordinate x)⟫_ℂ =
        ⟪q.embedding v, q.toCoerciveForm.associatedOperator x + q.operatorRestriction V x⟫_ℂ
    rw [q.toCoerciveForm.associatedOperator_form_identity, inner_add_right]
    rfl

theorem associatedOperator_domain_eq (q : EnergyForm Q H) (V : Q →L[ℂ] H)
    (hV : ∀ u v, ⟪V u, q.embedding v⟫_ℂ = ⟪q.embedding u, V v⟫_ℂ)
    (r : CoerciveForm Q H) (hJ : r.embedding = q.embedding)
    (hr : ∀ u v, r.form u v = q.form u v + ⟪q.embedding u, V v⟫_ℂ) :
    r.associatedOperator.domain = q.toCoerciveForm.associatedOperator.domain := by
  rw [q.associatedOperator_eq_perturb V hV r hJ hr]
  rfl

end MathPhys.EnergyForm
