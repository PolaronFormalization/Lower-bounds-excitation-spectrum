module

public import MathPhys.Analysis.Forms.Representation
public import MathPhys.Analysis.Operators.Unitary

/-!
# Unitary transport of forms

A unitary change of the ambient Hilbert space transports a form by composing
its embedding with the unitary. The energy space, form and coercivity
constants remain the same. The associated operator is transported by
conjugation, including its whole domain and action.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace MathPhys.CoerciveForm

variable {Q H K : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Transport a form by the unitary change of ambient coordinates `U`. -/
def unitaryTransport (q : CoerciveForm Q H) (U : H ≃ₗᵢ[ℂ] K) : CoerciveForm Q K where
  embedding := U.toContinuousLinearEquiv.toContinuousLinearMap.comp q.embedding
  embedding_injective := U.injective.comp q.embedding_injective
  embedding_dense := U.surjective.denseRange.comp q.embedding_dense U.continuous
  form := q.form
  hermitian := q.hermitian
  continuous_form := q.continuous_form
  shift := q.shift
  lower := q.lower
  upper := q.upper
  lower_pos := q.lower_pos
  lower_le_upper := q.lower_le_upper
  lower_bound u := by
    change q.lower * ‖u‖ ^ 2 ≤ q.form.diagonal u + q.shift * ‖U (q.embedding u)‖ ^ 2
    rw [U.norm_map]
    exact q.lower_bound u
  upper_bound u := by
    change q.form.diagonal u + q.shift * ‖U (q.embedding u)‖ ^ 2 ≤ q.upper * ‖u‖ ^ 2
    rw [U.norm_map]
    exact q.upper_bound u

@[simp] theorem unitaryTransport_embedding (q : CoerciveForm Q H)
    (U : H ≃ₗᵢ[ℂ] K) (u : Q) :
    (q.unitaryTransport U).embedding u = U (q.embedding u) := rfl

@[simp] theorem unitaryTransport_form (q : CoerciveForm Q H) (U : H ≃ₗᵢ[ℂ] K) :
    (q.unitaryTransport U).form = q.form := rfl

/-- The transported form domain is precisely the unitary image of the original domain. -/
theorem unitaryTransport_domain (q : CoerciveForm Q H) (U : H ≃ₗᵢ[ℂ] K) :
    (q.unitaryTransport U).domain = q.domain.map U.toLinearMap := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨q.embedding u, ⟨u, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨u, rfl⟩, rfl⟩
    exact ⟨u, rfl⟩

/-- The exact weak graph relation is preserved under unitary changes of coordinates. -/
theorem IsAssociatedWith.unitaryTransport {q : CoerciveForm Q H} {A : H →ₗ.[ℂ] H}
    (h : q.IsAssociatedWith A) (U : H ≃ₗᵢ[ℂ] K) :
    (q.unitaryTransport U).IsAssociatedWith (A.unitaryConj U) := by
  intro x y
  rw [LinearPMap.unitaryConj_graph_iff, h]
  constructor
  · rintro ⟨u, hu, hq⟩
    refine ⟨u, ?_, ?_⟩
    · change U (q.embedding u) = x
      rw [hu, U.apply_symm_apply]
    · intro v
      change q.form v u = ⟪U (q.embedding v), y⟫_ℂ
      rw [U.inner_map_eq_flip]
      exact hq v
  · rintro ⟨u, hu, hq⟩
    refine ⟨u, ?_, ?_⟩
    · change U (q.embedding u) = x at hu
      rw [← hu, U.symm_apply_apply]
    · intro v
      have hv := hq v
      change q.form v u = ⟪U (q.embedding v), y⟫_ℂ at hv
      exact hv.trans (U.inner_map_eq_flip _ _)

variable [CompleteSpace Q] [CompleteSpace H] [CompleteSpace K]

/-- Form transport agrees with unitary conjugation of the associated operator. -/
theorem associatedOperator_unitaryTransport (q : CoerciveForm Q H) (U : H ≃ₗᵢ[ℂ] K) :
    (q.unitaryTransport U).associatedOperator = q.associatedOperator.unitaryConj U :=
  associated_unique (q.unitaryTransport U).associatedOperator_isAssociatedWith
    (q.associatedOperator_isAssociatedWith.unitaryTransport U)

end MathPhys.CoerciveForm
