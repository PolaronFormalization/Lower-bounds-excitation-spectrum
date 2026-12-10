module

public import MathPhys.Analysis.Forms.Solution
public import MathPhys.Analysis.Operators.Inverse
public import MathPhys.Analysis.Operators.Shift

/-!
# The operator associated with a coercive form

For a densely embedded form space with embedding `J`, the associated operator
is characterized by the graph relation `x = J u` and
`q(v,u) = ⟪J v, y⟫` for all `v` in the form space. We express both directions
of the relation, so an arbitrary restriction of an operator cannot count as
an associated operator. For a complete energy space, the shifted resolvent
determines an actual self-adjoint operator on its range. The representation theorem identifying
this construction with the weak graph is established in the next module.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace MathPhys.CoerciveForm

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The exact weak graph characterization of the operator associated with `q`. -/
def IsAssociatedWith (q : CoerciveForm Q H) (A : H →ₗ.[ℂ] H) : Prop :=
  ∀ x y : H, (x, y) ∈ A.graph ↔
    ∃ u : Q, q.embedding u = x ∧ ∀ v : Q, q.form v u = ⟪q.embedding v, y⟫_ℂ

/-- The graph characterization determines at most one partially defined operator. -/
theorem associated_unique {q : CoerciveForm Q H} {A B : H →ₗ.[ℂ] H}
    (hA : q.IsAssociatedWith A) (hB : q.IsAssociatedWith B) : A = B := by
  apply LinearPMap.eq_of_eq_graph
  apply Submodule.ext
  rintro ⟨x, y⟩
  exact (hA x y).trans (hB x y).symm

variable [CompleteSpace Q] [CompleteSpace H]

variable (q : CoerciveForm Q H)

/-- The inverse of the shifted resolvent, shifted back to the original form. -/
def associatedOperator : H →ₗ.[ℂ] H :=
  (ContinuousLinearMap.inverseOperator (resolvent q) (resolvent_injective q)).shift (q.shift : ℂ)

theorem associatedOperator_domain : (associatedOperator q).domain = (resolvent q).range := rfl

/-- The operator constructed from a coercive form is self-adjoint. -/
theorem associatedOperator_isSelfAdjoint : IsSelfAdjoint q.associatedOperator :=
  LinearPMap.shift_isSelfAdjoint _
    (ContinuousLinearMap.inverseOperator_isSelfAdjoint _ q.resolvent_injective q.resolvent_adjoint) _

theorem associatedOperator_isClosed : (associatedOperator q).IsClosed :=
  (associatedOperator_isSelfAdjoint q).isClosed

theorem associatedOperator_apply (u : (associatedOperator q).domain) : associatedOperator q u =
    ContinuousLinearMap.inverseOperator (resolvent q) (resolvent_injective q) u -
      (q.shift : ℂ) • (u : H) := rfl

/-- The energy-space representative of a vector in the associated operator domain. -/
def formCoordinate : (associatedOperator q).domain →ₗ[ℂ] Q :=
  (solution q).toLinearMap.comp
    (ContinuousLinearMap.inverseOperator (resolvent q) (resolvent_injective q)).toFun

theorem formCoordinate_embedding (u : (associatedOperator q).domain) :
    q.embedding (formCoordinate q u) = (u : H) :=
  ContinuousLinearMap.inverseOperator_right _ _ u

theorem formCoordinate_injective : Function.Injective (formCoordinate q) := by
  intro u v he
  apply Subtype.ext
  simpa only [formCoordinate_embedding] using congrArg q.embedding he

end MathPhys.CoerciveForm
