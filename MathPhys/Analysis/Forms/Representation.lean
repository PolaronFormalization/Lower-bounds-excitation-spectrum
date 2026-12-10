module

public import MathPhys.Analysis.Forms.AssociatedOperator
public import MathPhys.Analysis.Operators.SelfAdjoint
public import MathPhys.Analysis.Operators.Resolvent
public import Mathlib.Tactic.LinearCombination

/-!
# Representation theorem for coercive forms

The operator constructed from the shifted form has exactly the weak graph
specified by the form. This gives its precise domain, its action, a lower
bound, uniqueness, and a bounded resolvent at the negative shift.
Both the ambient Hilbert space and the energy space are complete.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace MathPhys.CoerciveForm

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace Q] [CompleteSpace H]

variable (q : CoerciveForm Q H)

/-- The associated operator represents the form on its exact operator domain. -/
theorem associatedOperator_form_identity (u : (associatedOperator q).domain) (v : Q) :
    q.form v (formCoordinate q u) = ⟪q.embedding v,associatedOperator q u⟫_ℂ := by
  have he := solution_equation q
    (ContinuousLinearMap.inverseOperator (resolvent q) (resolvent_injective q) u) v
  change shifted q v (formCoordinate q u) = _ at he
  rw [shifted_apply,formCoordinate_embedding] at he
  rw [associatedOperator_apply,inner_sub_right,inner_smul_right]
  linear_combination he

/-- Every solution of the weak equation belongs to the operator domain with that action. -/
theorem associatedOperator_domain_of_equation (u : Q) (f : H)
    (hq : ∀ v, q.form v u = ⟪q.embedding v,f⟫_ℂ) :
    ∃ hmem : q.embedding u ∈ (associatedOperator q).domain,
      associatedOperator q ⟨q.embedding u,hmem⟩ = f := by
  have he : u = solution q (f+(q.shift : ℂ) • q.embedding u) := by
    apply (solution_unique q u _).mp
    intro v
    rw [shifted_apply,hq v,inner_add_right,inner_smul_right]
  have hr : resolvent q (f+(q.shift : ℂ) • q.embedding u) = q.embedding u := by
    rw [resolvent_apply,← he]
  have hmem : q.embedding u ∈ (associatedOperator q).domain :=
    ⟨f+(q.shift : ℂ) • q.embedding u,hr⟩
  refine ⟨hmem,?_⟩
  change ContinuousLinearMap.inverseOperator (resolvent q) (resolvent_injective q)
    ⟨q.embedding u,⟨f+(q.shift : ℂ) • q.embedding u,hr⟩⟩ -
      (q.shift : ℂ) • q.embedding u = f
  rw [ContinuousLinearMap.inverseOperator_apply_eq _ _ _ _ hr,add_sub_cancel_right]

/-- Exact operator-domain membership in terms of a representing vector for the form. -/
theorem associatedOperator_domain_iff (x : H) : x ∈ (associatedOperator q).domain ↔
    ∃ u : Q, q.embedding u = x ∧ ∃ f : H, ∀ v, q.form v u = ⟪q.embedding v,f⟫_ℂ := by
  constructor
  · intro hx
    let u : (associatedOperator q).domain := ⟨x,hx⟩
    exact ⟨formCoordinate q u,formCoordinate_embedding q u,
      associatedOperator q u,associatedOperator_form_identity q u⟩
  · rintro ⟨u,hu,f,hf⟩
    obtain ⟨hmem,_⟩ := associatedOperator_domain_of_equation q u f hf
    exact hu ▸ hmem

/-- The lower bound inherited from the coercive shift. -/
theorem associatedOperator_lower_bound (u : (associatedOperator q).domain) :
    -q.shift * ‖(u : H)‖ ^ 2 ≤ (⟪(u : H),associatedOperator q u⟫_ℂ).re := by
  have he := associatedOperator_form_identity q u (formCoordinate q u)
  rw [formCoordinate_embedding] at he
  have hp := shifted_lower q (formCoordinate q u)
  rw [shifted_diagonal_re,formCoordinate_embedding] at hp
  rw [← he]
  nlinarith [mul_nonneg q.lower_pos.le (sq_nonneg ‖formCoordinate q u‖)]

/-- A self-adjoint operator satisfying the same weak equation is the associated operator. -/
theorem associatedOperator_eq_of_form_identity (L : H →ₗ.[ℂ] H) (hL : IsSelfAdjoint L)
    (hform : ∀ x : L.domain, ∃ u : Q, q.embedding u = (x : H) ∧
      ∀ v, q.form v u = ⟪q.embedding v,L x⟫_ℂ) : L = associatedOperator q := by
  apply LinearPMap.eq_of_le_of_isSelfAdjoint hL (associatedOperator_isSelfAdjoint q)
  apply LinearPMap.le_of_le_graph
  intro p hp
  obtain ⟨x,hx⟩ := L.mem_graph_iff'.mp hp
  obtain ⟨u,hu,hq⟩ := hform x
  obtain ⟨hmem,hvalue⟩ := associatedOperator_domain_of_equation q u (L x) hq
  rw [← hx]
  exact (associatedOperator q).mem_graph_iff.mpr ⟨⟨q.embedding u,hmem⟩,hu,hvalue⟩

/-- The constructed operator has the full weak graph of the form. -/
theorem associatedOperator_isAssociatedWith : q.IsAssociatedWith q.associatedOperator := by
  intro x y
  constructor
  · intro h
    obtain ⟨u, hu, hy⟩ := q.associatedOperator.mem_graph_iff.mp h
    refine ⟨q.formCoordinate u, (q.formCoordinate_embedding u).trans hu, ?_⟩
    intro v
    rw [q.associatedOperator_form_identity, hy]
  · rintro ⟨u, hu, hq⟩
    obtain ⟨hmem, hval⟩ := q.associatedOperator_domain_of_equation u y hq
    exact q.associatedOperator.mem_graph_iff.mpr ⟨⟨q.embedding u, hmem⟩, hu, hval⟩

/-- A coercive Hermitian form on a complete energy space has a unique associated
self-adjoint operator. -/
theorem existsUnique_associatedOperator :
    ∃! A : H →ₗ.[ℂ] H, IsSelfAdjoint A ∧ q.IsAssociatedWith A := by
  refine ⟨q.associatedOperator, ⟨q.associatedOperator_isSelfAdjoint,
    q.associatedOperator_isAssociatedWith⟩, ?_⟩
  intro A hA
  exact associated_unique hA.2 q.associatedOperator_isAssociatedWith

/-- The operator `J A⁻¹ J*` is the resolvent at the negative form shift. -/
theorem isResolvent :
    q.associatedOperator.IsResolvent (-(q.shift : ℂ)) q.resolvent where
  mem_domain f := LinearMap.mem_range_self _ f
  left_inv f := by
    change (ContinuousLinearMap.inverseOperator q.resolvent q.resolvent_injective
      ⟨q.resolvent f, _⟩ - (q.shift : ℂ) • q.resolvent f) -
      (-(q.shift : ℂ)) • q.resolvent f = f
    simp only [neg_smul, sub_neg_eq_add, sub_add_cancel]
    exact ContinuousLinearMap.inverseOperator_left _ _ f
  right_inv u := by
    change q.resolvent ((ContinuousLinearMap.inverseOperator q.resolvent q.resolvent_injective u -
      (q.shift : ℂ) • (u : H)) - (-(q.shift : ℂ)) • (u : H)) = (u : H)
    simp only [neg_smul, sub_neg_eq_add, sub_add_cancel]
    exact ContinuousLinearMap.inverseOperator_right _ _ u

end MathPhys.CoerciveForm
