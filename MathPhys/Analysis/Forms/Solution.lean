module

public import MathPhys.Analysis.Forms.Coercive
public import MathPhys.Analysis.Forms.Riesz
public import MathPhys.Analysis.Forms.CoerciveInverse

/-!
# Solving the coercive form equation

For a complete energy space, the shifted form has a bounded positive Riesz
operator `A` with bounded inverse. The unique weak solution is `A⁻¹ J* f`.
Its image in the ambient space gives the bounded positive, injective
resolvent `R = J A⁻¹ J*` used to construct the associated operator.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Topology

namespace MathPhys.CoerciveForm

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace Q]

variable (q : CoerciveForm Q H)

theorem existsUnique_riesz : ∃! A : Q →L[ℂ] Q,
    (∀ u v, shifted q u v = ⟪u,A v⟫_ℂ) ∧ A.adjoint = A ∧ ‖A‖ ≤ q.upper :=
  Form.existsUnique_representation (shifted q) (shifted_hermitian q)
    (q.lower_pos.le.trans q.lower_le_upper) (shifted_diagonal_bound q)

/-- The bounded energy-space operator representing the shifted form. -/
def riesz : Q →L[ℂ] Q := Classical.choose (existsUnique_riesz q)

theorem riesz_spec : (∀ u v, shifted q u v = ⟪u,riesz q v⟫_ℂ) ∧
    (riesz q).adjoint = riesz q ∧ ‖riesz q‖ ≤ q.upper :=
  (Classical.choose_spec (existsUnique_riesz q)).1

theorem riesz_lower_bound (u : Q) : q.lower*‖u‖ ^ 2 ≤ (⟪u,riesz q u⟫_ℂ).re := by
  rw [← (riesz_spec q).1]
  exact shifted_lower q u

/-- The bounded inverse of the shifted form's energy-space operator. -/
def inverse : Q →L[ℂ] Q :=
  ContinuousLinearMap.coerciveInverse (riesz q) (riesz_spec q).2.1 q.lower_pos (riesz_lower_bound q)

theorem inverse_left (u : Q) : inverse q (riesz q u) = u :=
  ContinuousLinearMap.coerciveInverse_left _ _ _ _ u

theorem inverse_right (u : Q) : riesz q (inverse q u) = u :=
  ContinuousLinearMap.coerciveInverse_right _ _ _ _ u

theorem inverse_norm_le : ‖inverse q‖ ≤ q.lower⁻¹ := ContinuousLinearMap.coerciveInverse_norm_le _ _ _ _

theorem inverse_injective : Function.Injective (inverse q) := by
  intro u v h
  have he := congrArg (riesz q) h
  simpa only [inverse_right] using he

theorem inverse_adjoint : (inverse q).adjoint = inverse q := by
  have he : (inverse q).comp (riesz q) = ContinuousLinearMap.id ℂ Q := by
    apply ContinuousLinearMap.ext
    exact inverse_left q
  have hd := congrArg (fun B : Q →L[ℂ] Q => B.adjoint) he
  rw [ContinuousLinearMap.adjoint_comp,(riesz_spec q).2.1,ContinuousLinearMap.adjoint_id] at hd
  apply ContinuousLinearMap.ext
  intro u
  apply (ContinuousLinearMap.coercive_bijective (riesz q) (riesz_spec q).2.1
    q.lower_pos (riesz_lower_bound q)).1
  have hval := congrArg (fun B : Q →L[ℂ] Q => B u) hd
  exact hval.trans (inverse_right q u).symm

variable [CompleteSpace H]

/-- The unique solution operator of the shifted weak form equation. -/
def solution : H →L[ℂ] Q := (inverse q).comp q.embedding.adjoint

theorem solution_riesz (f : H) : riesz q (solution q f) = q.embedding.adjoint f :=
  inverse_right q _

/-- The solution operator satisfies the shifted weak equation for every test vector. -/
theorem solution_equation (f : H) (v : Q) :
    shifted q v (solution q f) = ⟪q.embedding v,f⟫_ℂ := by
  rw [(riesz_spec q).1,solution_riesz]
  exact q.embedding.adjoint_inner_right v f

/-- The shifted weak equation has exactly the solution given by `solution`. -/
theorem solution_unique (u : Q) (f : H) :
    (∀ v, shifted q v u = ⟪q.embedding v,f⟫_ℂ) ↔ u = solution q f := by
  constructor
  · intro he
    have ha : riesz q u = q.embedding.adjoint f := by
      apply ext_inner_left ℂ
      intro v
      rw [← (riesz_spec q).1,he,q.embedding.adjoint_inner_right]
    calc
      u = inverse q (riesz q u) := (inverse_left q u).symm
      _ = inverse q (q.embedding.adjoint f) := congrArg (inverse q) ha
      _ = solution q f := rfl
  · rintro rfl
    exact solution_equation q f

/-- The exact bounded positive operator R=J A⁻¹ J*. -/
def resolvent : H →L[ℂ] H := q.embedding.comp (solution q)

theorem resolvent_apply (f : H) : resolvent q f = q.embedding (solution q f) := rfl

theorem resolvent_adjoint : (resolvent q).adjoint = resolvent q := by
  simp only [resolvent,solution,ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint,inverse_adjoint,ContinuousLinearMap.comp_assoc]

theorem resolvent_pairing (f g : H) :
    ⟪f,resolvent q g⟫_ℂ = shifted q (solution q f) (solution q g) := by
  have hsym := (ContinuousLinearMap.eq_adjoint_iff (riesz q) (riesz q)).mp
    (riesz_spec q).2.1.symm
  calc
    _ = ⟪q.embedding.adjoint f,solution q g⟫_ℂ :=
      (q.embedding.adjoint_inner_left (solution q g) f).symm
    _ = ⟪riesz q (solution q f),solution q g⟫_ℂ := by rw [solution_riesz]
    _ = ⟪solution q f,riesz q (solution q g)⟫_ℂ := hsym _ _
    _ = _ := ((riesz_spec q).1 _ _).symm

theorem resolvent_nonneg (f : H) : 0 ≤ (⟪f,resolvent q f⟫_ℂ).re := by
  rw [resolvent_pairing]
  exact (mul_nonneg q.lower_pos.le (sq_nonneg _)).trans (shifted_lower q _)

private theorem dense_embedding_adjoint_injective (J : Q →L[ℂ] H) (hd : DenseRange J) :
    Function.Injective J.adjoint := by
  have hr : J.range.topologicalClosure = ⊤ :=
    Submodule.dense_iff_topologicalClosure_eq_top.mp hd
  have ho : J.rangeᗮ = ⊥ := J.range.topologicalClosure_eq_top_iff.mp hr
  rw [J.orthogonal_range] at ho
  exact LinearMap.ker_eq_bot.mp ho

theorem resolvent_injective : Function.Injective (resolvent q) := by
  intro f g h
  apply dense_embedding_adjoint_injective q.embedding q.embedding_dense
  apply inverse_injective q
  apply q.embedding_injective
  exact h

theorem resolvent_norm_le : ‖resolvent q‖ ≤ ‖q.embedding‖ ^ 2 / q.lower := by
  calc
    _ ≤ ‖q.embedding‖ * ‖solution q‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖q.embedding‖ * (‖inverse q‖ * ‖q.embedding.adjoint‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ ‖q.embedding‖ * (q.lower⁻¹ * ‖q.embedding‖) := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (inverse_norm_le q) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

end MathPhys.CoerciveForm
