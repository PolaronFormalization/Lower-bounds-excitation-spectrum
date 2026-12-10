module

public import MathPhys.Analysis.Forms.Representation

/-!
# Scalar shifts of closed forms and their operators

Adding a real scalar times the physical inner product changes neither the
form domain nor the energy norm. Adjusting the auxiliary coercive shift
keeps the same bounds. The associated operator is shifted by the same
scalar on exactly its original operator domain.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace MathPhys

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem Form.shift_diagonal (q : Form Q) (J : Q →L[ℂ] H) (c : ℝ) (u : Q) :
    (q.shift J c).diagonal u = q.diagonal u + c * ‖J u‖ ^ 2 := by
  have h : (⟪J u, J u⟫_ℂ).re = ‖J u‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  simp only [Form.diagonal, Form.shift_apply, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, h]

namespace CoerciveForm

/-- Add a scalar to a closed form while retaining its original energy coordinates. -/
def addScalar (q : CoerciveForm Q H) (c : ℝ) : CoerciveForm Q H where
  embedding := q.embedding
  embedding_injective := q.embedding_injective
  embedding_dense := q.embedding_dense
  form := q.form.shift q.embedding c
  hermitian := q.hermitian.shift q.embedding c
  continuous_form := q.continuous_form.add
    ((((q.embedding.continuous.comp continuous_fst).inner
      (q.embedding.continuous.comp continuous_snd))).const_mul (c : ℂ))
  shift := q.shift - c
  lower := q.lower
  upper := q.upper
  lower_pos := q.lower_pos
  lower_le_upper := q.lower_le_upper
  lower_bound u := by
    rw [Form.shift_diagonal]
    nlinarith [q.lower_bound u]
  upper_bound u := by
    rw [Form.shift_diagonal]
    nlinarith [q.upper_bound u]

@[simp] theorem addScalar_embedding (q : CoerciveForm Q H) (c : ℝ) :
    (q.addScalar c).embedding = q.embedding := rfl

@[simp] theorem addScalar_form (q : CoerciveForm Q H) (c : ℝ) (u v : Q) :
    (q.addScalar c).form u v = q.form u v + (c : ℂ) * ⟪q.embedding u, q.embedding v⟫_ℂ :=
  Form.shift_apply _ _ _ _ _

@[simp] theorem addScalar_domain (q : CoerciveForm Q H) (c : ℝ) :
    (q.addScalar c).domain = q.domain := rfl

variable [CompleteSpace Q] [CompleteSpace H]

/-- Addition of a scalar commutes with the associated-operator construction. -/
theorem associatedOperator_addScalar (q : CoerciveForm Q H) (c : ℝ) :
    (q.addScalar c).associatedOperator = q.associatedOperator.shift (-(c : ℂ)) := by
  apply LinearPMap.eq_of_eq_graph
  apply Submodule.ext
  rintro ⟨x, y⟩
  rw [(q.addScalar c).associatedOperator_isAssociatedWith,
    LinearPMap.shift_graph_iff, q.associatedOperator_isAssociatedWith]
  constructor
  · rintro ⟨u, hu, he⟩
    refine ⟨u, hu, ?_⟩
    intro v
    have hv := he v
    rw [addScalar_form, addScalar_embedding] at hv
    change q.embedding u = x at hu
    rw [inner_add_right, inner_smul_right, ← hu]
    linear_combination hv
  · rintro ⟨u, hu, he⟩
    refine ⟨u, hu, ?_⟩
    intro v
    rw [addScalar_form, addScalar_embedding, he, inner_add_right, inner_smul_right, ← hu]
    ring

end CoerciveForm
end MathPhys
