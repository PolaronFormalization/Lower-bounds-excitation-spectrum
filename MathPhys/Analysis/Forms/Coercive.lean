module

public import MathPhys.Analysis.Forms.Shift
public import Mathlib.Tactic.Linarith

/-!
# Coercive form data

A Hermitian form on an energy space `Q` is equipped with a continuous,
injective and dense embedding into its ambient Hilbert space `H`. A real
shift makes its diagonal equivalent to the squared norm of `Q`.
This separates the energy norm from the ambient norm on the form domain.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace MathPhys

/-- Data for a shifted coercive form on a densely embedded energy space. -/
structure CoerciveForm (Q H : Type*) [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  embedding : Q →L[ℂ] H
  embedding_injective : Function.Injective embedding
  embedding_dense : DenseRange embedding
  form : Form Q
  hermitian : form.IsHermitian
  continuous_form : Continuous (fun p : Q × Q => form p.1 p.2)
  shift : ℝ
  lower : ℝ
  upper : ℝ
  lower_pos : 0 < lower
  lower_le_upper : lower ≤ upper
  lower_bound : ∀ u, lower * ‖u‖ ^ 2 ≤ form.diagonal u + shift * ‖embedding u‖ ^ 2
  upper_bound : ∀ u, form.diagonal u + shift * ‖embedding u‖ ^ 2 ≤ upper * ‖u‖ ^ 2

namespace CoerciveForm

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The physical form domain, as a submodule of the ambient space. -/
def domain (q : CoerciveForm Q H) : Submodule ℂ H := q.embedding.toLinearMap.range

/-- The form shifted by its prescribed real shift. -/
def shifted (q : CoerciveForm Q H) : Form Q := q.form.shift q.embedding q.shift

/-- The shifted form is Hermitian. -/
theorem shifted_hermitian (q : CoerciveForm Q H) : q.shifted.IsHermitian :=
  q.hermitian.shift q.embedding q.shift

variable (q : CoerciveForm Q H)

@[simp] theorem shifted_apply (u v : Q) :
    q.shifted u v = q.form u v + (q.shift : ℂ) * ⟪q.embedding u, q.embedding v⟫_ℂ :=
  Form.shift_apply _ _ _ _ _

theorem shifted_diagonal_re (u : Q) : (shifted q u u).re =
    (q.form u u).re+q.shift*‖q.embedding u‖ ^ 2 := by
  have hi : (⟪q.embedding u,q.embedding u⟫_ℂ).re = ‖q.embedding u‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) (q.embedding u)).symm
  simp only [shifted_apply,Complex.add_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,hi]

theorem shifted_lower (u : Q) : q.lower*‖u‖ ^ 2 ≤ (shifted q u u).re := by
  rw [shifted_diagonal_re]
  exact q.lower_bound u

theorem shifted_upper (u : Q) : (shifted q u u).re ≤ q.upper*‖u‖ ^ 2 := by
  rw [shifted_diagonal_re]
  exact q.upper_bound u

theorem shifted_diagonal_im (u : Q) : (shifted q u u).im = 0 := by
  have he := congrArg Complex.im (shifted_hermitian q u u)
  change (shifted q u u).im = -(shifted q u u).im at he
  linarith

theorem shifted_diagonal_bound (u : Q) : ‖shifted q u u‖ ≤ q.upper*‖u‖ ^ 2 := by
  have he : shifted q u u = ((shifted q u u).re : ℂ) := by
    apply Complex.ext
    · rfl
    · exact shifted_diagonal_im q u
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    ((mul_nonneg q.lower_pos.le (sq_nonneg _)).trans (shifted_lower q u))]
  exact shifted_upper q u

end CoerciveForm
end MathPhys
