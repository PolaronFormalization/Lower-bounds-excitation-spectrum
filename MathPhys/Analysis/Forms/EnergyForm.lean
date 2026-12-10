module

public import MathPhys.Analysis.Forms.Coercive
public import MathPhys.Analysis.Forms.Bounded

/-!
# Nonnegative forms with their energy norm

An energy form has a dense injective embedding `J : Q → H` and a
nonnegative Hermitian form `q` with `‖u‖² = q(u,u) + ‖J u‖²`.
This norm identity records the usual free energy norm explicitly.
It implies continuity of the form and that the embedding is a contraction.
Completeness of `Q`, when supplied, expresses closedness of the form.
-/

@[expose] public section

noncomputable section

namespace MathPhys

/-- A nonnegative form with its prescribed energy norm and physical embedding. -/
structure EnergyForm (Q H : Type*) [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  embedding : Q →L[ℂ] H
  embedding_injective : Function.Injective embedding
  embedding_dense : DenseRange embedding
  form : Form Q
  hermitian : form.IsHermitian
  nonnegative : ∀ u, 0 ≤ form.diagonal u
  norm_sq : ∀ u, ‖u‖ ^ 2 = form.diagonal u + ‖embedding u‖ ^ 2

namespace EnergyForm

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (q : EnergyForm Q H)

theorem diagonal_le (u : Q) : q.form.diagonal u ≤ ‖u‖ ^ 2 := by
  rw [q.norm_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem embedding_sq_le (u : Q) : ‖q.embedding u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  rw [q.norm_sq]
  exact le_add_of_nonneg_left (q.nonnegative u)

theorem diagonal_im (u : Q) : (q.form u u).im = 0 := by
  have h := congrArg Complex.im (q.hermitian u u)
  change (q.form u u).im = -(q.form u u).im at h
  linarith

theorem diagonal_bound (u : Q) : ‖q.form u u‖ ≤ ‖u‖ ^ 2 := by
  have h : q.form u u = (q.form.diagonal u : ℂ) := by
    apply Complex.ext
    · rfl
    · exact q.diagonal_im u
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (q.nonnegative u)]
  exact q.diagonal_le u

theorem continuous_form : Continuous (fun p : Q × Q => q.form p.1 p.2) :=
  q.form.continuous_of_diagonal_bound q.hermitian zero_le_one
    (fun u => by simpa only [one_mul] using q.diagonal_bound u)

/-- The original energy form has shift, lower and upper constants all equal to one. -/
def toCoerciveForm : CoerciveForm Q H where
  embedding := q.embedding
  embedding_injective := q.embedding_injective
  embedding_dense := q.embedding_dense
  form := q.form
  hermitian := q.hermitian
  continuous_form := q.continuous_form
  shift := 1
  lower := 1
  upper := 1
  lower_pos := zero_lt_one
  lower_le_upper := le_rfl
  lower_bound u := by simpa only [one_mul] using (q.norm_sq u).le
  upper_bound u := by simpa only [one_mul] using (q.norm_sq u).ge

end EnergyForm
end MathPhys
