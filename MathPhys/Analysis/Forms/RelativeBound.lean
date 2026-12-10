module

public import MathPhys.Analysis.Forms.EnergyForm

/-!
# Relatively bounded form perturbations

Let `q₀` be a nonnegative form with its energy norm. A Hermitian perturbation
`b` satisfying `|b(u,u)| ≤ a q₀(u,u) + c ‖J u‖²`, with `0 ≤ a < 1` and
`c ≥ 0`, gives a coercive form `q₀ + b` on the same energy space.
The shift `c + 1` has lower norm constant `1 - a`. Thus completeness and
the physical form domain are preserved, and the representation theorem
constructs the perturbed self-adjoint operator without assuming it exists.
-/

@[expose] public section

noncomputable section

namespace MathPhys.EnergyForm

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (q : EnergyForm Q H) (b : Form Q) {a c : ℝ}

/-- A relative bound gives a bound in the fixed energy norm. -/
theorem diagonal_bound_of_relative_bound (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : ∀ u, ‖b u u‖ ≤ a * q.form.diagonal u + c * ‖q.embedding u‖ ^ 2)
    (u : Q) : ‖b u u‖ ≤ (a + c) * ‖u‖ ^ 2 := by
  calc
    _ ≤ a * q.form.diagonal u + c * ‖q.embedding u‖ ^ 2 := h u
    _ ≤ a * ‖u‖ ^ 2 + c * ‖u‖ ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left (q.diagonal_le u) ha)
        (mul_le_mul_of_nonneg_left (q.embedding_sq_le u) hc)
    _ = _ := by ring

/-- Relative boundedness gives joint continuity on the energy space. -/
theorem continuous_of_relative_bound (hb : b.IsHermitian) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : ∀ u, ‖b u u‖ ≤ a * q.form.diagonal u + c * ‖q.embedding u‖ ^ 2) :
    Continuous (fun p : Q × Q => b p.1 p.2) :=
  b.continuous_of_diagonal_bound hb (add_nonneg ha hc)
    (q.diagonal_bound_of_relative_bound b ha hc h)

theorem perturb_shift_bounds (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : ∀ u, ‖b u u‖ ≤ a * q.form.diagonal u + c * ‖q.embedding u‖ ^ 2)
    (u : Q) :
    (1 - a) * ‖u‖ ^ 2 ≤ (q.form + b).diagonal u + (c + 1) * ‖q.embedding u‖ ^ 2 ∧
    (q.form + b).diagonal u + (c + 1) * ‖q.embedding u‖ ^ 2 ≤
      (2 + a + 2 * c) * ‖u‖ ^ 2 := by
  have hw := (Complex.abs_re_le_norm (b u u)).trans (h u)
  have hlo := neg_le_of_abs_le hw
  have hup := le_of_abs_le hw
  change (1 - a) * ‖u‖ ^ 2 ≤ q.form.diagonal u + (b u u).re +
      (c + 1) * ‖q.embedding u‖ ^ 2 ∧
    q.form.diagonal u + (b u u).re + (c + 1) * ‖q.embedding u‖ ^ 2 ≤
      (2 + a + 2 * c) * ‖u‖ ^ 2
  constructor
  · have he := congrArg (fun t : ℝ => (1 - a) * t) (q.norm_sq u)
    have hp := mul_nonneg ha (sq_nonneg ‖q.embedding u‖)
    nlinarith
  · have he := congrArg (fun t : ℝ => (2 + a + 2 * c) * t) (q.norm_sq u)
    have hp := mul_nonneg (show 0 ≤ 1 + 2 * c by linarith) (q.nonnegative u)
    have hq := mul_nonneg (show 0 ≤ 1 + a by linarith) (sq_nonneg ‖q.embedding u‖)
    nlinarith

/-- A Hermitian perturbation of relative bound strictly below one, as a coercive form. -/
def perturb (hb : b.IsHermitian) (ha : 0 ≤ a) (ha' : a < 1) (hc : 0 ≤ c)
    (h : ∀ u, ‖b u u‖ ≤ a * q.form.diagonal u + c * ‖q.embedding u‖ ^ 2) :
    CoerciveForm Q H where
  embedding := q.embedding
  embedding_injective := q.embedding_injective
  embedding_dense := q.embedding_dense
  form := q.form + b
  hermitian := q.hermitian.add hb
  continuous_form := q.continuous_form.add (q.continuous_of_relative_bound b hb ha hc h)
  shift := c + 1
  lower := 1 - a
  upper := 2 + a + 2 * c
  lower_pos := sub_pos.mpr ha'
  lower_le_upper := by linarith
  lower_bound u := (q.perturb_shift_bounds b ha hc h u).1
  upper_bound u := (q.perturb_shift_bounds b ha hc h u).2

variable (hb : b.IsHermitian) (ha : 0 ≤ a) (ha' : a < 1) (hc : 0 ≤ c)
  (h : ∀ u, ‖b u u‖ ≤ a * q.form.diagonal u + c * ‖q.embedding u‖ ^ 2)

@[simp] theorem perturb_form : (q.perturb b hb ha ha' hc h).form = q.form + b := rfl

@[simp] theorem perturb_embedding : (q.perturb b hb ha ha' hc h).embedding = q.embedding := rfl

/-- The form domain as a submodule of the physical Hilbert space is unchanged. -/
@[simp] theorem perturb_domain :
    (q.perturb b hb ha ha' hc h).domain = q.toCoerciveForm.domain := rfl

include ha' h in
/-- The total form is bounded below by the remainder in the relative bound. -/
theorem perturb_diagonal_lower (u : Q) :
    -c * ‖q.embedding u‖ ^ 2 ≤ (q.form + b).diagonal u := by
  have hlo := neg_le_of_abs_le ((Complex.abs_re_le_norm (b u u)).trans (h u))
  have hp := mul_nonneg (sub_pos.mpr ha').le (q.nonnegative u)
  change -c * ‖q.embedding u‖ ^ 2 ≤ q.form.diagonal u + (b u u).re
  nlinarith

end MathPhys.EnergyForm
