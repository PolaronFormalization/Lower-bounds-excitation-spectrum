module

public import MathPhys.Analysis.Forms.EnergyForm
public import MathPhys.Analysis.Forms.Representation

/-!
# The resolvent of a normalized energy form

For a complete normalized energy space with physical embedding `J`, the
shifted form is its own Hilbert inner product. The weak solution is `J*`
and the resolvent at `-1` is exactly `J J*`. Its inverse coordinates are
the actual shifted operator action, on the complete operator domain.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace MathPhys.EnergyForm

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (q : EnergyForm Q H)

theorem shifted_eq_inner : q.toCoerciveForm.shifted = innerₛₗ ℂ := by
  apply Form.eq_of_diagonal _ _ q.toCoerciveForm.shifted_hermitian
    (fun u v => by
      change ⟪u, v⟫_ℂ = star ⟪v, u⟫_ℂ
      simp only [Complex.star_def, inner_conj_symm])
  intro u
  change (q.toCoerciveForm.shifted u u).re = (⟪u, u⟫_ℂ).re
  rw [CoerciveForm.shifted_diagonal_re]
  change q.form.diagonal u + 1 * ‖q.embedding u‖ ^ 2 = (⟪u, u⟫_ℂ).re
  rw [one_mul, ← q.norm_sq, norm_sq_eq_re_inner (𝕜 := ℂ)]
  rfl

theorem form_apply (u v : Q) :
    q.form u v = ⟪u, v⟫_ℂ - ⟪q.embedding u, q.embedding v⟫_ℂ := by
  have h := congrArg (fun b : Form Q => b u v) q.shifted_eq_inner
  simp only [CoerciveForm.shifted_apply] at h
  change q.form u v + (1 : ℂ) * ⟪q.embedding u, q.embedding v⟫_ℂ = ⟪u, v⟫_ℂ at h
  rw [one_mul] at h
  exact eq_sub_iff_add_eq.mpr h

variable [CompleteSpace Q] [CompleteSpace H]

theorem solution_eq_adjoint : q.toCoerciveForm.solution = q.embedding.adjoint := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  have h := q.toCoerciveForm.solution_equation u v
  rw [q.shifted_eq_inner] at h
  exact h.trans (q.embedding.adjoint_inner_right v u).symm

theorem resolvent_eq : q.toCoerciveForm.resolvent = q.embedding.comp q.embedding.adjoint := by
  change q.embedding.comp q.toCoerciveForm.solution = _
  rw [q.solution_eq_adjoint]

theorem isResolvent : q.toCoerciveForm.associatedOperator.IsResolvent (-1)
    (q.embedding.comp q.embedding.adjoint) := by
  have h := q.toCoerciveForm.isResolvent
  rw [q.resolvent_eq] at h
  exact h

/-- Coordinates in the complete normalized graph carrier. -/
def graphCoordinates : q.toCoerciveForm.associatedOperator.domain →ₗ[ℂ] H :=
  q.toCoerciveForm.associatedOperator.toFun + q.toCoerciveForm.associatedOperator.domain.subtype

@[simp] theorem graphCoordinates_apply (u : q.toCoerciveForm.associatedOperator.domain) :
    q.graphCoordinates u = q.toCoerciveForm.associatedOperator u + (u : H) := rfl

theorem graphCoordinates_embedding (u : q.toCoerciveForm.associatedOperator.domain) :
    q.embedding (q.embedding.adjoint (q.graphCoordinates u)) = (u : H) := by
  simpa only [LinearPMap.shift_apply, neg_one_smul, sub_neg_eq_add, ContinuousLinearMap.comp_apply,
    graphCoordinates_apply]
    using q.isResolvent.right_inv u

end MathPhys.EnergyForm
