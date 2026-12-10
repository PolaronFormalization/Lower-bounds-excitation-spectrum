module

public import MathPhys.Analysis.Forms.Riesz
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Operator.Completeness

/-!
# Bounded sesquilinear forms

Bounded forms carry the operator norm of a continuous sesquilinear map.
For a Hermitian form the diagonal bound controls this norm with exactly the
same constant. Forgetting continuity preserves both arguments and values.
The space of bounded forms is complete even when the underlying normed
space is not complete.
-/

@[expose] public section

noncomputable section

namespace MathPhys

/-- Continuous sesquilinear forms, conjugate-linear in the first argument. -/
abbrev BoundedForm (Q : Type*) [NormedAddCommGroup Q] [NormedSpace ℂ Q] :=
  Q →L⋆[ℂ] Q →L[ℂ] ℂ

namespace BoundedForm

variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]

/-- Forget continuity without changing the form. -/
def toForm (b : BoundedForm Q) : Form Q where
  toFun u := (b u).toLinearMap
  map_add' u v := by
    ext w
    exact congrArg (fun L : Q →L[ℂ] ℂ => L w) (b.map_add u v)
  map_smul' c u := by
    ext v
    exact congrArg (fun L : Q →L[ℂ] ℂ => L v) (b.map_smulₛₗ c u)

@[simp] theorem toForm_apply (b : BoundedForm Q) (u v : Q) :
    b.toForm u v = b u v := rfl

@[simp] theorem toForm_sub (b c : BoundedForm Q) :
    (b - c).toForm = b.toForm - c.toForm := rfl

theorem continuous (b : BoundedForm Q) : Continuous (fun p : Q × Q => b p.1 p.2) :=
  ((ContinuousLinearMap.continuous b).comp continuous_fst).clm_apply continuous_snd

theorem continuous_apply (u v : Q) : Continuous (fun b : BoundedForm Q => b u v) :=
  ((ContinuousLinearMap.apply ℂ ℂ v).continuous).comp
    (ContinuousLinearMap.apply' (Q →L[ℂ] ℂ) (starRingEnd ℂ) u).continuous

/-- The diagonal bound of a Hermitian form is also a bound for its norm. -/
theorem norm_le_of_diagonal_bound (b : BoundedForm Q) (hb : b.toForm.IsHermitian)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ u, ‖b u u‖ ≤ C * ‖u‖ ^ 2) : ‖b‖ ≤ C :=
  b.opNorm_le_bound₂ hC (Form.norm_le_of_diagonal_bound b.toForm hb hC h)

end BoundedForm

namespace Form

variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]

@[simp] theorem toBounded_toForm (b : Form Q) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u v, ‖b u v‖ ≤ C * ‖u‖ * ‖v‖) :
    BoundedForm.toForm (b.toBounded hC hb) = b := rfl

/-- A Hermitian diagonal bound gives joint continuity of the algebraic form. -/
theorem continuous_of_diagonal_bound (b : Form Q) (hb : b.IsHermitian)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ u, ‖b u u‖ ≤ C * ‖u‖ ^ 2) :
    Continuous (fun p : Q × Q => b p.1 p.2) :=
  BoundedForm.continuous (b.toBounded hC (norm_le_of_diagonal_bound b hb hC h))

end Form
end MathPhys
