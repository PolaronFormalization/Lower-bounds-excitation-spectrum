module

public import MathPhys.Analysis.Forms.Cross
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Bounded operators representing cross forms

For bounded maps `A,B : Q → H`, the Hermitian cross form is represented
by `A*B + B*A` on `Q`. The representative varies continuously in operator
norm when both maps do. This gives a direct way to check continuity of
form families assembled from graph-norm actions.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace MathPhys.Form

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The bounded representative `A*B + B*A` of a Hermitian cross form. -/
def crossOperator (A B : Q →L[ℂ] H) : Q →L[ℂ] Q :=
  A.adjoint.comp B + B.adjoint.comp A

theorem crossOperator_pairing (A B : Q →L[ℂ] H) (u v : Q) :
    ⟪u, crossOperator A B v⟫_ℂ = cross A.toLinearMap B.toLinearMap u v := by
  simp only [crossOperator, add_apply, ContinuousLinearMap.comp_apply,
    inner_add_right, ContinuousLinearMap.adjoint_inner_right, cross_apply]
  rfl

theorem continuous_crossOperator {X : Type*} [TopologicalSpace X]
    {A B : X → Q →L[ℂ] H} (hA : Continuous A) (hB : Continuous B) :
    Continuous (fun x => crossOperator (A x) (B x)) :=
  ((ContinuousLinearMap.adjoint.continuous.comp hA).clm_comp hB).add
    ((ContinuousLinearMap.adjoint.continuous.comp hB).clm_comp hA)

end MathPhys.Form
