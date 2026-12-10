module

public import MathPhys.Analysis.Forms.Canonical
public import MathPhys.Analysis.Forms.ScalarShift

/-!
# Closed form of a semibounded self-adjoint operator

A lower bound shifts the operator to a nonnegative one. Complete its
operator domain in the shifted energy norm, construct the canonical
nonnegative form, and restore the scalar shift. The resulting closed
semibounded form has exactly the original associated operator.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace MathPhys

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A self-adjoint operator together with a real lower bound. -/
structure SemiboundedOperator (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] where
  operator : H →ₗ.[ℂ] H
  isSelfAdjoint : IsSelfAdjoint operator
  lower : ℝ
  lower_bound : ∀ u : operator.domain, lower * ‖(u : H)‖ ^ 2 ≤
    (⟪(u : H), operator u⟫_ℂ).re

namespace SemiboundedOperator

variable (d : SemiboundedOperator H)

/-- Subtracting the supplied lower bound gives a nonnegative operator. -/
def nonnegative : NonnegativeOperator H where
  operator := d.operator.shift (d.lower : ℂ)
  isSelfAdjoint := d.operator.shift_isSelfAdjoint d.isSelfAdjoint d.lower
  nonnegative u := by
    have h : (⟪(u : H), (u : H)⟫_ℂ).re = ‖(u : H)‖ ^ 2 :=
      (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    change 0 ≤ (⟪(u : H), d.operator u - (d.lower : ℂ) • (u : H)⟫_ℂ).re
    rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      h]
    exact sub_nonneg.mpr (d.lower_bound u)

/-- The complete energy space of the shifted operator. -/
abbrev EnergySpace := NonnegativeOperator.EnergySpace d.nonnegative

/-- The closed semibounded form, with the original scalar energy restored. -/
def form : CoerciveForm (EnergySpace d) H :=
  d.nonnegative.energyForm.toCoerciveForm.addScalar d.lower

/-- Representation of the completed form recovers the full original operator. -/
theorem associatedOperator_eq : (form d).associatedOperator = d.operator := by
  rw [form, CoerciveForm.associatedOperator_addScalar,
    NonnegativeOperator.associatedOperator_eq]
  exact d.operator.shift_neg (d.lower : ℂ)

/-- Every semibounded self-adjoint operator is represented by a closed form. -/
theorem exists_form : ∃ q : CoerciveForm (EnergySpace d) H,
    q.associatedOperator = d.operator := ⟨form d, associatedOperator_eq d⟩

end SemiboundedOperator
end MathPhys
