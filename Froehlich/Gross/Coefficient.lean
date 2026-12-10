module

public import Froehlich.FormFactor.Cutoff
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs

/-!
# Gross dressing coefficient

The dressing coefficient is the negative high-momentum part of the Fröhlich
form factor divided by `1 + ‖k‖²`. The basic cancellation identity combines
this coefficient with the original interaction to leave the low-momentum
cutoff coefficient. This file does not yet construct the Gross unitary.
-/

@[expose] public section

noncomputable section

open scoped NNReal

namespace Froehlich.Gross

/-- The real coefficient defining the infinite-cutoff Gross dressing. -/
def coefficient (α : ℝ≥0) (K : ℝ) (k : Fock.Momentum) : ℝ :=
  if K < ‖k‖ then -(Froehlich.formFactor α k) / (1 + ‖k‖ ^ 2) else 0

@[simp] theorem coefficient_zero (K : ℝ) (k : Fock.Momentum) : coefficient 0 K k = 0 := by
  simp [coefficient]

theorem coefficient_measurable (α : ℝ≥0) (K : ℝ) : Measurable (coefficient α K) := by
  unfold coefficient
  exact Measurable.ite (measurableSet_lt measurable_const measurable_norm)
    ((Froehlich.formFactor_measurable α).neg.div (measurable_const.add (measurable_norm.pow_const 2)))
    measurable_const

theorem coefficient_even (α : ℝ≥0) (K : ℝ) (k : Fock.Momentum) : coefficient α K (-k) = coefficient α K k := by
  simp [coefficient, Froehlich.formFactor_even]

theorem coefficient_nonpos (α : ℝ≥0) (K : ℝ) (k : Fock.Momentum) : coefficient α K k ≤ 0 := by
  unfold coefficient
  split_ifs
  · exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Froehlich.formFactor_nonneg α k))
      (by positivity)
  · exact le_rfl

/-- Cancellation of the high-momentum interaction by the Gross coefficient. -/
theorem coefficient_cancel (α : ℝ≥0) (K : ℝ) (k : Fock.Momentum) :
    Froehlich.formFactor α k + coefficient α K k + ‖k‖ ^ 2 * coefficient α K k =
      cutoffFormFactor α K k := by
  have hd : 1 + ‖k‖ ^ 2 ≠ 0 := by positivity
  unfold coefficient cutoffFormFactor
  by_cases hk : K < ‖k‖
  · simp only [hk, ite_true, not_le.mpr hk, ite_false]
    field_simp [hd]
    ; ring
  · simp only [hk, ite_false, le_of_not_gt hk, ite_true, add_zero, mul_zero]

end Froehlich.Gross
