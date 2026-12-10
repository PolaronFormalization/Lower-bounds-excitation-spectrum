module

public import MathPhys.QFT.ParticleField.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Tactic.FunProp

/-!
# Fröhlich form factor

The canonical form factor is `v_α(k) = √α / ‖k‖`, with `α ≥ 0`.
Division by zero in Lean is totalized, giving value zero at `k = 0`.
This file treats the pointwise coefficient; it is not assumed to be in L².
-/

@[expose] public section

noncomputable section

open scoped NNReal

namespace Froehlich

/-- The Fröhlich coefficient with nonnegative physical coupling. -/
def formFactor (α : ℝ≥0) (k : Fock.Momentum) : ℝ := Real.sqrt (α : ℝ) / ‖k‖

@[simp] theorem formFactor_at_origin (α : ℝ≥0) : formFactor α 0 = 0 := by
  simp [formFactor]

@[simp] theorem formFactor_zero (k : Fock.Momentum) : formFactor 0 k = 0 := by
  simp [formFactor]

theorem formFactor_measurable (α : ℝ≥0) : Measurable (formFactor α) := by
  unfold formFactor
  fun_prop

theorem formFactor_even (α : ℝ≥0) (k : Fock.Momentum) : formFactor α (-k) = formFactor α k := by
  simp [formFactor]

theorem formFactor_nonneg (α : ℝ≥0) (k : Fock.Momentum) : 0 ≤ formFactor α k :=
  div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

theorem formFactor_sq (α : ℝ≥0) (k : Fock.Momentum) :
    formFactor α k ^ 2 = (α : ℝ) / ‖k‖ ^ 2 := by
  exact (div_pow (Real.sqrt (α : ℝ)) ‖k‖ 2).trans
    (congrArg (fun x : ℝ => x / ‖k‖ ^ 2) (Real.sq_sqrt (show 0 ≤ (α : ℝ) from α.2)))

end Froehlich
