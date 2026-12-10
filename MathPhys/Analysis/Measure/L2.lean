module

public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Bochner L² spaces

The Hilbert space of square-integrable functions is Mathlib's `Lp` at
exponent two. Its elements are almost-everywhere equivalence classes;
pointwise formulas for operators on this space must respect that quotient.
-/

@[expose] public section

namespace MathPhys

/-- Square-integrable functions with values in `E`, modulo almost-everywhere equality. -/
abbrev L2 (X E : Type*) [MeasurableSpace X] [NormedAddCommGroup E]
    (μ : MeasureTheory.Measure X) := MeasureTheory.Lp E 2 μ

open MeasureTheory

variable {X H 𝕜 : Type*} [MeasurableSpace X] {μ : Measure X}
  [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

include 𝕜

/-- The squared L² norm is the integral of the pointwise squared Hilbert norm. -/
theorem L2.norm_sq (u : L2 X H μ) : ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  calc
    ‖u‖ ^ 2 = RCLike.re (inner 𝕜 u u) := norm_sq_eq_re_inner u
    _ = ∫ x, RCLike.re (inner 𝕜 (u x) (u x)) ∂μ := by
      rw [MeasureTheory.L2.inner_def]
      exact (integral_re (MeasureTheory.L2.integrable_inner (𝕜 := 𝕜) u u)).symm
    _ = ∫ x, ‖u x‖ ^ 2 ∂μ := by simp_rw [← norm_sq_eq_re_inner]

end MathPhys
