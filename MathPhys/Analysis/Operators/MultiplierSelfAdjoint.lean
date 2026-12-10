module

public import MathPhys.Analysis.Operators.MultiplierCutoff
public import MathPhys.Analysis.Operators.RangeCriterion

/-!
# Self-adjointness of real multiplication

A measurable real coefficient defines a self-adjoint operator on its
maximal L² product domain. Density follows from bounded coefficient cutoffs,
and surjectivity of the imaginary shifts follows from the explicit resolvent.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace MathPhys.L2

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {μ : Measure X}

/-- The measurable real multiplier is self-adjoint on its exact maximal domain. -/
theorem realMultiplier_isSelfAdjoint {m : X → ℝ} (hm : Measurable m) :
    IsSelfAdjoint (realMultiplier (H := H) m μ) := by
  apply LinearPMap.isSelfAdjoint_of_imaginary_ranges (realMultiplier (H := H) m μ)
    (realMultiplier_dense hm) (realMultiplier_symmetric m) (t := 1) (by norm_num)
  · exact realMultiplier_shift_surjective hm _ (by simp)
  · exact realMultiplier_shift_surjective hm _ (by simp)

end MathPhys.L2
