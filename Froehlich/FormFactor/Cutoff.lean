module

public import Froehlich.FormFactor.Basic

/-!
# Ultraviolet cutoff

The cutoff form factor is the restriction of the pointwise Fröhlich
coefficient to the closed ball of radius `Λ`. Square integrability and
uniform interaction estimates are separate mathematical results.
-/

@[expose] public section

noncomputable section

open scoped NNReal

namespace Froehlich

/-- The pointwise form factor with a closed-ball ultraviolet cutoff. -/
def cutoffFormFactor (α : ℝ≥0) (Λ : ℝ) (k : Fock.Momentum) : ℝ :=
  if ‖k‖ ≤ Λ then formFactor α k else 0

@[simp] theorem cutoffFormFactor_zero (Λ : ℝ) (k : Fock.Momentum) :
    cutoffFormFactor 0 Λ k = 0 := by simp [cutoffFormFactor]

theorem cutoffFormFactor_measurable (α : ℝ≥0) (Λ : ℝ) : Measurable (cutoffFormFactor α Λ) :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const)
    (formFactor_measurable α) measurable_const

theorem cutoffFormFactor_even (α : ℝ≥0) (Λ : ℝ) (k : Fock.Momentum) :
    cutoffFormFactor α Λ (-k) = cutoffFormFactor α Λ k := by
  simp [cutoffFormFactor, formFactor_even]

end Froehlich
