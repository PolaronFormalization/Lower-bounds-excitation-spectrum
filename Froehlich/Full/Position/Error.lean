module

public import Froehlich.Interaction.TailBound

/-!
# Uniform errors for the physical cutoff family

Every cutoff interaction is bounded by the same constant in the free
energy norm. Below the fixed splitting radius, twice that bound controls
two cutoffs. Above the radius the ultraviolet tail estimate gives a
decaying Cauchy error. This error is used to construct the physical
singular interaction directly as a bounded-form limit.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology NNReal

namespace Froehlich.Full.Position

/-- A cutoff-independent bound in the normalized free energy norm. -/
def interactionBound (α : ℝ≥0) : ℝ := 1 / 2 + Interaction.remainder α

theorem interactionBound_nonneg (α : ℝ≥0) : 0 ≤ interactionBound α := by
  unfold interactionBound
  linarith [Interaction.remainder_nonneg α]

/-- The diagonal Cauchy error, defined at every real lower cutoff. -/
def cutoffError (α : ℝ≥0) (R : ℝ) : ℝ :=
  if R < Interaction.splitRadius α then 2 * interactionBound α
    else 2 * Interaction.tailError α R

theorem cutoffError_nonneg (α : ℝ≥0) (R : ℝ) : 0 ≤ cutoffError α R := by
  unfold cutoffError
  split
  · exact mul_nonneg (by norm_num) (interactionBound_nonneg α)
  · exact mul_nonneg (by norm_num) (Interaction.tailError_nonneg α R)

theorem cutoffError_tendsto (α : ℝ≥0) : Tendsto (cutoffError α) atTop (𝓝 0) := by
  have h : (fun R : ℝ => 2 * Interaction.tailError α R) =ᶠ[atTop] cutoffError α := by
    filter_upwards [eventually_ge_atTop (Interaction.splitRadius α)] with R hR
    simp only [cutoffError, not_lt.mpr hR, ↓reduceIte]
  have ht := (Interaction.tailError_tendsto α).const_mul 2
  simpa only [mul_zero] using ht.congr' h

end Froehlich.Full.Position
