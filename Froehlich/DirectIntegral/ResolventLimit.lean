module

public import Froehlich.DirectIntegral.Cutoff
public import Froehlich.Fiber.CutoffConvergence
public import MathPhys.Analysis.Measure.OperatorFieldBounds

/-!
# Ultraviolet convergence of the direct-integral resolvents

Uniform fiber estimates give operator-norm convergence on the total-momentum
Hilbert space at the common negative spectral parameter.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology NNReal

namespace Froehlich.DirectIntegral

/-- The uniform fiber estimate passes to the full direct-integral resolvents. -/
theorem cutoffResolvent_sub_norm_le (α : ℝ≥0) (Λ : ℝ)
    (hΛ : Interaction.splitRadius α ≤ Λ) :
    ‖cutoffResolvent α Λ - resolvent α‖ ≤
      4 * Interaction.tailError α Λ :=
  (Fiber.cutoffResolventField α Λ).toL2_sub_norm_le (Fiber.resolventField α)
    (mul_nonneg (by norm_num) (Interaction.tailError_nonneg α Λ))
    (Eventually.of_forall (Fiber.cutoffResolvent_sub_norm_le α Λ hΛ))

/-- Norm-resolvent convergence in total momentum coordinates. -/
theorem cutoffResolvent_tendsto (α : ℝ≥0) :
    Tendsto (cutoffResolvent α) atTop (𝓝 (resolvent α)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hb : ∀ᶠ Λ : ℝ in atTop,
      ‖cutoffResolvent α Λ - resolvent α‖ ≤
        4 * Interaction.tailError α Λ := by
    filter_upwards [eventually_ge_atTop (Interaction.splitRadius α)] with Λ hΛ
    exact cutoffResolvent_sub_norm_le α Λ hΛ
  have he := (Interaction.tailError_tendsto α).const_mul 4
  simp only [mul_zero] at he
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hb he

end Froehlich.DirectIntegral
