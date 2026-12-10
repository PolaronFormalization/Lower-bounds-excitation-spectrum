module

public import Froehlich.Full.Fourier
public import Froehlich.Full.Position.CutoffLimit

/-!
# Norm-resolvent convergence in electron momentum

At the common negative coercive shift the ordinary cutoff resolvents
converge in operator norm to the singular full resolvent. Fourier unitarity
preserves the quantitative ultraviolet error and the entire operator domain.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology NNReal

namespace Froehlich.Full

/-- The uniform ultraviolet error in the canonical full representation. -/
theorem cutoffResolvent_sub_norm_le (α : ℝ≥0) (Λ : ℝ)
    (hΛ : Interaction.splitRadius α ≤ Λ) :
    ‖cutoffResolvent α Λ - resolvent α‖ ≤ 4 * Interaction.tailError α Λ := by
  rw [cutoffResolvent_eq_fourier, resolvent_eq_fourier,
    ContinuousLinearMap.unitaryConj_sub_norm]
  exact Position.cutoffResolvent_sub_norm_le α Λ hΛ

/-- The canonical full cutoff Hamiltonians converge in norm resolvent. -/
theorem cutoffResolvent_tendsto (α : ℝ≥0) :
    Tendsto (cutoffResolvent α) atTop (𝓝 (resolvent α)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hb : ∀ᶠ Λ : ℝ in atTop,
      ‖cutoffResolvent α Λ - resolvent α‖ ≤ 4 * Interaction.tailError α Λ := by
    filter_upwards [eventually_ge_atTop (Interaction.splitRadius α)] with Λ hΛ
    exact cutoffResolvent_sub_norm_le α Λ hΛ
  have he := (Interaction.tailError_tendsto α).const_mul 4
  simp only [mul_zero] at he
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hb he

end Froehlich.Full
