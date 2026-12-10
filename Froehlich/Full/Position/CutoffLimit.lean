module

public import Froehlich.DirectIntegral.ResolventLimit

public import Froehlich.Full.Position.Cutoff
public import Froehlich.Fiber.CutoffConvergence
public import MathPhys.Analysis.Measure.OperatorFieldBounds
public import MathPhys.Analysis.Operators.UnitaryBounds

/-!
# Full norm-resolvent convergence of the ultraviolet cutoffs

The uniform fiber estimate passes to multiplication operators on the
total momentum L² space and then, unchanged, through the LLP unitary.
Thus the full cutoff Hamiltonians converge in norm resolvent to the
singular Hamiltonian at the common spectral parameter
`-(Interaction.remainder α + 1)`. The explicit error is
`4 * Interaction.tailError α Λ` for sufficiently large cutoffs.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology NNReal

namespace Froehlich.Full.Position

/-- The same quantitative estimate holds in the particle-position representation. -/
theorem cutoffResolvent_sub_norm_le (α : ℝ≥0) (Λ : ℝ)
    (hΛ : Interaction.splitRadius α ≤ Λ) :
    ‖cutoffResolvent α Λ - resolvent α‖ ≤ 4 * Interaction.tailError α Λ := by
  rw [cutoffResolvent_eq_llp, resolvent_eq_llp,
    ContinuousLinearMap.unitaryConj_sub_norm]
  exact DirectIntegral.cutoffResolvent_sub_norm_le α Λ hΛ

/-- The full position-space cutoff Hamiltonians converge in norm resolvent. -/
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

end Froehlich.Full.Position
