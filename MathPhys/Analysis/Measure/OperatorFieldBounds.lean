module

public import MathPhys.Analysis.Measure.OperatorField

/-!
# Uniform comparison of operator fields

An almost-everywhere uniform bound on the difference of two bounded
operator fields gives the same bound on their multiplication operators
on Bochner L². This is the norm estimate used to pass from uniform fiber
resolvent convergence to norm-resolvent convergence of a direct integral.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace MathPhys.OperatorField

variable {X E F : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Uniform almost-everywhere comparison lifts to the L² operator norm. -/
theorem toL2_sub_norm_le (M N : OperatorField μ E F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂μ, ‖M x - N x‖ ≤ C) : ‖M.toL2 - N.toL2‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro u
  change ‖M.toL2 u - N.toL2 u‖ ≤ C * ‖u‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (M.toL2 u) (N.toL2 u), M.toL2_apply u,
    N.toL2_apply u, h] with x hs hM hN hx
  rw [hs, Pi.sub_apply, hM, hN]
  exact (M x - N x).le_of_opNorm_le hx (u x)

end MathPhys.OperatorField
