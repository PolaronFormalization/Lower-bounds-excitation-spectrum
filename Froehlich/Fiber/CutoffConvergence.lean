module

public import Froehlich.Fiber.CutoffHamiltonian
public import Froehlich.Fiber.CutoffLimit
public import MathPhys.Analysis.Forms.Comparison

/-!
# Norm-resolvent convergence of the cutoff fibers

The cutoff and singular Hamiltonians are compared at the common spectral
parameter `-(remainder α + 1)`. Their energy embeddings are contractions
and their shifted forms have the same lower constant `1/2`. The form
tail bound therefore gives the explicit resolvent estimate
`‖RΛ - R‖ ≤ 4 tailError α Λ`, uniformly in total momentum.

In particular, the singular Hamiltonian is the operator-norm resolvent
limit of the actual ultraviolet cutoff Hamiltonians.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology NNReal

namespace Froehlich.Fiber

/-- Uniform-in-momentum norm-resolvent error for the actual cutoff Hamiltonians. -/
theorem cutoffResolvent_sub_norm_le (α : ℝ≥0) (Λ : ℝ)
    (hΛ : Interaction.splitRadius α ≤ Λ) (P : Fock.Momentum) :
    ‖cutoffResolvent α Λ P - resolvent α P‖ ≤ 4 * Interaction.tailError α Λ := by
  have hf (u v : EnergySpace P) :
      ‖(cutoffForm α Λ P).form u v - (form α P).form u v‖ ≤
        Interaction.tailError α Λ * ‖u‖ * ‖v‖ := by
    rw [cutoffForm_apply, form_apply, add_sub_add_left_eq_sub, norm_sub_rev]
    exact interaction_sub_cutoff_bound α Λ hΛ P u v
  have h := (cutoffForm α Λ P).resolvent_sub_norm_le (form α P) rfl rfl
    (Interaction.tailError_nonneg α Λ) hf
  change ‖cutoffResolvent α Λ P - resolvent α P‖ ≤
    ‖energyEmbedding P‖ ^ 2 * (1 - (1 / 2 : ℝ))⁻¹ *
      Interaction.tailError α Λ * (1 - (1 / 2 : ℝ))⁻¹ at h
  norm_num at h
  have hJ' : ‖energyEmbedding P‖ ≤ 1 :=
    (energyEmbedding P).opNorm_le_bound zero_le_one (fun u => by
      simpa only [one_mul] using energyEmbedding_norm_le P u)
  have hJ : ‖energyEmbedding P‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (energyEmbedding P)]
  have hb := mul_le_mul_of_nonneg_right hJ (Interaction.tailError_nonneg α Λ)
  nlinarith only [h, hb]

/-- Ultraviolet removal converges in operator norm at a fixed real resolvent parameter. -/
theorem cutoffResolvent_tendsto (α : ℝ≥0) (P : Fock.Momentum) :
    Tendsto (fun Λ : ℝ => cutoffResolvent α Λ P) atTop (𝓝 (resolvent α P)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hb : ∀ᶠ Λ : ℝ in atTop,
      ‖cutoffResolvent α Λ P - resolvent α P‖ ≤ 4 * Interaction.tailError α Λ := by
    filter_upwards [eventually_ge_atTop (Interaction.splitRadius α)] with Λ hΛ
    exact cutoffResolvent_sub_norm_le α Λ hΛ P
  have he := (Interaction.tailError_tendsto α).const_mul 4
  simp only [mul_zero] at he
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hb he

end Froehlich.Fiber
