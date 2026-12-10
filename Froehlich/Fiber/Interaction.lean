module

public import Froehlich.Fiber.CutoffBounds
public import Froehlich.Fiber.CutoffTail
public import MathPhys.Analysis.Forms.TailApproximation

/-!
# Fiber interaction as a limit of cutoff fields

The approximants are the ordinary Fock field with coefficient
`1_{‖k‖≤Λ} √α / ‖k‖`. Commutator estimates supply the uniform
bound and Cauchy error. The singular interaction is the limit in the
complete space of bounded forms. Uniqueness of the pairing limit also
identifies it with the explicit commutator formula.
-/

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology NNReal

namespace Froehlich.Fiber

/-- The actual cutoff family with its uniform relative and tail estimates. -/
def cutoffApproximation (α : ℝ≥0) (P : Fock.Momentum) :
    MathPhys.FormApproximation ℝ (EnergySpace P) :=
  MathPhys.FormApproximation.ofTail (fun Λ => cutoffInteraction α Λ P)
    (fun Λ => (kineticEnergy P).fieldForm_hermitian (cutoffL2 α Λ))
    (1 / 2 + Interaction.remainder α) (Interaction.splitRadius α)
    (by linarith [Interaction.remainder_nonneg α])
    (fun Λ => (freeEnergyForm P).diagonal_bound_of_relative_bound
      (cutoffInteraction α Λ P) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (Interaction.remainder_nonneg α) (cutoffInteraction_relative_bound α Λ P))
    (Interaction.tailError α) (Interaction.tailError_nonneg α)
    (Interaction.tailError_tendsto α)
    (fun R Λ hR hΛ => Interaction.tailError_antitone α
      ((Interaction.splitRadius_pos α).trans_le hR) hΛ)
    (Interaction.form (kineticEnergy P) α)
    (fun Λ hΛ u => by
      rw [norm_sub_rev]
      simpa only [pow_two, mul_assoc] using
        splitForm_sub_cutoff_bound α Λ hΛ P u u)

/-- Singular fiber interaction, defined by bounded-form completeness. -/
def interaction (α : ℝ≥0) (P : Fock.Momentum) : MathPhys.Form (EnergySpace P) :=
  (cutoffApproximation α P).limit.toForm

theorem cutoffInteraction_tendsto (α : ℝ≥0) (P : Fock.Momentum) (u v : EnergySpace P) :
    Tendsto (fun Λ : ℝ => cutoffInteraction α Λ P u v) atTop (𝓝 (interaction α P u v)) :=
  (cutoffApproximation α P).pairing_tendsto u v

theorem interaction_hermitian (α : ℝ≥0) (P : Fock.Momentum) :
    (interaction α P).IsHermitian := (cutoffApproximation α P).limit_hermitian

theorem interaction_relative_bound (α : ℝ≥0) (P : Fock.Momentum) (u : EnergySpace P) :
    ‖interaction α P u u‖ ≤ (1 / 2 : ℝ) * (freeForm P).diagonal u +
      Interaction.remainder α * ‖energyEmbedding P u‖ ^ 2 :=
  (cutoffApproximation α P).limit_diagonal_bound
    (fun w => (1 / 2 : ℝ) * (freeForm P).diagonal w +
      Interaction.remainder α * ‖energyEmbedding P w‖ ^ 2)
    (fun Λ => cutoffInteraction_relative_bound α Λ P) u

/-- The ultraviolet limit equals the auxiliary low/high commutator form. -/
theorem interaction_eq_splitForm (α : ℝ≥0) (P : Fock.Momentum) :
    interaction α P = Interaction.form (kineticEnergy P) α := by
  ext u v
  exact tendsto_nhds_unique (cutoffInteraction_tendsto α P u v)
    (cutoffInteraction_tendsto_splitForm α P u v)

end Froehlich.Fiber
