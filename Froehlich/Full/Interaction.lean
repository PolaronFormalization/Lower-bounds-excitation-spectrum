module

public import MathPhys.QFT.ParticleField.Momentum.Field
public import Froehlich.Full.Position.Approximation

/-!
# Full interaction in electron momentum

The cutoff field is the sum of the momentum-represented creation and
annihilation actions. Its pairing is a Hermitian form on the free energy
space. The existing physical cutoff estimates, transported by Fourier,
prove that this family has a bounded-form limit. The earlier position
construction uses LLP in proving its uniform bounds; no claim of an
independent LLP-free estimate is made here.
-/

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology NNReal

namespace Froehlich.Full

open ParticleField (Space EnergySpace)
open ParticleField.Momentum

/-- The ordinary cutoff field on the full momentum energy domain. -/
def cutoffField (α : ℝ≥0) (Λ : ℝ) : EnergySpace →L[ℂ] Space :=
  ParticleField.Momentum.field (cutoffL2 α Λ)

/-- The cutoff interaction, as a form of the momentum-space field. -/
def cutoffInteraction (α : ℝ≥0) (Λ : ℝ) : MathPhys.Form EnergySpace :=
  ParticleField.Momentum.fieldForm (cutoffL2 α Λ)

theorem cutoffInteraction_apply (α : ℝ≥0) (Λ : ℝ) (u v : EnergySpace) :
    cutoffInteraction α Λ u v = ⟪energyEmbedding u, cutoffField α Λ v⟫_ℂ :=
  ParticleField.Momentum.fieldForm_apply _ u v

theorem cutoffInteraction_eq_position (α : ℝ≥0) (Λ : ℝ) :
    cutoffInteraction α Λ = Froehlich.Full.Position.cutoffInteraction α Λ :=
  ParticleField.Momentum.fieldForm_eq_position _

theorem cutoffInteraction_hermitian (α : ℝ≥0) (Λ : ℝ) :
    (cutoffInteraction α Λ).IsHermitian :=
  ParticleField.Momentum.fieldForm_hermitian _

theorem cutoffInteraction_bound (α : ℝ≥0) (Λ : ℝ) (u v : EnergySpace) :
    ‖cutoffInteraction α Λ u v‖ ≤ 2 * ‖cutoffL2 α Λ‖ * ‖u‖ * ‖v‖ := by
  rw [cutoffInteraction_eq_position]
  exact Position.cutoffInteraction_bound α Λ u v

theorem cutoffInteraction_relative_bound (α : ℝ≥0) (Λ : ℝ) (u : EnergySpace) :
    ‖cutoffInteraction α Λ u u‖ ≤ (1 / 2 : ℝ) * freeForm.diagonal u +
      Interaction.remainder α * ‖energyEmbedding u‖ ^ 2 := by
  rw [cutoffInteraction_eq_position, freeForm_eq_position, embedding_norm]
  exact Froehlich.Full.Position.cutoffInteraction_relative_bound α Λ u

/-- The momentum cutoff family, with its proved norm estimates. -/
def cutoffApproximation (α : ℝ≥0) : MathPhys.FormApproximation ℝ EnergySpace where
  form := cutoffInteraction α
  hermitian Λ := ParticleField.Momentum.fieldForm_hermitian _
  bound := Froehlich.Full.Position.interactionBound α
  bound_nonnegative := Froehlich.Full.Position.interactionBound_nonneg α
  diagonal_bound Λ u := by
    rw [cutoffInteraction_eq_position]
    exact Froehlich.Full.Position.cutoffInteraction_diagonal_bound α Λ u
  error := Froehlich.Full.Position.cutoffError α
  error_nonnegative := Froehlich.Full.Position.cutoffError_nonneg α
  error_tendsto := Froehlich.Full.Position.cutoffError_tendsto α
  difference_bound R i j hi hj u := by
    rw [cutoffInteraction_eq_position, cutoffInteraction_eq_position]
    exact Froehlich.Full.Position.cutoffInteraction_difference_bound α R i j hi hj u

/-- Singular full interaction defined as the limit of the momentum cutoff fields. -/
def interaction (α : ℝ≥0) : MathPhys.Form EnergySpace :=
  (cutoffApproximation α).limit.toForm

theorem cutoffInteraction_tendsto (α : ℝ≥0) (u v : EnergySpace) :
    Tendsto (fun Λ : ℝ => cutoffInteraction α Λ u v) atTop (𝓝 (interaction α u v)) :=
  (cutoffApproximation α).pairing_tendsto u v

theorem interaction_hermitian (α : ℝ≥0) : (interaction α).IsHermitian :=
  (cutoffApproximation α).limit_hermitian

theorem interaction_relative_bound (α : ℝ≥0) (u : EnergySpace) :
    ‖interaction α u u‖ ≤ (1 / 2 : ℝ) * freeForm.diagonal u +
      Interaction.remainder α * ‖energyEmbedding u‖ ^ 2 :=
  (cutoffApproximation α).limit_diagonal_bound
    (fun w => (1 / 2 : ℝ) * freeForm.diagonal w +
      Interaction.remainder α * ‖energyEmbedding w‖ ^ 2)
    (cutoffInteraction_relative_bound α) u

end Froehlich.Full
