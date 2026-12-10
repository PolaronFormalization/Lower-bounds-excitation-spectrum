module

public import Froehlich.Decomposition.Field
public import Froehlich.Full.Position.Error
public import Froehlich.DirectIntegral.CutoffLimit
public import MathPhys.Analysis.Forms.UniformLimit

/-!
# The physical ultraviolet approximation

The approximating forms are the independently defined position-space
cutoff fields. The proved energy and field identities under LLP transfer
uniform bounds to their physical free-energy domain. These estimates
make the actual physical cutoff family Cauchy in bounded-form norm;
its limit is constructed by completeness in `PositionForm`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace NNReal

namespace Froehlich.Full.Position

/-- A cutoff-independent relative bound on the physical free energy space. -/
theorem cutoffInteraction_relative_bound (α : ℝ≥0) (Λ : ℝ) (u : ParticleField.EnergySpace) :
    ‖cutoffInteraction α Λ u u‖ ≤ (1 / 2 : ℝ) * ParticleField.freeForm.diagonal u +
      Interaction.remainder α * ‖ParticleField.energyEmbedding u‖ ^ 2 := by
  rw [Decomposition.cutoffInteraction_llp]
  have h := DirectIntegral.cutoffInteraction_relative_bound α Λ (Decomposition.energyLLP u)
  change ‖DirectIntegral.cutoffInteraction α Λ (Decomposition.energyLLP u) (Decomposition.energyLLP u)‖ ≤
    (1 / 2 : ℝ) * (DirectIntegral.freeForm (Decomposition.energyLLP u) (Decomposition.energyLLP u)).re +
      Interaction.remainder α * ‖DirectIntegral.embedding (Decomposition.energyLLP u)‖ ^ 2 at h
  rw [Decomposition.energyLLP_freeForm, Decomposition.energyLLP_embedding, LinearIsometryEquiv.norm_map] at h
  exact h

/-- All physical cutoff forms have a common bound in the normalized energy norm. -/
theorem cutoffInteraction_diagonal_bound (α : ℝ≥0) (Λ : ℝ) (u : ParticleField.EnergySpace) :
    ‖cutoffInteraction α Λ u u‖ ≤ interactionBound α * ‖u‖ ^ 2 :=
  ParticleField.freeEnergyForm.diagonal_bound_of_relative_bound (cutoffInteraction α Λ)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (Interaction.remainder_nonneg α)
    (cutoffInteraction_relative_bound α Λ) u

/-- Uniform Cauchy estimate for the actual physical cutoff family. -/
theorem cutoffInteraction_difference_bound (α : ℝ≥0) (R i j : ℝ)
    (hi : R ≤ i) (hj : R ≤ j) (u : ParticleField.EnergySpace) :
    ‖(cutoffInteraction α i - cutoffInteraction α j) u u‖ ≤ cutoffError α R * ‖u‖ ^ 2 := by
  change ‖cutoffInteraction α i u u - cutoffInteraction α j u u‖ ≤ _
  by_cases hR : R < Interaction.splitRadius α
  · rw [cutoffError, ite_eq_left hR]
    exact (norm_sub_le _ _).trans
      ((add_le_add (cutoffInteraction_diagonal_bound α i u)
        (cutoffInteraction_diagonal_bound α j u)).trans_eq (by ring))
  · have hs : Interaction.splitRadius α ≤ R := le_of_not_gt hR
    have hpos : 0 < R := (Interaction.splitRadius_pos α).trans_le hs
    have hb (Λ : ℝ) (hΛ : R ≤ Λ) :
        ‖cutoffInteraction α Λ u u - DirectIntegral.interaction α (Decomposition.energyLLP u) (Decomposition.energyLLP u)‖ ≤
          Interaction.tailError α R * ‖u‖ ^ 2 := by
      rw [Decomposition.cutoffInteraction_llp, norm_sub_rev]
      calc
        _ ≤ Interaction.tailError α Λ * ‖Decomposition.energyLLP u‖ * ‖Decomposition.energyLLP u‖ :=
          DirectIntegral.interaction_sub_cutoff_bound α Λ (hs.trans hΛ) _ _
        _ = Interaction.tailError α Λ * ‖u‖ ^ 2 := by
          rw [LinearIsometryEquiv.norm_map]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (Interaction.tailError_antitone α hpos hΛ) (sq_nonneg _)
    rw [cutoffError, ite_eq_right hR]
    calc
      _ = ‖(cutoffInteraction α i u u - DirectIntegral.interaction α (Decomposition.energyLLP u) (Decomposition.energyLLP u)) -
          (cutoffInteraction α j u u - DirectIntegral.interaction α (Decomposition.energyLLP u) (Decomposition.energyLLP u))‖ := by
        congr 1
        ring
      _ ≤ ‖cutoffInteraction α i u u - DirectIntegral.interaction α (Decomposition.energyLLP u) (Decomposition.energyLLP u)‖ +
          ‖cutoffInteraction α j u u - DirectIntegral.interaction α (Decomposition.energyLLP u) (Decomposition.energyLLP u)‖ :=
        norm_sub_le _ _
      _ ≤ _ := ((add_le_add (hb i hi) (hb j hj)).trans_eq (by ring))

/-- The physical cutoff family with proved boundedness and ultraviolet Cauchy estimates. -/
def cutoffApproximation (α : ℝ≥0) : MathPhys.FormApproximation ℝ ParticleField.EnergySpace where
  form := cutoffInteraction α
  hermitian := cutoffInteraction_hermitian α
  bound := interactionBound α
  bound_nonnegative := interactionBound_nonneg α
  diagonal_bound := cutoffInteraction_diagonal_bound α
  error := cutoffError α
  error_nonnegative := cutoffError_nonneg α
  error_tendsto := cutoffError_tendsto α
  difference_bound := cutoffInteraction_difference_bound α

end Froehlich.Full.Position
