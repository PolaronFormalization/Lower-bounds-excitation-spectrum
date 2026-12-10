module

public import Froehlich.Fiber.Cutoff
public import Froehlich.Interaction.TailBound

/-!
# Ultraviolet tail estimates on the fiber energy domain

The low/high commutator form provides an explicit comparison for cutoff
fields. Its remaining tail tends uniformly to zero on bounded energy
sets. It supplies estimates for the cutoff-limit construction; it does
not define the fiber Hamiltonian.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology InnerProductSpace NNReal

namespace Froehlich.Fiber

/-- Exact difference between the comparison form and a sufficiently large cutoff. -/
theorem splitForm_sub_cutoff (α : ℝ≥0) (Λ : ℝ)
    (hΛ : Interaction.splitRadius α ≤ Λ) (P : Fock.Momentum) :
    Interaction.form (kineticEnergy P) α - cutoffInteraction α Λ P =
      (kineticEnergy P).momentumForm
        (tailVector α Λ ((Interaction.splitRadius_pos α).trans_le hΛ)) := by
  have h := cutoffInteraction_sub α (Interaction.splitRadius α) Λ
    (Interaction.splitRadius_pos α) ((Interaction.splitRadius_pos α).trans_le hΛ) hΛ P
  change cutoffInteraction α Λ P - cutoffInteraction α (Interaction.splitRadius α) P =
    (kineticEnergy P).momentumForm (fun j =>
      tailVector α (Interaction.splitRadius α) (Interaction.splitRadius_pos α) j -
        tailVector α Λ ((Interaction.splitRadius_pos α).trans_le hΛ) j) at h
  rw [(kineticEnergy P).momentumForm_sub] at h
  rw [sub_eq_iff_eq_add] at h
  rw [h]
  dsimp only [Interaction.form, cutoffInteraction]
  abel

/-- Quantitative cutoff error on the complete free energy domain. -/
theorem splitForm_sub_cutoff_bound (α : ℝ≥0) (Λ : ℝ)
    (hΛ : Interaction.splitRadius α ≤ Λ) (P : Fock.Momentum) (u v : EnergySpace P) :
    ‖Interaction.form (kineticEnergy P) α u v - cutoffInteraction α Λ P u v‖ ≤
      Interaction.tailError α Λ * ‖u‖ * ‖v‖ := by
  change ‖(Interaction.form (kineticEnergy P) α - cutoffInteraction α Λ P) u v‖ ≤ _
  rw [splitForm_sub_cutoff α Λ hΛ P]
  exact Interaction.tail_mixed_bound (kineticEnergy P) α Λ
    ((Interaction.splitRadius_pos α).trans_le hΛ) u v

/-- Cutoff field forms converge to the explicit comparison form. -/
theorem cutoffInteraction_tendsto_splitForm (α : ℝ≥0) (P : Fock.Momentum) (u v : EnergySpace P) :
    Tendsto (fun Λ : ℝ => cutoffInteraction α Λ P u v) atTop
      (𝓝 (Interaction.form (kineticEnergy P) α u v)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hb : ∀ᶠ Λ : ℝ in atTop,
      ‖cutoffInteraction α Λ P u v - Interaction.form (kineticEnergy P) α u v‖ ≤
        Interaction.tailError α Λ * ‖u‖ * ‖v‖ := by
    filter_upwards [eventually_ge_atTop (Interaction.splitRadius α)] with Λ hΛ
    rw [norm_sub_rev]
    exact splitForm_sub_cutoff_bound α Λ hΛ P u v
  have he := ((Interaction.tailError_tendsto α).mul_const ‖u‖).mul_const ‖v‖
  simp only [zero_mul] at he
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hb he

end Froehlich.Fiber
