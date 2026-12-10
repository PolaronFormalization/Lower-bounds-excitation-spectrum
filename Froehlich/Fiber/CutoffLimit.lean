module

public import Froehlich.Fiber.Hamiltonian

/-!
# Quantitative ultraviolet convergence

The defining cutoff limit has the same explicit tail as the commutator
comparison form. The resulting mixed estimate is uniform in total
momentum and controls both energy-domain arguments.
-/

@[expose] public section

noncomputable section

open scoped NNReal

namespace Froehlich.Fiber

/-- The difference from a large cutoff is exactly the remaining commutator tail. -/
theorem interaction_sub_cutoff (α : ℝ≥0) (Λ : ℝ)
    (hΛ : Interaction.splitRadius α ≤ Λ) (P : Fock.Momentum) :
    interaction α P - cutoffInteraction α Λ P =
      (kineticEnergy P).momentumForm
        (tailVector α Λ ((Interaction.splitRadius_pos α).trans_le hΛ)) := by
  rw [interaction_eq_splitForm]
  exact splitForm_sub_cutoff α Λ hΛ P

/-- Uniform cutoff error on the complete free energy domain. -/
theorem interaction_sub_cutoff_bound (α : ℝ≥0) (Λ : ℝ)
    (hΛ : Interaction.splitRadius α ≤ Λ) (P : Fock.Momentum) (u v : EnergySpace P) :
    ‖interaction α P u v - cutoffInteraction α Λ P u v‖ ≤
      Interaction.tailError α Λ * ‖u‖ * ‖v‖ := by
  rw [interaction_eq_splitForm]
  exact splitForm_sub_cutoff_bound α Λ hΛ P u v

end Froehlich.Fiber
