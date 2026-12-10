module

public import Froehlich.Fiber.CutoffLimit

/-!
# Independence of the auxiliary ultraviolet split

The singular interaction can be written as the field below any positive
radius plus the momentum commutator of the tail above that radius. The
particular large radius chosen to establish the relative bound therefore
has no effect on the interaction or on the associated Hamiltonian.
-/

@[expose] public section

noncomputable section

open scoped NNReal

namespace Froehlich.Fiber

/-- Every positive splitting radius gives the same singular interaction form. -/
theorem interaction_split (α : ℝ≥0) (R : ℝ) (hR : 0 < R) (P : Fock.Momentum) :
    interaction α P = cutoffInteraction α R P +
      (kineticEnergy P).momentumForm (tailVector α R hR) := by
  let Λ := max R (Interaction.splitRadius α)
  have hΛ : 0 < Λ := hR.trans_le (le_max_left _ _)
  have hs := cutoffInteraction_sub α R Λ hR hΛ (le_max_left _ _) P
  change cutoffInteraction α Λ P - cutoffInteraction α R P =
    (kineticEnergy P).momentumForm (fun j =>
      tailVector α R hR j - tailVector α Λ hΛ j) at hs
  rw [(kineticEnergy P).momentumForm_sub] at hs
  have ht := interaction_sub_cutoff α Λ (le_max_right _ _) P
  have he : interaction α P - cutoffInteraction α R P =
      (kineticEnergy P).momentumForm (tailVector α R hR) := by
    calc
      _ = (interaction α P - cutoffInteraction α Λ P) +
          (cutoffInteraction α Λ P - cutoffInteraction α R P) := by abel
      _ = _ := by rw [ht, hs]; abel
  exact sub_eq_iff_eq_add.mp he |>.trans (add_comm _ _)

end Froehlich.Fiber
