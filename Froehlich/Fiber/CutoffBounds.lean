module

public import Froehlich.Fiber.Cutoff

/-!
# Uniform relative bounds for cutoff fields

Each cutoff field has relative free-form bound one half with a common
remainder. The low part uses the number estimate; the high shell uses
the momentum commutator. These estimates precede ultraviolet removal.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace NNReal

namespace Froehlich.Fiber

/-- Every cutoff has the same relative bound as the singular interaction. -/
theorem cutoffInteraction_relative_bound (α : ℝ≥0) (Λ : ℝ) (P : Fock.Momentum)
    (u : EnergySpace P) :
    ‖cutoffInteraction α Λ P u u‖ ≤
      (1 / 2 : ℝ) * (freeForm P).diagonal u +
        Interaction.remainder α * ‖energyEmbedding P u‖ ^ 2 := by
  by_cases hΛ : Λ ≤ Interaction.splitRadius α
  · have h := (kineticEnergy P).fieldForm_relative_bound (cutoffL2 α Λ)
      (by norm_num : (0 : ℝ) < 1 / 2) u
    have hm : max Λ 0 ≤ Interaction.splitRadius α :=
      max_le hΛ (Interaction.splitRadius_pos α).le
    have hn : 2 * ‖cutoffL2 α Λ‖ ^ 2 ≤ Interaction.remainder α := by
      rw [cutoffL2_norm_sq]
      have hmul := mul_le_mul_of_nonneg_left hm
        (by positivity : 0 ≤ 8 * Real.pi * (α : ℝ))
      have hp : 0 ≤ 8 * Real.pi * (α : ℝ) * Interaction.splitRadius α := by
        have hr := (Interaction.splitRadius_pos α).le
        positivity
      unfold Interaction.remainder
      nlinarith
    norm_num at h
    change ‖cutoffInteraction α Λ P u u‖ ≤
      (1 / 2 : ℝ) * (freeForm P).diagonal u +
        2 * ‖cutoffL2 α Λ‖ ^ 2 * ‖energyEmbedding P u‖ ^ 2 at h
    exact h.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right hn (sq_nonneg _)) _)
  · have hRΛ := le_of_not_ge hΛ
    have hp := (Interaction.splitRadius_pos α).trans_le hRΛ
    have hs : (∑ j : Fin 3,
        ‖shellVector α (Interaction.splitRadius α) Λ
          (Interaction.splitRadius_pos α) hp j‖ ^ 2) ≤ 1 / 64 := by
      apply (shellVector_sum_norm_sq_le α _ Λ (Interaction.splitRadius_pos α) hp hRΛ).trans
      apply (div_le_iff₀ (Interaction.splitRadius_pos α)).mpr
      unfold Interaction.splitRadius
      linarith
    have hlo := (kineticEnergy P).fieldForm_relative_bound
      (cutoffL2 α (Interaction.splitRadius α)) (by norm_num : (0 : ℝ) < 1 / 4) u
    rw [cutoffL2_norm_sq, max_eq_left (Interaction.splitRadius_pos α).le] at hlo
    have hhi := (kineticEnergy P).momentumForm_small
      (shellVector α (Interaction.splitRadius α) Λ (Interaction.splitRadius_pos α) hp)
      hs u
    rw [(kineticEnergy P).energy.norm_sq] at hhi
    have he := cutoffInteraction_sub α (Interaction.splitRadius α) Λ
      (Interaction.splitRadius_pos α) hp hRΛ P
    rw [sub_eq_iff_eq_add] at he
    rw [he]
    apply (norm_add_le _ _).trans ((add_le_add hhi hlo).trans_eq ?_)
    change (1 / 4 : ℝ) * ((freeForm P).diagonal u + ‖energyEmbedding P u‖ ^ 2) +
      ((1 / 4 : ℝ) * (freeForm P).diagonal u +
        (1 / 4 : ℝ)⁻¹ * (4 * Real.pi * (α : ℝ) * Interaction.splitRadius α) *
          ‖energyEmbedding P u‖ ^ 2) = _
    unfold Interaction.remainder
    norm_num
    ring

end Froehlich.Fiber
