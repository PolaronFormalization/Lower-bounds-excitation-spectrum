module

public import Froehlich.DirectIntegral.Energy
public import Froehlich.DirectIntegral.CutoffForm

/-!
# Uniform global interaction bounds

Subtracting the normalized free form defines the singular and cutoff
interactions on the global energy space. Their pairings are integrals of
the corresponding literal fiber interactions. Integrating the relative
fiber bounds proves the same relative bound `1/2` globally, with the
remainder independent of total momentum and ultraviolet cutoff.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace Froehlich.DirectIntegral

/-- The singular interaction on the complete global fiber energy space. -/
def interaction (α : ℝ≥0) : MathPhys.Form ParticleField.Space :=
  (form α).form - freeForm

/-- The ordinary cutoff interaction on the same global energy space. -/
def cutoffInteraction (α : ℝ≥0) (Λ : ℝ) : MathPhys.Form ParticleField.Space :=
  (cutoffForm α Λ).form - freeForm

theorem interaction_hermitian (α : ℝ≥0) : (interaction α).IsHermitian :=
  (form α).hermitian.sub energyForm.hermitian

theorem cutoffInteraction_hermitian (α : ℝ≥0) (Λ : ℝ) :
    (cutoffInteraction α Λ).IsHermitian :=
  (cutoffForm α Λ).hermitian.sub energyForm.hermitian

private theorem coordinate_interaction (α : ℝ≥0) (P : Fock.Momentum) (u v : Fock.Space) :
    (Fiber.form α P).form u v -
      (⟪u, v⟫_ℂ - ⟪Fiber.energyEmbedding P u, Fiber.energyEmbedding P v⟫_ℂ) =
        Interaction.form (Fiber.kineticEnergy P) α u v := by
  rw [Fiber.form_eq_splitForm]
  change (⟪u, v⟫_ℂ - ⟪Fiber.energyEmbedding P u, Fiber.energyEmbedding P v⟫_ℂ) +
    Interaction.form (Fiber.kineticEnergy P) α u v - _ = _
  ring

private theorem coordinate_cutoff_interaction (α : ℝ≥0) (Λ : ℝ) (P : Fock.Momentum)
    (u v : Fock.Space) :
    (Fiber.cutoffForm α Λ P).form u v -
      (⟪u, v⟫_ℂ - ⟪Fiber.energyEmbedding P u, Fiber.energyEmbedding P v⟫_ℂ) =
        (Fiber.kineticEnergy P).fieldForm (cutoffL2 α Λ) u v := by
  change (⟪u, v⟫_ℂ - ⟪Fiber.energyEmbedding P u, Fiber.energyEmbedding P v⟫_ℂ) +
    (Fiber.kineticEnergy P).fieldForm (cutoffL2 α Λ) u v - _ = _
  ring

theorem interaction_integrable (α : ℝ≥0) (u v : ParticleField.Space) :
    Integrable (fun P => Interaction.form (Fiber.kineticEnergy P) α (u P) (v P)) :=
  ((form_integrable α u v).sub (freeForm_integrable u v)).congr
    (Filter.Eventually.of_forall (fun P => coordinate_interaction α P (u P) (v P)))

theorem cutoffInteraction_integrable (α : ℝ≥0) (Λ : ℝ) (u v : ParticleField.Space) :
    Integrable (fun P => (Fiber.kineticEnergy P).fieldForm (cutoffL2 α Λ) (u P) (v P)) :=
  ((cutoffForm_integrable α Λ u v).sub (freeForm_integrable u v)).congr
    (Filter.Eventually.of_forall (fun P => coordinate_cutoff_interaction α Λ P (u P) (v P)))

theorem interaction_integral (α : ℝ≥0) (u v : ParticleField.Space) :
    interaction α u v =
      ∫ P, Interaction.form (Fiber.kineticEnergy P) α (u P) (v P) := by
  change (form α).form u v - freeForm u v = _
  rw [form_apply, freeForm_integral,
    ← integral_sub (form_integrable α u v) (freeForm_integrable u v)]
  exact integral_congr_ae (Filter.Eventually.of_forall
    (fun P => coordinate_interaction α P (u P) (v P)))

theorem cutoffInteraction_integral (α : ℝ≥0) (Λ : ℝ) (u v : ParticleField.Space) :
    cutoffInteraction α Λ u v =
      ∫ P, (Fiber.kineticEnergy P).fieldForm (cutoffL2 α Λ) (u P) (v P) := by
  change (cutoffForm α Λ).form u v - freeForm u v = _
  rw [cutoffForm_apply, freeForm_integral,
    ← integral_sub (cutoffForm_integrable α Λ u v) (freeForm_integrable u v)]
  exact integral_congr_ae (Filter.Eventually.of_forall
    (fun P => coordinate_cutoff_interaction α Λ P (u P) (v P)))

/-- The cutoff interaction is the integrated pairing with the actual Fock field. -/
theorem cutoffInteraction_field_pairing (α : ℝ≥0) (Λ : ℝ) (u v : ParticleField.Space) :
    cutoffInteraction α Λ u v = ∫ P,
      ⟪Fiber.energyEmbedding P (u P),
        Fock.field (cutoffL2 α Λ) ((Fiber.kineticEnergy P).numberInput (v P))⟫_ℂ := by
  rw [cutoffInteraction_integral]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun P =>
    (Fiber.kineticEnergy P).fieldForm_eq_pairing _ _ _))

private theorem integral_relative_bound (u : ParticleField.Space) (c : ℝ)
    (b : Fock.Momentum → ℂ) (hb : Integrable b)
    (h : ∀ P, ‖b P‖ ≤ (1 / 2 : ℝ) * (‖u P‖ ^ 2 - ‖Fiber.energyEmbedding P (u P)‖ ^ 2) +
      c * ‖Fiber.energyEmbedding P (u P)‖ ^ 2) :
    ‖∫ P, b P‖ ≤ (1 / 2 : ℝ) * freeForm.diagonal u + c * ‖embedding u‖ ^ 2 := by
  have hu : Integrable (fun P => ‖u P‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hJ := embedding_sq_integrable u
  calc
    _ ≤ ∫ P, ‖b P‖ := norm_integral_le_integral_norm b
    _ ≤ ∫ P, (1 / 2 : ℝ) * (‖u P‖ ^ 2 - ‖Fiber.energyEmbedding P (u P)‖ ^ 2) +
        c * ‖Fiber.energyEmbedding P (u P)‖ ^ 2 :=
      integral_mono_ae hb.norm (((hu.sub hJ).const_mul (1 / 2 : ℝ)).add (hJ.const_mul c))
        (Filter.Eventually.of_forall h)
    _ = _ := by
      rw [integral_add
        (f := fun P => (1 / 2 : ℝ) * (‖u P‖ ^ 2 - ‖Fiber.energyEmbedding P (u P)‖ ^ 2))
        (g := fun P => c * ‖Fiber.energyEmbedding P (u P)‖ ^ 2)
        ((hu.sub hJ).const_mul (1 / 2 : ℝ)) (hJ.const_mul c),
        integral_const_mul, integral_sub hu hJ, integral_const_mul,
        ← MathPhys.L2.norm_sq (𝕜 := ℂ), ← embedding_norm_sq, freeForm_diagonal]

private theorem coordinate_free_diagonal (P : Fock.Momentum) (u : Fock.Space) :
    (Fiber.kineticEnergy P).energy.form.diagonal u =
      ‖u‖ ^ 2 - ‖Fiber.energyEmbedding P u‖ ^ 2 := by
  have h := (Fiber.kineticEnergy P).energy.norm_sq u
  rw [Fiber.kineticEnergy_embedding] at h
  exact eq_sub_of_add_eq h.symm

/-- The singular interaction has uniform relative free-energy bound one half globally. -/
theorem interaction_relative_bound (α : ℝ≥0) (u : ParticleField.Space) :
    ‖interaction α u u‖ ≤ (1 / 2 : ℝ) * freeForm.diagonal u +
      Interaction.remainder α * ‖embedding u‖ ^ 2 := by
  rw [interaction_integral]
  apply integral_relative_bound u _ _ (interaction_integrable α u u)
  intro P
  simpa only [coordinate_free_diagonal, Fiber.kineticEnergy_embedding] using
    Interaction.form_relative_bound (Fiber.kineticEnergy P) α (u P)

/-- The same relative bound holds uniformly for every ultraviolet cutoff. -/
theorem cutoffInteraction_relative_bound (α : ℝ≥0) (Λ : ℝ) (u : ParticleField.Space) :
    ‖cutoffInteraction α Λ u u‖ ≤ (1 / 2 : ℝ) * freeForm.diagonal u +
      Interaction.remainder α * ‖embedding u‖ ^ 2 := by
  rw [cutoffInteraction_integral]
  apply integral_relative_bound u _ _ (cutoffInteraction_integrable α Λ u u)
  intro P
  have h := Fiber.cutoffInteraction_relative_bound α Λ P
    ((Fiber.energyCoordinates P).symm (u P))
  change ‖(Fiber.kineticEnergy P).fieldForm (cutoffL2 α Λ) (u P) (u P)‖ ≤
    (1 / 2 : ℝ) * (Fiber.kineticEnergy P).energy.form.diagonal (u P) +
      Interaction.remainder α * ‖(Fiber.kineticEnergy P).energy.embedding (u P)‖ ^ 2 at h
  simpa only [coordinate_free_diagonal, Fiber.kineticEnergy_embedding] using h

end Froehlich.DirectIntegral
