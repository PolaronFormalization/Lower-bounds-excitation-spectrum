module

public import Froehlich.DirectIntegral.Form
public import Froehlich.DirectIntegral.Cutoff

/-!
# Integrated ultraviolet cutoff forms

Integrating the ordinary cutoff fiber forms gives a genuine global form
on the same energy coordinates as the singular interaction. The pairing
is the integral of free energy plus the literal creation-and-annihilation
field. Its associated operator equals the existing full cutoff direct
integral, proved by equality of the constructed resolvents.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace Froehlich.DirectIntegral

/-- The uniformly coercive family of the ordinary cutoff fiber forms. -/
def cutoffFormField (α : ℝ≥0) (Λ : ℝ) :
    MathPhys.FormField (volume : Measure Fock.Momentum) Fock.Space Fock.Space where
  fiber := Fiber.cutoffForm α Λ
  embedding_measurable := (Fiber.energyEmbedding_continuous.congr
    (fun P => (Fiber.cutoffForm_embedding α Λ P).symm)).stronglyMeasurable.aestronglyMeasurable
  riesz_measurable := by
    let q : Fock.Momentum → MathPhys.CoerciveForm Fock.Space Fock.Space := Fiber.cutoffForm α Λ
    exact MathPhys.CoerciveForm.aestronglyMeasurable_riesz_of_operator
      (Q := Fock.Space) (H := Fock.Space) q (Fiber.cutoffShiftedOperator α Λ)
      (Fiber.cutoffShiftedOperator_continuous α Λ).stronglyMeasurable.aestronglyMeasurable
      (Fiber.cutoffShiftedOperator_pairing α Λ)
  embeddingBound := 1
  embeddingBound_nonneg := zero_le_one
  embedding_norm_le P := (formField α).embedding_norm_le P
  shift := Interaction.remainder α + 1
  shift_eq _ := rfl
  lower := 1 / 2
  upper := 2 + 1 / 2 + 2 * Interaction.remainder α
  lower_pos := by norm_num
  lower_le_upper := by linarith [Interaction.remainder_nonneg α]
  lower_le P := by
    change (1 / 2 : ℝ) ≤ 1 - 1 / 2
    norm_num
  upper_le _ := le_rfl

/-- The global cutoff form obtained by integration on the fixed energy carrier. -/
def cutoffForm (α : ℝ≥0) (Λ : ℝ) : MathPhys.CoerciveForm ParticleField.Space ParticleField.Space :=
  (cutoffFormField α Λ).integrated

@[simp] theorem cutoffForm_embedding (α : ℝ≥0) (Λ : ℝ) :
    (cutoffForm α Λ).embedding = embedding := by
  apply (cutoffFormField α Λ).embeddingField.toL2_congr embeddingField
  exact Filter.Eventually.of_forall (fun _ => rfl)

@[simp] theorem cutoffForm_shift (α : ℝ≥0) (Λ : ℝ) :
    (cutoffForm α Λ).shift = Interaction.remainder α + 1 := rfl

theorem cutoffForm_apply (α : ℝ≥0) (Λ : ℝ) (u v : ParticleField.Space) :
    (cutoffForm α Λ).form u v =
      ∫ P, (Fiber.cutoffForm α Λ P).form (u P) (v P) :=
  (cutoffFormField α Λ).integrated_apply u v

theorem cutoffForm_integrable (α : ℝ≥0) (Λ : ℝ) (u v : ParticleField.Space) :
    Integrable (fun P => (Fiber.cutoffForm α Λ P).form (u P) (v P)) :=
  (cutoffFormField α Λ).form_integrable u v

/-- The integrated cutoff pairing contains the actual ordinary Fock field. -/
theorem cutoffForm_field_pairing (α : ℝ≥0) (Λ : ℝ) (u v : ParticleField.Space) :
    (cutoffForm α Λ).form u v = ∫ P,
      (⟪u P, v P⟫_ℂ - ⟪Fiber.energyEmbedding P (u P), Fiber.energyEmbedding P (v P)⟫_ℂ) +
        ⟪Fiber.energyEmbedding P (u P),
          Fock.field (cutoffL2 α Λ) ((Fiber.kineticEnergy P).numberInput (v P))⟫_ℂ := by
  rw [cutoffForm_apply]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro P
  change (Fiber.cutoffForm α Λ P).form ((Fiber.energyCoordinates P).symm (u P))
    ((Fiber.energyCoordinates P).symm (v P)) = _
  rw [Fiber.cutoffForm_apply, Fiber.freeForm_apply, Fiber.cutoffInteraction_apply]
  rfl

theorem cutoffForm_resolvent (α : ℝ≥0) (Λ : ℝ) :
    (cutoffForm α Λ).resolvent = cutoffResolvent α Λ := by
  rw [cutoffForm, (cutoffFormField α Λ).integrated_resolvent]
  apply (cutoffFormField α Λ).resolventField.toL2_congr (Fiber.cutoffResolventField α Λ)
  exact Filter.Eventually.of_forall (fun _ => rfl)

/-- The global cutoff form represents exactly the full cutoff direct-integral operator. -/
theorem cutoffForm_associatedOperator (α : ℝ≥0) (Λ : ℝ) :
    (cutoffForm α Λ).associatedOperator = cutoffHamiltonian α Λ := by
  unfold MathPhys.CoerciveForm.associatedOperator cutoffHamiltonian
    MathPhys.OperatorField.directIntegral
  simp only [cutoffForm_resolvent, cutoffForm_shift, cutoffResolvent]

end Froehlich.DirectIntegral
