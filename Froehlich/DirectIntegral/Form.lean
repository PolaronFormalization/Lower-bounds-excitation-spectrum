module

public import Froehlich.DirectIntegral.Hamiltonian
public import MathPhys.Analysis.Forms.DirectIntegralOperator

/-!
# The integrated fiber energy form

The global energy coordinates are `L²(ℝ³; Fock)`. Their physical embedding
multiplies each total-momentum fiber by the reciprocal free energy weight.
Integrating the concrete singular fiber forms gives a genuine coercive
form on these coordinates. Its associated operator is proved to equal
the direct integral of the fiber Hamiltonians.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace Froehlich.DirectIntegral

/-- Reciprocal free-energy weights as a field of physical embeddings. -/
def embeddingField : MathPhys.OperatorField (volume : Measure Fock.Momentum)
    Fock.Space Fock.Space where
  operator := Fiber.energyEmbedding
  measurable := Fiber.energyEmbedding_continuous.stronglyMeasurable.aestronglyMeasurable
  bound := 1
  bound_nonneg := zero_le_one
  norm_le := Filter.Eventually.of_forall (fun P => by
    apply (show Fock.Space →L[ℂ] Fock.Space from
      Fiber.energyEmbedding P).opNorm_le_bound zero_le_one
    intro u
    exact (Fiber.energyEmbedding_norm_le P u).trans_eq (one_mul ‖u‖).symm)

/-- The physical embedding of the global fiber energy coordinates. -/
def embedding : ParticleField.Space →L[ℂ] ParticleField.Space := embeddingField.toL2

theorem embedding_ae (u : ParticleField.Space) :
    embedding u =ᵐ[volume] fun P => Fiber.energyEmbedding P (u P) :=
  embeddingField.toL2_apply u

theorem embedding_norm_le : ‖embedding‖ ≤ 1 := embeddingField.toL2_norm_le

/-- The concrete singular fiber forms with their proved uniform data. -/
def formField (α : ℝ≥0) :
    MathPhys.FormField (volume : Measure Fock.Momentum) Fock.Space Fock.Space where
  fiber := Fiber.form α
  embedding_measurable := (Fiber.energyEmbedding_continuous.congr
    (fun P => (Fiber.form_embedding α P).symm)).stronglyMeasurable.aestronglyMeasurable
  riesz_measurable := by
    let q : Fock.Momentum → MathPhys.CoerciveForm Fock.Space Fock.Space := Fiber.form α
    exact MathPhys.CoerciveForm.aestronglyMeasurable_riesz_of_operator
      (Q := Fock.Space) (H := Fock.Space) q (Fiber.shiftedOperator α)
      (Fiber.shiftedOperator_continuous α).stronglyMeasurable.aestronglyMeasurable
      (Fiber.shiftedOperator_pairing α)
  embeddingBound := 1
  embeddingBound_nonneg := zero_le_one
  embedding_norm_le P := by
    change ‖(show Fock.Space →L[ℂ] Fock.Space from Fiber.energyEmbedding P)‖ ≤ 1
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    exact (Fiber.energyEmbedding_norm_le P u).trans_eq (one_mul ‖u‖).symm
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

/-- The total-momentum energy form obtained by integrating the actual singular fibers. -/
def form (α : ℝ≥0) : MathPhys.CoerciveForm ParticleField.Space ParticleField.Space :=
  (formField α).integrated

@[simp] theorem form_embedding (α : ℝ≥0) :
    (form α).embedding = embedding := by
  apply (formField α).embeddingField.toL2_congr embeddingField
  exact Filter.Eventually.of_forall (fun _ => rfl)

@[simp] theorem form_shift (α : ℝ≥0) :
    (form α).shift = Interaction.remainder α + 1 := rfl

theorem embedding_injective : Function.Injective embedding := by
  rw [← form_embedding 0]
  exact (form 0).embedding_injective

theorem embedding_dense : DenseRange embedding := by
  rw [← form_embedding 0]
  exact (form 0).embedding_dense

/-- Exact integral pairing on the entire global energy space. -/
theorem form_apply (α : ℝ≥0) (u v : ParticleField.Space) :
    (form α).form u v =
      ∫ P, (Fiber.form α P).form (u P) (v P) :=
  (formField α).integrated_apply u v

theorem form_integrable (α : ℝ≥0) (u v : ParticleField.Space) :
    Integrable (fun P => (Fiber.form α P).form (u P) (v P)) :=
  (formField α).form_integrable u v

/-- The integrated form resolvent is the actual full fibered resolvent. -/
theorem form_resolvent (α : ℝ≥0) : (form α).resolvent = resolvent α := by
  rw [form, (formField α).integrated_resolvent]
  apply (formField α).resolventField.toL2_congr (Fiber.resolventField α)
  exact Filter.Eventually.of_forall (fun _ => rfl)

/-- The form construction and the direct-integral operator construction agree. -/
theorem form_associatedOperator (α : ℝ≥0) :
    (form α).associatedOperator = hamiltonian α := by
  unfold MathPhys.CoerciveForm.associatedOperator hamiltonian
    MathPhys.OperatorField.directIntegral
  simp only [form_resolvent, form_shift, resolvent]

end Froehlich.DirectIntegral
