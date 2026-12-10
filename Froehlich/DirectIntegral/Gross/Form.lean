module

public import Froehlich.Fiber.Gross.FormContinuity
public import Froehlich.DirectIntegral.Energy

/-!
# Integrating the canonical Gross forms

The explicit dressed forms have continuous Riesz representatives and
common coercivity constants. They therefore define a closed global form
on `L²(P; Fock)` with the same physical free-energy embedding. Its exact
graph is the almost-everywhere graph of the genuine dressed fiber
operators, including square-integrability of their action.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal InnerProductSpace

namespace Froehlich.DirectIntegral.Gross

/-- The uniformly coercive family of independently explicit dressed forms. -/
def formField (α : ℝ≥0) : MathPhys.FormField (volume : Measure Fock.Momentum) Fock.Space Fock.Space where
  fiber := Fiber.Gross.form α
  embedding_measurable := by
    have h : Continuous (Y := Fock.Space →L[ℂ] Fock.Space)
        (fun P => (Fiber.Gross.form α P).embedding) :=
      Fiber.energyEmbedding_continuous.congr
        (fun P => (Fiber.Gross.form_embedding α P).symm)
    exact h.aestronglyMeasurable
  riesz_measurable := by
    let q : Fock.Momentum → MathPhys.CoerciveForm Fock.Space Fock.Space := Fiber.Gross.form α
    exact MathPhys.CoerciveForm.aestronglyMeasurable_riesz_of_operator
      q (Fiber.Gross.formOperator α) (Fiber.Gross.formOperator_continuous α).aestronglyMeasurable
      (Fiber.Gross.formOperator_pairing α)
  embeddingBound := 1
  embeddingBound_nonneg := zero_le_one
  embedding_norm_le P := by
    change ‖(show Fock.Space →L[ℂ] Fock.Space from Fiber.energyEmbedding P)‖ ≤ 1
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    exact (Fiber.energyEmbedding_norm_le P u).trans_eq (one_mul ‖u‖).symm
  shift := Fiber.Gross.formRemainder α + 1
  shift_eq := Fiber.Gross.form_shift α
  lower := 1 / 2
  upper := 2 + 1 / 2 + 2 * Fiber.Gross.formRemainder α
  lower_pos := by norm_num
  lower_le_upper := by linarith [Fiber.Gross.formRemainder_nonneg α]
  lower_le _ := by change (1 / 2 : ℝ) ≤ 1 - 1 / 2; norm_num
  upper_le _ := le_rfl

/-- The integrated explicit Gross form in total momentum coordinates. -/
def form (α : ℝ≥0) : MathPhys.CoerciveForm ParticleField.Space ParticleField.Space :=
  (formField α).integrated

@[simp] theorem form_embedding (α : ℝ≥0) : (form α).embedding = DirectIntegral.embedding := by
  apply (formField α).embeddingField.toL2_congr DirectIntegral.embeddingField
  exact Filter.Eventually.of_forall (fun _ => rfl)

theorem form_integral (α : ℝ≥0) (u v : ParticleField.Space) :
    (form α).form u v =
      ∫ P, (Fiber.Gross.form α P).form (u P) (v P) :=
  (formField α).integrated_apply u v

theorem form_integrable (α : ℝ≥0) (u v : ParticleField.Space) :
    Integrable (fun P => (Fiber.Gross.form α P).form (u P) (v P)) :=
  (formField α).form_integrable u v

/-- The global graph is exactly the square-integrable family of actual dressed fiber graphs. -/
theorem form_graph_iff (α : ℝ≥0) (u v : ParticleField.Space) :
    (u, v) ∈ (form α).associatedOperator.graph ↔
      ∀ᵐ P ∂volume, (u P, v P) ∈ (Fiber.Gross.hamiltonian α P).graph :=
  (formField α).integrated_graph_iff u v

end Froehlich.DirectIntegral.Gross
