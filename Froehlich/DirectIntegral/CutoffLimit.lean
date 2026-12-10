module

public import Froehlich.DirectIntegral.Interaction
public import Froehlich.Fiber.CutoffLimit
public import MathPhys.Analysis.Forms.Comparison
public import MathPhys.Analysis.Measure.OperatorFieldBounds

/-!
# Uniform ultraviolet removal for the integrated forms

The fiber error controls the difference of the bounded Riesz fields.
Multiplication on L² preserves this uniform operator-norm bound, giving
the same mixed form error on the complete global energy space. Thus both
the total cutoff forms and their interaction parts converge to the
singular integrated forms for every pair of energy vectors.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace Topology NNReal

namespace Froehlich.DirectIntegral

/-- The ultraviolet error is unchanged when the energy forms are integrated. -/
theorem form_sub_cutoff_bound (α : ℝ≥0) (Λ : ℝ)
    (hΛ : Interaction.splitRadius α ≤ Λ) (u v : ParticleField.Space) :
    ‖(form α).form u v - (cutoffForm α Λ).form u v‖ ≤
      Interaction.tailError α Λ * ‖u‖ * ‖v‖ := by
  have hP (P : Fock.Momentum) :
      ‖(Fiber.form α P).riesz - (Fiber.cutoffForm α Λ P).riesz‖ ≤
        Interaction.tailError α Λ := by
    apply (Fiber.form α P).riesz_sub_norm_le
      (Fiber.cutoffForm α Λ P) rfl rfl (Interaction.tailError_nonneg α Λ)
    intro a b
    rw [Fiber.form_apply, Fiber.cutoffForm_apply, add_sub_add_left_eq_sub]
    exact Fiber.interaction_sub_cutoff_bound α Λ hΛ P a b
  have hB := (formField α).rieszField.toL2_sub_norm_le
    (cutoffFormField α Λ).rieszField (Interaction.tailError_nonneg α Λ)
    (Eventually.of_forall hP)
  have hR : ‖(form α).riesz - (cutoffForm α Λ).riesz‖ ≤
      Interaction.tailError α Λ := by
    change ‖(formField α).integrated.riesz - (cutoffFormField α Λ).integrated.riesz‖ ≤ _
    rw [(formField α).integrated_riesz, (cutoffFormField α Λ).integrated_riesz]
    exact hB
  have he : (form α).form u v - (cutoffForm α Λ).form u v =
      ⟪u, ((form α).riesz - (cutoffForm α Λ).riesz) v⟫_ℂ := by
    rw [sub_apply, inner_sub_right, ← (form α).riesz_spec.1,
      ← (cutoffForm α Λ).riesz_spec.1, MathPhys.CoerciveForm.shifted_apply,
      MathPhys.CoerciveForm.shifted_apply, form_embedding, cutoffForm_embedding,
      form_shift, cutoffForm_shift]
    ring
  rw [he]
  calc
    _ ≤ ‖u‖ * ‖((form α).riesz - (cutoffForm α Λ).riesz) v‖ :=
      norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (Interaction.tailError α Λ * ‖v‖) := mul_le_mul_of_nonneg_left
      (((form α).riesz - (cutoffForm α Λ).riesz).le_of_opNorm_le hR v) (norm_nonneg _)
    _ = _ := by ring

theorem interaction_sub_cutoff_bound (α : ℝ≥0) (Λ : ℝ)
    (hΛ : Interaction.splitRadius α ≤ Λ) (u v : ParticleField.Space) :
    ‖interaction α u v - cutoffInteraction α Λ u v‖ ≤
      Interaction.tailError α Λ * ‖u‖ * ‖v‖ := by
  change ‖((form α).form u v - freeForm u v) -
    ((cutoffForm α Λ).form u v - freeForm u v)‖ ≤ _
  rw [sub_sub_sub_cancel_right]
  exact form_sub_cutoff_bound α Λ hΛ u v

/-- Convergence of the actual total forms on every pair of global energy vectors. -/
theorem cutoffForm_tendsto (α : ℝ≥0) (u v : ParticleField.Space) :
    Tendsto (fun Λ : ℝ => (cutoffForm α Λ).form u v) atTop
      (𝓝 ((form α).form u v)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hb : ∀ᶠ Λ : ℝ in atTop,
      ‖(cutoffForm α Λ).form u v - (form α).form u v‖ ≤
        Interaction.tailError α Λ * ‖u‖ * ‖v‖ := by
    filter_upwards [eventually_ge_atTop (Interaction.splitRadius α)] with Λ hΛ
    rw [norm_sub_rev]
    exact form_sub_cutoff_bound α Λ hΛ u v
  have he := ((Interaction.tailError_tendsto α).mul_const ‖u‖).mul_const ‖v‖
  simp only [zero_mul] at he
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hb he

theorem cutoffInteraction_tendsto (α : ℝ≥0) (u v : ParticleField.Space) :
    Tendsto (fun Λ : ℝ => cutoffInteraction α Λ u v) atTop
      (𝓝 (interaction α u v)) :=
  (cutoffForm_tendsto α u v).sub_const (freeForm u v)

end Froehlich.DirectIntegral
