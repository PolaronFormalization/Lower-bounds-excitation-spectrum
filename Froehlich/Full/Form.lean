module

public import Froehlich.Full.Interaction

/-!
# Total full form in electron momentum

The free momentum form plus the ultraviolet limit defines the closed
semibounded form on the same free energy domain. This is parallel to
the cutoff-limit definition in the fibers.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace NNReal

namespace Froehlich.Full

open ParticleField (Space EnergySpace)
open ParticleField.Momentum

/-- The closed total form in electron momentum. -/
def form (α : ℝ≥0) : MathPhys.CoerciveForm EnergySpace Space :=
  freeEnergyForm.perturb (interaction α) (interaction_hermitian α)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (Interaction.remainder_nonneg α) (interaction_relative_bound α)

/-- The total form before removing the ultraviolet cutoff. -/
def cutoffForm (α : ℝ≥0) (Λ : ℝ) : MathPhys.CoerciveForm EnergySpace Space :=
  freeEnergyForm.perturb (cutoffInteraction α Λ)
    (ParticleField.Momentum.fieldForm_hermitian _) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (Interaction.remainder_nonneg α)
    (cutoffInteraction_relative_bound α Λ)

@[simp] theorem form_apply (α : ℝ≥0) (u v : EnergySpace) :
    (form α).form u v = freeForm u v + interaction α u v := rfl

@[simp] theorem form_embedding (α : ℝ≥0) : (form α).embedding = energyEmbedding := rfl

@[simp] theorem cutoffForm_apply (α : ℝ≥0) (Λ : ℝ) (u v : EnergySpace) :
    (cutoffForm α Λ).form u v = freeForm u v + cutoffInteraction α Λ u v := rfl

theorem form_domain (α : ℝ≥0) :
    (form α).domain = freeEnergyForm.toCoerciveForm.domain := rfl

@[simp] theorem cutoffForm_embedding (α : ℝ≥0) (Λ : ℝ) :
    (cutoffForm α Λ).embedding = energyEmbedding := rfl

@[simp] theorem form_shift (α : ℝ≥0) :
    (form α).shift = Interaction.remainder α + 1 := rfl

@[simp] theorem cutoffForm_shift (α : ℝ≥0) (Λ : ℝ) :
    (cutoffForm α Λ).shift = Interaction.remainder α + 1 := rfl

theorem cutoffForm_domain (α : ℝ≥0) (Λ : ℝ) :
    (cutoffForm α Λ).domain = freeEnergyForm.toCoerciveForm.domain := rfl

end Froehlich.Full
