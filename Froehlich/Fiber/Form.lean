module

public import Froehlich.Fiber.Interaction

/-!
# Total fiber form

The free energy form plus the ultraviolet limit defines the closed
semibounded total form. The relative bound supplies the representation
hypotheses; its proof does not change the free form domain.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace NNReal

namespace Froehlich.Fiber

/-- The total fiber form on the unchanged free form domain. -/
def form (α : ℝ≥0) (P : Fock.Momentum) :
    MathPhys.CoerciveForm (EnergySpace P) Fock.Space :=
  (freeEnergyForm P).perturb (interaction α P) (interaction_hermitian α P)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (Interaction.remainder_nonneg α) (interaction_relative_bound α P)

@[simp] theorem form_apply (α : ℝ≥0) (P : Fock.Momentum) (u v : EnergySpace P) :
    (form α P).form u v = freeForm P u v + interaction α P u v := rfl

@[simp] theorem form_embedding (α : ℝ≥0) (P : Fock.Momentum) :
    (form α P).embedding = energyEmbedding P := rfl

theorem form_domain (α : ℝ≥0) (P : Fock.Momentum) :
    (form α P).domain = (freeEnergyForm P).toCoerciveForm.domain := rfl

/-- The limit construction agrees with the auxiliary split-form construction. -/
theorem form_eq_splitForm (α : ℝ≥0) (P : Fock.Momentum) :
    form α P = Interaction.closedForm (kineticEnergy P) α := by
  simp only [form, Interaction.closedForm, interaction_eq_splitForm]
  rfl

end Froehlich.Fiber
