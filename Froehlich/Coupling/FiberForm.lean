module

public import Froehlich.Coupling.Sign
public import Froehlich.Coupling.FiberParity
public import MathPhys.QFT.Fock.FieldScaling

/-!
# Fiber forms with signed coupling

The cutoff interaction is the actual ordinary field with coefficient
`1_{‖k‖≤Λ} g/‖k‖`. Its ultraviolet limit is the real sign multiple of
the canonical singular interaction at `α=g²`. The unchanged relative
bound constructs a closed signed total form on the exact free energy
domain. No signed Hamiltonian is defined by unitary conjugation.
-/

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace Froehlich.Signed.Fiber

def cutoffInteraction (g Λ : ℝ) (P : Fock.Momentum) : MathPhys.Form (Froehlich.Fiber.EnergySpace P) :=
  (Froehlich.Fiber.kineticEnergy P).fieldForm (Signed.cutoffL2 g Λ)

theorem cutoffInteraction_eq (g Λ : ℝ) (P : Fock.Momentum) :
    cutoffInteraction g Λ P = (couplingSign g : ℂ) •
      Froehlich.Fiber.cutoffInteraction (coupling g) Λ P :=
  (Froehlich.Fiber.kineticEnergy P).fieldForm_real_smul (couplingSign g) _

/-- The signed singular interaction, identified below with the actual signed cutoff limit. -/
def interaction (g : ℝ) (P : Fock.Momentum) : MathPhys.Form (Froehlich.Fiber.EnergySpace P) :=
  (couplingSign g : ℂ) • Froehlich.Fiber.interaction (coupling g) P

theorem cutoffInteraction_tendsto (g : ℝ) (P : Fock.Momentum)
    (u v : Froehlich.Fiber.EnergySpace P) :
    Tendsto (fun Λ : ℝ => cutoffInteraction g Λ P u v) atTop (𝓝 (interaction g P u v)) := by
  simp only [cutoffInteraction_eq, interaction, LinearMap.smul_apply, smul_eq_mul]
  exact (Froehlich.Fiber.cutoffInteraction_tendsto (coupling g) P u v).const_mul _

theorem interaction_hermitian (g : ℝ) (P : Fock.Momentum) : (interaction g P).IsHermitian :=
  scale_hermitian g _ (Froehlich.Fiber.interaction_hermitian (coupling g) P)

theorem interaction_relative_bound (g : ℝ) (P : Fock.Momentum) (u : Froehlich.Fiber.EnergySpace P) :
    ‖interaction g P u u‖ ≤ (1 / 2 : ℝ) * (Froehlich.Fiber.freeForm P).diagonal u +
      Interaction.remainder (coupling g) * ‖Froehlich.Fiber.energyEmbedding P u‖ ^ 2 := by
  rw [interaction, scale_norm]
  exact Froehlich.Fiber.interaction_relative_bound (coupling g) P u

/-- The actual closed signed form, constructed by the relative form bound. -/
def form (g : ℝ) (P : Fock.Momentum) :
    MathPhys.CoerciveForm (Froehlich.Fiber.EnergySpace P) Fock.Space :=
  (Froehlich.Fiber.freeEnergyForm P).perturb (interaction g P) (interaction_hermitian g P)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (Interaction.remainder_nonneg (coupling g)) (interaction_relative_bound g P)

@[simp] theorem form_embedding (g : ℝ) (P : Fock.Momentum) :
    (form g P).embedding = Froehlich.Fiber.energyEmbedding P := rfl

@[simp] theorem form_apply (g : ℝ) (P : Fock.Momentum) (u v : Froehlich.Fiber.EnergySpace P) :
    (form g P).form u v = Froehlich.Fiber.freeForm P u v + interaction g P u v := rfl

@[simp] theorem form_shift (g : ℝ) (P : Fock.Momentum) :
    (form g P).shift = Interaction.remainder (coupling g) + 1 := rfl

theorem form_domain (g : ℝ) (P : Fock.Momentum) :
    (form g P).domain = (Froehlich.Fiber.freeEnergyForm P).toCoerciveForm.domain := rfl

end Froehlich.Signed.Fiber
