module

public import Froehlich.Coupling.Sign
public import Froehlich.Coupling.FullParity
public import MathPhys.QFT.ParticleField.Momentum.Scaling

/-!
# Full momentum forms with signed coupling

The full signed cutoff form pairs the actual momentum field with
coefficient `g/‖k‖`. Real scaling identifies its ultraviolet
limit with the signed canonical interaction. The same relative bound
then constructs the closed total form on the independent momentum free
energy domain, before any parity equivalence is proved.
-/

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace Froehlich.Signed.Full

def cutoffInteraction (g Λ : ℝ) : MathPhys.Form ParticleField.EnergySpace :=
  ParticleField.Momentum.fieldForm (Signed.cutoffL2 g Λ)

theorem cutoffInteraction_eq (g Λ : ℝ) :
    cutoffInteraction g Λ = (couplingSign g : ℂ) • Froehlich.Full.cutoffInteraction (coupling g) Λ :=
  ParticleField.Momentum.fieldForm_real_smul (couplingSign g) _

/-- The signed momentum interaction, with its actual cutoff limit below. -/
def interaction (g : ℝ) : MathPhys.Form ParticleField.EnergySpace :=
  (couplingSign g : ℂ) • Froehlich.Full.interaction (coupling g)

theorem cutoffInteraction_tendsto (g : ℝ) (u v : ParticleField.EnergySpace) :
    Tendsto (fun Λ : ℝ => cutoffInteraction g Λ u v) atTop (𝓝 (interaction g u v)) := by
  simp only [cutoffInteraction_eq, interaction, LinearMap.smul_apply, smul_eq_mul]
  exact (Froehlich.Full.cutoffInteraction_tendsto (coupling g) u v).const_mul _

theorem interaction_hermitian (g : ℝ) : (interaction g).IsHermitian :=
  scale_hermitian g _ (Froehlich.Full.interaction_hermitian (coupling g))

theorem interaction_relative_bound (g : ℝ) (u : ParticleField.EnergySpace) :
    ‖interaction g u u‖ ≤ (1 / 2 : ℝ) * ParticleField.Momentum.freeForm.diagonal u +
      Interaction.remainder (coupling g) * ‖ParticleField.Momentum.energyEmbedding u‖ ^ 2 := by
  rw [interaction, scale_norm]
  exact Froehlich.Full.interaction_relative_bound (coupling g) u

def form (g : ℝ) : MathPhys.CoerciveForm ParticleField.EnergySpace ParticleField.Space :=
  ParticleField.Momentum.freeEnergyForm.perturb (interaction g) (interaction_hermitian g)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (Interaction.remainder_nonneg (coupling g)) (interaction_relative_bound g)

@[simp] theorem form_embedding (g : ℝ) : (form g).embedding = ParticleField.Momentum.energyEmbedding := rfl

@[simp] theorem form_apply (g : ℝ) (u v : ParticleField.EnergySpace) :
    (form g).form u v = ParticleField.Momentum.freeForm u v + interaction g u v := rfl

@[simp] theorem form_shift (g : ℝ) : (form g).shift = Interaction.remainder (coupling g) + 1 := rfl

theorem form_domain (g : ℝ) :
    (form g).domain = ParticleField.Momentum.freeEnergyForm.toCoerciveForm.domain := rfl

end Froehlich.Signed.Full
