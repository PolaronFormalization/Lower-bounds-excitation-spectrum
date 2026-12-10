module

public import Froehlich.FormFactor.Integrability
public import MathPhys.QFT.ParticleField.EnergyInteraction

/-!
# The physical full-space cutoff interaction

The interaction is defined directly on the independently constructed
physical free energy space. At particle position `x`, it uses the ordinary
field with coefficient `exp(-i k · x) 1_{‖k‖≤Λ} √α / ‖k‖`.
No fiber construction or LLP transformation enters this definition.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace Froehlich.Full.Position

/-- The full position-space interaction with ultraviolet cutoff. -/
def cutoffInteraction (α : ℝ≥0) (Λ : ℝ) : MathPhys.Form ParticleField.EnergySpace :=
  ParticleField.fieldForm (cutoffL2 α Λ)

theorem cutoffInteraction_hermitian (α : ℝ≥0) (Λ : ℝ) :
    (cutoffInteraction α Λ).IsHermitian :=
  ParticleField.fieldForm_hermitian (cutoffL2 α Λ)

/-- The defining physical integral, with actual number-domain inputs. -/
theorem cutoffInteraction_apply (α : ℝ≥0) (Λ : ℝ) (u v : ParticleField.EnergySpace) :
    cutoffInteraction α Λ u v = ∫ x,
      ⟪ParticleField.energyEmbedding u x,
        Fock.field (ParticleField.smearing (cutoffL2 α Λ) x)
          (ParticleField.numberInput v x)⟫_ℂ :=
  ParticleField.fieldForm_apply (cutoffL2 α Λ) u v

theorem cutoffInteraction_bound (α : ℝ≥0) (Λ : ℝ) (u v : ParticleField.EnergySpace) :
    ‖cutoffInteraction α Λ u v‖ ≤ 2 * ‖cutoffL2 α Λ‖ * ‖u‖ * ‖v‖ :=
  ParticleField.fieldForm_bound (cutoffL2 α Λ) u v

end Froehlich.Full.Position
