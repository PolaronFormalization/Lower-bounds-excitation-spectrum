module

public import Froehlich.Full.Form
public import MathPhys.QFT.ParticleField.Momentum.Parity

/-!
# Parity of the momentum ultraviolet limit

The independently defined full momentum-space cutoff field is odd under
phonon parity. Uniqueness of its ultraviolet limit gives the same identity
for the singular momentum interaction. No full/fiber decomposition is
used to identify this sign transformation.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology NNReal

namespace Froehlich.Full

theorem cutoffInteraction_parity (α : ℝ≥0) (Λ : ℝ) (u v : ParticleField.EnergySpace) :
    cutoffInteraction α Λ (ParticleField.parityEnergy u) (ParticleField.parityEnergy v) =
      -cutoffInteraction α Λ u v :=
  ParticleField.Momentum.fieldForm_parity (cutoffL2 α Λ) u v

theorem interaction_parity (α : ℝ≥0) (u v : ParticleField.EnergySpace) :
    interaction α (ParticleField.parityEnergy u) (ParticleField.parityEnergy v) =
      -interaction α u v := by
  apply tendsto_nhds_unique
    (cutoffInteraction_tendsto α (ParticleField.parityEnergy u) (ParticleField.parityEnergy v))
  simpa only [cutoffInteraction_parity] using (cutoffInteraction_tendsto α u v).neg

end Froehlich.Full
