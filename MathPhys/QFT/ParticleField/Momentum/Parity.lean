module

public import MathPhys.QFT.ParticleField.Momentum.Field
public import MathPhys.QFT.ParticleField.Parity

/-!
# Phonon parity in electron momentum

Phonon parity preserves the free momentum form domain and its energy.
It reverses the interaction field while commuting with the physical
Fourier transform. These identities preserve the exact energy embedding
and support changes between signed coupling conventions.
-/

@[expose] public section

noncomputable section

namespace ParticleField.Momentum

theorem energyEmbedding_parity (u : EnergySpace) :
    energyEmbedding (ParticleField.parityEnergy u) =
      ParticleField.parity (energyEmbedding u) := by
  rw [← fourier_embedding, ParticleField.energyEmbedding_parity,
    ParticleField.fourier_parity, fourier_embedding]

theorem freeForm_parity (u v : EnergySpace) :
    freeForm (ParticleField.parityEnergy u) (ParticleField.parityEnergy v) = freeForm u v := by
  rw [freeForm_eq_position]
  exact ParticleField.freeForm_parity u v

theorem fieldForm_parity (f : Fock.OneParticleSpace) (u v : EnergySpace) :
    fieldForm f (ParticleField.parityEnergy u) (ParticleField.parityEnergy v) =
      -fieldForm f u v := by
  rw [fieldForm_eq_position]
  exact ParticleField.fieldForm_parity f u v

end ParticleField.Momentum
