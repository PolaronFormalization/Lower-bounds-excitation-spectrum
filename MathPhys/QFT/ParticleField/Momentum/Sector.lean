module

public import MathPhys.QFT.ParticleField.Momentum.Shift

/-!
# Normalized momentum-sector field actions

Creation raises the boson sector with coefficient `√(n+1)` and
annihilation is its adjoint. These identities hold at almost every total
momentum after the literal joint shear. The integral pairings display the
one-particle coefficient and its normalization, including the scalar
vacuum. Together with `momentumShift_ae`, they specify the action in
electron momentum without any formal momentum-distribution operators.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace ParticleField.Momentum

theorem creation_shift_zero (f : Fock.OneParticleSpace) (u : EnergySpace) :
    ∀ᵐ P ∂volume, ParticleField.momentumShift (creation f u) P 0 = 0 := by
  filter_upwards [creation_shift_ae f u] with P hP
  rw [hP, Fock.creationOnRoot_zero]

/-- The exact sector creation action of the sheared physical input. -/
theorem creation_shift_succ (f : Fock.OneParticleSpace) (u : EnergySpace) :
    ∀ᵐ P ∂volume, ∀ n : ℕ,
      ParticleField.momentumShift (creation f u) P (n + 1) =
        Fock.creationSector f n (ParticleField.momentumShift (energyEmbedding u) P n) := by
  filter_upwards [creation_shift_ae f u, numberInput_ae u] with P hc hu
  intro n
  rw [hc, Fock.creationOnRoot_succ, hu]

/-- The exact sector annihilation action of the sheared physical input. -/
theorem annihilation_shift_apply (f : Fock.OneParticleSpace) (u : EnergySpace) :
    ∀ᵐ P ∂volume, ∀ n : ℕ,
      ParticleField.momentumShift (annihilation f u) P n =
        Fock.annihilationSector f n
          (ParticleField.momentumShift (energyEmbedding u) P (n + 1)) := by
  filter_upwards [annihilation_shift_ae f u, numberInput_ae u] with P ha hu
  intro n
  rw [ha, Fock.annihilationOnRoot_apply, hu]

/-- The normalized insertion pairing at almost every total momentum. -/
theorem creation_shift_pairing (f : Fock.OneParticleSpace) (u : EnergySpace) (n : ℕ) :
    ∀ᵐ P ∂volume, ∀ w : Fock.Sector (n + 1),
      ⟪ParticleField.momentumShift (creation f u) P (n + 1), w⟫_ℂ =
        (Real.sqrt (n + 1 : ℕ) : ℂ) * ∫ k,
          ⟪f (k 0) • Fock.sectorEmbedding n
              (ParticleField.momentumShift (energyEmbedding u) P n) (fun i => k i.succ),
            Fock.sectorEmbedding (n + 1) w k⟫_ℂ ∂Fock.sectorMeasure (n + 1) := by
  filter_upwards [creation_shift_succ f u] with P hP
  intro w
  rw [hP, Fock.creationSector_pairing_integral]

/-- The adjoint insertion pairing specifies annihilation with the same normalization. -/
theorem annihilation_shift_pairing (f : Fock.OneParticleSpace) (u : EnergySpace) (n : ℕ) :
    ∀ᵐ P ∂volume, ∀ w : Fock.Sector n,
      ⟪w, ParticleField.momentumShift (annihilation f u) P n⟫_ℂ =
        (Real.sqrt (n + 1 : ℕ) : ℂ) * ∫ k,
          ⟪f (k 0) • Fock.sectorEmbedding n w (fun i => k i.succ),
            Fock.sectorEmbedding (n + 1)
              (ParticleField.momentumShift (energyEmbedding u) P (n + 1)) k⟫_ℂ
              ∂Fock.sectorMeasure (n + 1) := by
  filter_upwards [annihilation_shift_apply f u] with P hP
  intro w
  rw [hP, ← Fock.creationSector_pairing, Fock.creationSector_pairing_integral]

end ParticleField.Momentum
