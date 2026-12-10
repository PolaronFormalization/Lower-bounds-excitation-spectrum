module

public import MathPhys.QFT.ParticleField.Momentum.Free
public import MathPhys.QFT.ParticleField.EnergyDomain

/-!
# The free momentum-space form domain

A physical electron-momentum vector is in the free energy domain exactly
when multiplication by `√(1 + ‖p‖² + n)` has a single full L² output.
The normalized coordinates are only a representation of that domain.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace ParticleField.Momentum

/-- The form domain as a submodule of the physical momentum space. -/
def energyDomain : Submodule ℂ Space := energyEmbedding.range

/-- Explicit weighted characterization, without a position-space variable. -/
theorem energyDomain_iff (u : Space) :
    u ∈ energyDomain ↔ ∃ v : Space, ∀ᵐ p ∂volume, ∀ n : ℕ,
      (ParticleField.energyWeight p n : ℂ) • u p n = v p n := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨ParticleField.energyCoordinates x, ?_⟩
    have h := ParticleField.energyEmbedding_weighted_ae x
    rw [fourier_embedding] at h
    exact h
  · intro h
    have hx : (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm u ∈ ParticleField.energyDomain := by
      apply (ParticleField.energyDomain_iff _).mpr
      simpa only [(MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).apply_symm_apply] using h
    obtain ⟨x, hx⟩ := hx
    refine ⟨x, ?_⟩
    calc
      energyEmbedding x = (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space) (ParticleField.energyEmbedding x) :=
        (fourier_embedding x).symm
      _ = (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space) ((MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm u) := congrArg (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space) hx
      _ = u := (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).apply_symm_apply u

/-- The diagonal of the free form contains exactly kinetic and number energy. -/
theorem freeForm_energy (u : EnergySpace) :
    freeForm.diagonal u =
      (∑ j : Fin 3, ‖(ParticleField.momentumField j).toL2
        (ParticleField.energyCoordinates u)‖ ^ 2) +
      ‖ParticleField.numberField.toL2 (ParticleField.energyCoordinates u)‖ ^ 2 := by
  rw [freeForm_eq_position, ParticleField.freeForm_physical_energy]
  simp_rw [ParticleField.momentumAction_norm, ParticleField.numberAction_norm]

end ParticleField.Momentum
