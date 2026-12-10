module

public import MathPhys.QFT.ParticleField.Energy

/-!
# The exact physical free form domain

The form domain consists precisely of position-space vectors whose
Fourier transform, multiplied in sector `n` by `√(1+‖p‖²+n)`, is a
single full L² vector. This includes both sector summability and particle
momentum integrability. The adjoint of the embedding has the same
reciprocal weight after the forward Fourier transform.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace ParticleField

def energyDomain : Submodule ℂ Space := energyEmbedding.range

theorem energyEmbedding_weighted_ae (u : EnergySpace) :
    ∀ᵐ p ∂volume, ∀ n : ℕ,
      (energyWeight p n : ℂ) •
        (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space (energyEmbedding u) p) n =
          energyCoordinates u p n := by
  filter_upwards [fourier_energyEmbedding_ae u] with p hp
  intro n
  rw [hp, reciprocalMap_apply, smul_smul]
  simp [reciprocalWeight, (energyWeight_pos p n).ne']

/-- Exact weighted domain, with one global square-integrable weighted output. -/
theorem energyDomain_iff (u : Space) :
    u ∈ energyDomain ↔ ∃ v : Space, ∀ᵐ p ∂volume, ∀ n : ℕ,
      (energyWeight p n : ℂ) •
        (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space u p) n = v p n := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨energyCoordinates x, energyEmbedding_weighted_ae x⟩
  · rintro ⟨v, hv⟩
    refine ⟨energyCoordinates.symm v, ?_⟩
    change energyEmbedding (energyCoordinates.symm v) = u
    apply (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).injective
    rw [fourier_energyEmbedding, energyCoordinates.apply_symm_apply]
    apply Lp.ext
    filter_upwards [reciprocalField.toL2_apply v, hv] with p hp hw
    rw [hp]
    apply lp.ext
    funext n
    change (reciprocalWeight p n : ℂ) • v p n =
      (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space u p) n
    rw [← hw n, smul_smul]
    simp [reciprocalWeight, (energyWeight_pos p n).ne']

/-- The embedding adjoint first takes Fourier transform, then the reciprocal weight. -/
theorem energyEmbedding_adjoint (f : Space) :
    energyCoordinates (energyEmbedding.adjoint f) =
      reciprocalField.toL2 (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space f) := by
  apply ext_inner_left ℂ
  intro v
  obtain ⟨u, rfl⟩ := energyCoordinates.surjective v
  rw [energyCoordinates.inner_map_map, ContinuousLinearMap.adjoint_inner_right]
  rw [← (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).inner_map_map,
    fourier_energyEmbedding]
  rw [← reciprocalField_adjoint, ContinuousLinearMap.adjoint_inner_left,
    reciprocalField_adjoint]

theorem energyEmbedding_adjoint_ae (f : Space) :
    energyCoordinates (energyEmbedding.adjoint f) =ᵐ[volume]
      fun p => reciprocalMap p (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space f p) := by
  rw [energyEmbedding_adjoint]
  exact reciprocalField.toL2_apply _

end ParticleField
