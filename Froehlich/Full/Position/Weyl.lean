module

public import Froehlich.DirectIntegral.Weyl
public import Froehlich.Decomposition.Free
public import MathPhys.QFT.ParticleField.WeylLLP
public import MathPhys.QFT.ParticleField.EnergyDomain

/-!
# The physical Weyl equivalence of full form domains

The already proved free-energy LLP unitary transports the integrated
fiber energy equivalence back to the independently defined physical
energy coordinates. Its embedding is the literal position-dependent
Weyl displacement `W(exp(-ik·x)f)`. Thus it preserves the entire physical
free form domain, including global particle-momentum integrability and
Fock-sector summability, with bounded inverse in the energy norm.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace Froehlich.Full.Position

variable (f : Fock.OneParticleSpace) (mf : Fin 3 → Fock.OneParticleSpace)
  (hf : ∀ j, (fun k => (k j : ℂ) * f k) =ᵐ[volume] mf j)

/-- The actual position-dependent Weyl unitary lifted to complete physical energy coordinates. -/
def weylEnergy : ParticleField.EnergySpace ≃L[ℂ] ParticleField.EnergySpace :=
  (Decomposition.energyLLP.toContinuousLinearEquiv.trans (DirectIntegral.weylEnergy f mf hf)).trans
    Decomposition.energyLLP.symm.toContinuousLinearEquiv

theorem energyLLP_weylEnergy (u : ParticleField.EnergySpace) :
    Decomposition.energyLLP (weylEnergy f mf hf u) = DirectIntegral.weylEnergy f mf hf (Decomposition.energyLLP u) := by
  change Decomposition.energyLLP (Decomposition.energyLLP.symm (DirectIntegral.weylEnergy f mf hf (Decomposition.energyLLP u))) = _
  exact Decomposition.energyLLP.apply_symm_apply _

/-- The constructed domain equivalence realizes the literal physical position Weyl action. -/
theorem weylEnergy_embedding (u : ParticleField.EnergySpace) :
    ParticleField.energyEmbedding (weylEnergy f mf hf u) =
      ParticleField.weyl f (ParticleField.energyEmbedding u) := by
  apply ParticleField.llp.injective
  rw [← Decomposition.energyLLP_embedding,energyLLP_weylEnergy,DirectIntegral.weylEnergy_embedding,
    Decomposition.energyLLP_embedding,ParticleField.llp_weyl]

theorem weylEnergy_symm_embedding (u : ParticleField.EnergySpace) :
    ParticleField.energyEmbedding ((weylEnergy f mf hf).symm u) =
      (ParticleField.weyl f).symm (ParticleField.energyEmbedding u) := by
  apply (ParticleField.weyl f).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  have h := weylEnergy_embedding f mf hf ((weylEnergy f mf hf).symm u)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.symm

theorem weylEnergy_norm_le (u : ParticleField.EnergySpace) :
    ‖weylEnergy f mf hf u‖ ≤ Fiber.weylEnergyBound f mf * ‖u‖ := by
  change ‖Decomposition.energyLLP.symm (DirectIntegral.weylEnergy f mf hf (Decomposition.energyLLP u))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact (DirectIntegral.weylEnergy_norm_le f mf hf _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

theorem weylEnergy_symm_norm_le (u : ParticleField.EnergySpace) :
    ‖(weylEnergy f mf hf).symm u‖ ≤ Fiber.weylEnergyBound f mf * ‖u‖ := by
  change ‖Decomposition.energyLLP.symm ((DirectIntegral.weylEnergy f mf hf).symm (Decomposition.energyLLP u))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact (DirectIntegral.weylEnergy_symm_norm_le f mf hf _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

include hf in
/-- Exact preservation of the independently defined physical free form domain. -/
theorem weyl_energyDomain :
    (ParticleField.weyl f) '' (ParticleField.energyDomain : Set ParticleField.Space) =
      (ParticleField.energyDomain : Set ParticleField.Space) := by
  ext u
  constructor
  · rintro ⟨_,⟨v,rfl⟩,rfl⟩
    exact ⟨weylEnergy f mf hf v,weylEnergy_embedding f mf hf v⟩
  · rintro ⟨v,rfl⟩
    refine ⟨ParticleField.energyEmbedding ((weylEnergy f mf hf).symm v),
      ⟨(weylEnergy f mf hf).symm v,rfl⟩,?_⟩
    rw [weylEnergy_symm_embedding,LinearIsometryEquiv.apply_symm_apply]
    rfl

end Froehlich.Full.Position
