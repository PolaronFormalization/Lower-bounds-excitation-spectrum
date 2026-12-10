module

public import Froehlich.DirectIntegral.Gross.Transform

public import Froehlich.Full.Position.Weyl
public import Froehlich.Full.Position.Gross.Unitary
public import Froehlich.Fiber.Gross.Transform

/-!
# Gross transport of the entire physical form domain

The full dressing and its L² momentum moments specialize the proved
Weyl equivalences. The inverse Gross transform acts on complete physical
energy coordinates and corresponds under LLP to the integrated actual
fiber energy equivalences. Both the unitary and its inverse preserve
the entire independently defined physical free form domain.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Froehlich.Full.Position.Gross

/-- The inverse Gross transform on the independent physical energy coordinates. -/
def energyEquiv (α : ℝ≥0) (K : ℝ) (hK : 0 < K) :
    ParticleField.EnergySpace ≃L[ℂ] ParticleField.EnergySpace :=
  weylEnergy (Froehlich.Gross.coefficientL2 α K hK)
    (Froehlich.Gross.momentumCoefficient α K hK) (Froehlich.Gross.coefficient_momentum_ae α K hK)

/-- The entire energy equivalence respects the independently proved LLP energy transform. -/
theorem energyLLP_energyEquiv (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (u : ParticleField.EnergySpace) :
    Decomposition.energyLLP (energyEquiv α K hK u) = DirectIntegral.Gross.energyEquiv α K hK (Decomposition.energyLLP u) :=
  energyLLP_weylEnergy _ _ _ u

theorem energyEquiv_embedding (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (u : ParticleField.EnergySpace) :
    ParticleField.energyEmbedding (energyEquiv α K hK u) =
      (unitary α K hK).symm (ParticleField.energyEmbedding u) := by
  rw [unitary_symm]
  exact weylEnergy_embedding _ _ _ u

theorem energyEquiv_symm_embedding (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (u : ParticleField.EnergySpace) :
    ParticleField.energyEmbedding ((energyEquiv α K hK).symm u) =
      unitary α K hK (ParticleField.energyEmbedding u) := by
  rw [energyEquiv,weylEnergy_symm_embedding,ParticleField.weyl_symm]
  rfl

/-- The literal Gross unitary preserves the full physical free-form domain exactly. -/
theorem unitary_energyDomain (α : ℝ≥0) (K : ℝ) (hK : 0 < K) :
    (unitary α K hK) '' (ParticleField.energyDomain : Set ParticleField.Space) =
      (ParticleField.energyDomain : Set ParticleField.Space) :=
  weyl_energyDomain (-Froehlich.Gross.coefficientL2 α K hK)
    (fun j => -Froehlich.Gross.momentumCoefficient α K hK j)
    (fun j => Fock.realProduct_neg (fun k => k j) _ _ (Froehlich.Gross.coefficient_momentum_ae α K hK j))

end Froehlich.Full.Position.Gross
