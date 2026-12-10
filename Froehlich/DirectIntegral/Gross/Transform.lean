module

public import Froehlich.DirectIntegral.Weyl
public import Froehlich.Fiber.Gross.Transform

/-!
# Gross transport of integrated energy coordinates

The actual fiber Gross equivalences form a bounded invertible map of the
complete total-momentum energy space.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Froehlich.DirectIntegral.Gross

/-- The inverse Gross transform on the integrated fiber energy coordinates. -/
def energyEquiv (α : ℝ≥0) (K : ℝ) (hK : 0 < K) : ParticleField.Space ≃L[ℂ] ParticleField.Space :=
  DirectIntegral.weylEnergy (Froehlich.Gross.coefficientL2 α K hK)
    (Froehlich.Gross.momentumCoefficient α K hK) (Froehlich.Gross.coefficient_momentum_ae α K hK)

theorem energyEquiv_ae (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (u : ParticleField.Space) :
    energyEquiv α K hK u =ᵐ[volume] fun P =>
      Fiber.energyCoordinates P (Fiber.Gross.energyEquiv α K hK P ((Fiber.energyCoordinates P).symm (u P))) := by
  have h := DirectIntegral.weylEnergy_ae (Froehlich.Gross.coefficientL2 α K hK)
    (Froehlich.Gross.momentumCoefficient α K hK) (Froehlich.Gross.coefficient_momentum_ae α K hK) u
  filter_upwards [h] with P hP
  exact hP.trans (Fiber.weylEnergyMap_apply P (Froehlich.Gross.coefficientL2 α K hK)
    (Froehlich.Gross.momentumCoefficient α K hK) (Froehlich.Gross.coefficient_momentum_ae α K hK) (u P))

end Froehlich.DirectIntegral.Gross
