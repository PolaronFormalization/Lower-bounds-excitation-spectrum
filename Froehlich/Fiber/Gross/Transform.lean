module

public import Froehlich.Fiber.Weyl
public import Froehlich.Fiber.Gross.Unitary
public import Froehlich.Gross.Centering

/-!
# Gross displacement of the complete fiber energy space

The actual even dressing coefficient has three L² first moments and zero
mean momentum. The general Weyl energy equivalence therefore specializes
to the Gross displacement, with no scalar momentum term. Its physical
embedding is the inverse Gross unitary.
-/

@[expose] public section

noncomputable section

open scoped NNReal

namespace Froehlich.Fiber.Gross

/-- The inverse Gross transform on complete fiber energy coordinates. -/
def energyEquiv (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (P : Fock.Momentum) :
    EnergySpace P ≃L[ℂ] EnergySpace P :=
  weylEnergy P (Froehlich.Gross.coefficientL2 α K hK)
    (Froehlich.Gross.momentumCoefficient α K hK) (Froehlich.Gross.coefficient_momentum_ae α K hK)

theorem energyEquiv_embedding (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (P : Fock.Momentum)
    (u : EnergySpace P) : energyEmbedding P (energyEquiv α K hK P u) =
      Fock.weyl (Froehlich.Gross.coefficientL2 α K hK) (energyEmbedding P u) :=
  weylEnergy_embedding _ _ _ _ u

theorem energyEquiv_symm_embedding (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (P : Fock.Momentum)
    (u : EnergySpace P) : energyEmbedding P ((energyEquiv α K hK P).symm u) =
      unitary α K hK (energyEmbedding P u) := by
  rw [energyEquiv, weylEnergy_symm_embedding, Fock.weyl_symm]
  rfl

theorem energyEquiv_kinetic (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (P : Fock.Momentum)
    (j : Fin 3) (u : EnergySpace P) :
    kinetic P j (energyEquiv α K hK P u) =
      Fock.weyl (Froehlich.Gross.coefficientL2 α K hK)
        (kinetic P j u + Fock.field (Froehlich.Gross.momentumCoefficient α K hK j) (numberInput P u)) :=
  weylEnergy_kinetic_of_centered _ _ _ _ (Froehlich.Gross.coefficient_momentum_inner α K hK) j u

end Froehlich.Fiber.Gross
