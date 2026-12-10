module

public import MathPhys.QFT.ParticleField.EnergyInteraction
public import MathPhys.QFT.ParticleField.LLPMap
public import MathPhys.QFT.Fock.NumberTranslation

/-!
# Physical energy-domain fields under LLP

The position-dependent field actions are defined on the physical free
energy space. Their gauge phases cancel by the proved normalized Fock
covariance, and bounded-map naturality moves them through Fourier.
The transformed shifted-number coordinates still recover the transformed
physical vector under the reciprocal number embedding.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace ParticleField

/-- LLP commutes with the bounded reciprocal number weight. -/
theorem llp_numberEmbedding (u : Space) :
    llp (Fock.numberEmbedding.compLp u) = Fock.numberEmbedding.compLp (llp u) :=
  llp_map Fock.numberEmbedding (fun x v => (Fock.numberEmbedding_translation x v).symm) u

/-- The transformed number coordinates represent the transformed physical energy vector. -/
theorem llp_shiftedAction (u : EnergySpace) :
    Fock.numberEmbedding.compLp (llp (shiftedAction u)) = llp (energyEmbedding u) := by
  rw [← llp_numberEmbedding, numberEmbedding_shiftedAction]

/-- LLP removes the position phase from the actual physical creation action. -/
theorem llp_creationAction (f : Fock.OneParticleSpace) (u : EnergySpace) :
    llp (creationAction f u) =
      (Fock.numberEnergy.creationMap f).compLp (llp (shiftedAction u)) := by
  apply llp_operatorField (creationField f) (Fock.numberEnergy.creationMap f)
  exact Filter.Eventually.of_forall (fun x v => Fock.numberCreation_translation x f v)

/-- LLP removes the position phase from the actual physical annihilation action. -/
theorem llp_annihilationAction (f : Fock.OneParticleSpace) (u : EnergySpace) :
    llp (annihilationAction f u) =
      (Fock.numberEnergy.annihilationMap f).compLp (llp (shiftedAction u)) := by
  apply llp_operatorField (annihilationField f) (Fock.numberEnergy.annihilationMap f)
  exact Filter.Eventually.of_forall (fun x v => Fock.numberAnnihilation_translation x f v)

end ParticleField
