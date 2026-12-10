module

public import MathPhys.QFT.ParticleField.EnergyShifted
public import MathPhys.QFT.ParticleField.Field
public import MathPhys.QFT.Fock.SmearingContinuity

/-!
# Position-dependent fields on the physical energy domain

The coefficient `exp(-i k · x) f(k)` depends continuously on particle
position in one-particle L². Normalized creation and annihilation therefore
define bounded measurable operator fields. Applying them to the genuine
shifted-number coordinates gives the physical position-space actions.
Their almost-everywhere formulas use actual number-domain inputs, and
the annihilation estimate is controlled by the physical number action.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace ParticleField

def creationField (f : Fock.OneParticleSpace) :
    MathPhys.OperatorField (volume : Measure Fock.Momentum) Fock.Space Fock.Space where
  operator x := Fock.numberEnergy.creationMap (smearing f x)
  measurable := (Fock.numberEnergy.creationMap_coefficient_lipschitz.continuous.comp
    (smearing_continuous f)).stronglyMeasurable.aestronglyMeasurable
  bound := ‖f‖
  bound_nonneg := norm_nonneg _
  norm_le := Filter.Eventually.of_forall (fun x => by
    simpa only [smearing_norm] using Fock.numberEnergy.creationMap_coefficient_norm (smearing f x))

def annihilationField (f : Fock.OneParticleSpace) :
    MathPhys.OperatorField (volume : Measure Fock.Momentum) Fock.Space Fock.Space where
  operator x := Fock.numberEnergy.annihilationMap (smearing f x)
  measurable := (Fock.numberEnergy.annihilationMap_coefficient_lipschitz.continuous.comp
    (smearing_continuous f)).stronglyMeasurable.aestronglyMeasurable
  bound := ‖f‖
  bound_nonneg := norm_nonneg _
  norm_le := Filter.Eventually.of_forall (fun x => by
    simpa only [smearing_norm] using Fock.numberEnergy.annihilationMap_coefficient_norm (smearing f x))

/-- Physical creation with the position-dependent coefficient. -/
def creationAction (f : Fock.OneParticleSpace) : EnergySpace →L[ℂ] Space :=
  (creationField f).toL2.comp shiftedAction

/-- Physical annihilation with the position-dependent coefficient. -/
def annihilationAction (f : Fock.OneParticleSpace) : EnergySpace →L[ℂ] Space :=
  (annihilationField f).toL2.comp shiftedAction

theorem creationAction_ae (f : Fock.OneParticleSpace) (u : EnergySpace) :
    creationAction f u =ᵐ[volume]
      fun x => Fock.creationOnRoot (smearing f x) (numberInput u x) :=
  (creationField f).toL2_apply (shiftedAction u)

theorem annihilationAction_ae (f : Fock.OneParticleSpace) (u : EnergySpace) :
    annihilationAction f u =ᵐ[volume]
      fun x => Fock.annihilationOnRoot (smearing f x) (numberInput u x) :=
  (annihilationField f).toL2_apply (shiftedAction u)

theorem creationAction_norm_le (f : Fock.OneParticleSpace) (u : EnergySpace) :
    ‖creationAction f u‖ ≤ ‖f‖ * ‖shiftedAction u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [creationAction_ae f u] with x hx
  rw [hx]
  have h := Fock.creationOnRoot_norm_le (smearing f x) (numberInput u x)
  simpa only [smearing_norm, numberInput_shifted] using h

theorem annihilationAction_norm_le (f : Fock.OneParticleSpace) (u : EnergySpace) :
    ‖annihilationAction f u‖ ≤ ‖f‖ * ‖numberAction u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [annihilationAction_ae f u, numberInput_action_ae u] with x hx hn
  rw [hx]
  have h := Fock.annihilationOnRoot_norm_le (smearing f x) (numberInput u x)
  simpa only [smearing_norm, hn] using h

theorem creationAction_pairing (f : Fock.OneParticleSpace) (u v : EnergySpace) :
    ⟪creationAction f u, energyEmbedding v⟫_ℂ =
      ⟪energyEmbedding u, annihilationAction f v⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [creationAction_ae f u, annihilationAction_ae f v,
    numberInput_ae u, numberInput_ae v] with x hc ha hu hv
  rw [hc, ha, ← hu, ← hv]
  exact Fock.creationOnRoot_pairing (smearing f x) (numberInput u x) (numberInput v x)

end ParticleField
