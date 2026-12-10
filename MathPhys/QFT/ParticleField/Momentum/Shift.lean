module

public import MathPhys.QFT.ParticleField.Momentum.Field
public import MathPhys.QFT.ParticleField.EnergyLLPField
public import MathPhys.QFT.ParticleField.MomentumShift

/-!
# Momentum fields under the joint momentum shear

The shear sends the electron momentum to total momentum, with the exact
joint-sector action `ψₙ(P-Σkᵢ,k)`. Under this change of variables, creation
and annihilation act by the ordinary Fock operators at each `P`.
The number-domain input represents the sheared physical vector almost
everywhere. The graph equivalences characterize the full L² output,
including global square integrability, and do not assume an operator
decomposition for an interacting Hamiltonian.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace ParticleField.Momentum

/-- Normalized shifted-number action in electron momentum. -/
def shiftedNumber : EnergySpace →L[ℂ] Space :=
  ParticleField.shiftedField.toL2.comp
    ParticleField.energyCoordinates.toLinearIsometry.toContinuousLinearMap

theorem fourier_shiftedAction (u : EnergySpace) :
    (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space) (ParticleField.shiftedAction u) = shiftedNumber u :=
  (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).apply_symm_apply _

/-- The literal momentum shear of the physical energy vector. -/
theorem shifted_embedding (u : EnergySpace) :
    ParticleField.momentumShift (energyEmbedding u) =
      ParticleField.llp (ParticleField.energyEmbedding u) := by
  rw [← fourier_embedding]
  change ParticleField.llp ((MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm ((MathPhys.L2.physicalFourier Fock.Momentum Fock.Space) (ParticleField.energyEmbedding u))) = _
  rw [(MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm_apply_apply]

theorem shifted_number (u : EnergySpace) :
    ParticleField.momentumShift (shiftedNumber u) =
      ParticleField.llp (ParticleField.shiftedAction u) := by
  rw [← fourier_shiftedAction]
  change ParticleField.llp ((MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm ((MathPhys.L2.physicalFourier Fock.Momentum Fock.Space) (ParticleField.shiftedAction u))) = _
  rw [(MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm_apply_apply]

/-- Canonical number-domain input in the total-momentum coordinates. -/
def numberInput (u : EnergySpace) (P : Fock.Momentum) : Fock.NumberRoot :=
  Fock.numberInput (ParticleField.momentumShift (shiftedNumber u) P)

/-- The domain input is the actual sheared physical vector. -/
theorem numberInput_ae (u : EnergySpace) :
    ∀ᵐ P ∂volume, (numberInput u P : Fock.Space) =
      ParticleField.momentumShift (energyEmbedding u) P := by
  have h := Fock.numberEmbedding.coeFn_compLp (ParticleField.llp (ParticleField.shiftedAction u))
  rw [ParticleField.llp_shiftedAction] at h
  filter_upwards [h] with P hP
  simpa only [numberInput, Fock.numberInput_coe, shifted_number, shifted_embedding] using hP.symm

/-- Creation becomes ordinary Fock creation after the explicit momentum shear. -/
theorem creation_shift (f : Fock.OneParticleSpace) (u : EnergySpace) :
    ParticleField.momentumShift (creation f u) =
      (Fock.numberEnergy.creationMap f).compLp
        (ParticleField.momentumShift (shiftedNumber u)) := by
  change ParticleField.llp ((MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm ((MathPhys.L2.physicalFourier Fock.Momentum Fock.Space) (ParticleField.creationAction f u))) = _
  rw [(MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm_apply_apply, shifted_number, ParticleField.llp_creationAction]

/-- Annihilation becomes ordinary Fock annihilation after the explicit momentum shear. -/
theorem annihilation_shift (f : Fock.OneParticleSpace) (u : EnergySpace) :
    ParticleField.momentumShift (annihilation f u) =
      (Fock.numberEnergy.annihilationMap f).compLp
        (ParticleField.momentumShift (shiftedNumber u)) := by
  change ParticleField.llp ((MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm ((MathPhys.L2.physicalFourier Fock.Momentum Fock.Space) (ParticleField.annihilationAction f u))) = _
  rw [(MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm_apply_apply, shifted_number, ParticleField.llp_annihilationAction]

theorem creation_shift_ae (f : Fock.OneParticleSpace) (u : EnergySpace) :
    ∀ᵐ P ∂volume, ParticleField.momentumShift (creation f u) P =
      Fock.creationOnRoot f (numberInput u P) := by
  rw [creation_shift]
  exact (Fock.numberEnergy.creationMap f).coeFn_compLp _

theorem annihilation_shift_ae (f : Fock.OneParticleSpace) (u : EnergySpace) :
    ∀ᵐ P ∂volume, ParticleField.momentumShift (annihilation f u) P =
      Fock.annihilationOnRoot f (numberInput u P) := by
  rw [annihilation_shift]
  exact (Fock.numberEnergy.annihilationMap f).coeFn_compLp _

theorem field_shift_ae (f : Fock.OneParticleSpace) (u : EnergySpace) :
    ∀ᵐ P ∂volume, ParticleField.momentumShift (field f u) P =
      Fock.field f (numberInput u P) := by
  rw [field_apply, map_add]
  filter_upwards [Lp.coeFn_add (ParticleField.momentumShift (creation f u))
    (ParticleField.momentumShift (annihilation f u)), creation_shift_ae f u,
    annihilation_shift_ae f u] with P hsum hc ha
  rw [hsum, Pi.add_apply, hc, ha, Fock.field_apply]

/-- A global L² vector is the field output exactly when its sheared values
are the ordinary Fock field outputs of the sheared physical input. -/
theorem field_eq_iff (f : Fock.OneParticleSpace) (u : EnergySpace) (v : Space) :
    field f u = v ↔ ∀ᵐ P ∂volume,
      (ParticleField.momentumShift (energyEmbedding u) P,
        ParticleField.momentumShift v P) ∈ (Fock.field f).graph := by
  have hgraph : ∀ᵐ P ∂volume,
      (ParticleField.momentumShift (energyEmbedding u) P,
        ParticleField.momentumShift (field f u) P) ∈ (Fock.field f).graph := by
    filter_upwards [field_shift_ae f u, numberInput_ae u] with P hf hu
    rw [hf, ← hu]
    exact (Fock.field f).mem_graph (numberInput u P)
  constructor
  · intro h
    simpa only [h] using hgraph
  · intro hv
    apply ParticleField.momentumShift.injective
    apply Lp.ext
    filter_upwards [hgraph, hv] with P hP hvP
    exact (Fock.field f).mem_graph_snd_inj hP hvP rfl

end ParticleField.Momentum
