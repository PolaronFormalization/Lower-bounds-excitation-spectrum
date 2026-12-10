module

public import Froehlich.Full.Position.Interaction
public import Froehlich.Decomposition.Free
public import Froehlich.DirectIntegral.Interaction
public import MathPhys.QFT.ParticleField.EnergyLLPField

/-!
# Identifying the physical and fiber cutoff interactions

The physical interaction was defined as a position-dependent field form.
The free-energy LLP unitary intertwines its embedding with the global
fiber embedding. Normalized field covariance and Fourier naturality then
identify its complete energy-domain pairing with the integrated ordinary
fiber field. No operator equality is built into either form definition.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace Froehlich.Decomposition

open Full.Position

/-- The transformed shifted-number coordinates give the actual fiber number-domain input. -/
theorem energyLLP_numberInput (u : ParticleField.EnergySpace) :
    ∀ᵐ P ∂volume,
      Fock.numberInput (ParticleField.llp (ParticleField.shiftedAction u) P) =
        (Fiber.kineticEnergy P).numberInput (energyLLP u P) := by
  have h := Fock.numberEmbedding.coeFn_compLp (ParticleField.llp (ParticleField.shiftedAction u))
  rw [ParticleField.llp_shiftedAction, ← energyLLP_embedding] at h
  filter_upwards [h, DirectIntegral.embedding_ae (energyLLP u)] with P hN hJ
  apply Subtype.ext
  change Fock.numberEmbedding (ParticleField.llp (ParticleField.shiftedAction u) P) =
    ((Fiber.kineticEnergy P).numberInput (energyLLP u P) : Fock.Space)
  exact (hN.symm.trans hJ).trans ((Fiber.kineticEnergy P).numberInput_coe _).symm

/-- The separately defined physical cutoff interaction equals the integrated fiber interaction. -/
theorem cutoffInteraction_llp (α : ℝ≥0) (Λ : ℝ) (u v : ParticleField.EnergySpace) :
    cutoffInteraction α Λ u v =
      DirectIntegral.cutoffInteraction α Λ (energyLLP u) (energyLLP v) := by
  rw [cutoffInteraction, ParticleField.fieldForm_pairing]
  rw [← ParticleField.llp.inner_map_map]
  rw [map_add, ParticleField.llp_creationAction, ParticleField.llp_annihilationAction,
    ← energyLLP_embedding]
  rw [MeasureTheory.L2.inner_def, DirectIntegral.cutoffInteraction_field_pairing]
  let w := ParticleField.llp (ParticleField.shiftedAction v)
  apply integral_congr_ae
  filter_upwards [DirectIntegral.embedding_ae (energyLLP u), energyLLP_numberInput v,
    (Fock.numberEnergy.creationMap (cutoffL2 α Λ)).coeFn_compLp w,
    (Fock.numberEnergy.annihilationMap (cutoffL2 α Λ)).coeFn_compLp w,
    Lp.coeFn_add ((Fock.numberEnergy.creationMap (cutoffL2 α Λ)).compLp w)
      ((Fock.numberEnergy.annihilationMap (cutoffL2 α Λ)).compLp w)]
    with P hJ hN hC hA hsum
  rw [hJ, hsum, Pi.add_apply, hC, hA]
  change ⟪Fiber.energyEmbedding P (energyLLP u P),
    Fock.creationOnRoot (cutoffL2 α Λ) (Fock.numberInput (w P)) +
      Fock.annihilationOnRoot (cutoffL2 α Λ) (Fock.numberInput (w P))⟫_ℂ = _
  rw [hN]
  rfl

end Froehlich.Decomposition
