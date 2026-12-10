module

public import MathPhys.QFT.ParticleField.EnergyInteraction
public import MathPhys.QFT.Fock.ParityField
public import MathPhys.Analysis.Measure.UnitaryFamily

/-!
# Parity on the physical particle-field space

Phonon parity acts pointwise in particle position and in electron
momentum. It commutes with the physical Fourier transform and the free
energy embedding. Thus it preserves the complete physical form domain,
leaves the free form invariant, and reverses the actual physical field
form with its position-dependent coefficient.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace ParticleField

def parity : Space ≃ₗᵢ[ℂ] Space :=
  MathPhys.L2.unitaryFamily (fun _ : Fock.Momentum => Fock.parity) (fun _ => continuous_const)

theorem parity_ae (u : Space) : parity u =ᵐ[volume] fun x => Fock.parity (u x) :=
  MathPhys.L2.unitaryFamily_ae _ _ u

theorem parity_eq_compLp (u : Space) :
    parity u = Fock.parity.toLinearIsometry.toContinuousLinearMap.compLp u := by
  apply Lp.ext
  filter_upwards [parity_ae u,
    Fock.parity.toLinearIsometry.toContinuousLinearMap.coeFn_compLp u] with x hp hc
  exact hp.trans hc.symm

@[simp] theorem parity_parity (u : Space) : parity (parity u) = u := by
  apply Lp.ext
  filter_upwards [parity_ae (parity u), parity_ae u] with x hx hu
  rw [hx, hu, Fock.parity_parity]

@[simp] theorem parity_symm : parity.symm = parity := by
  apply LinearIsometryEquiv.ext
  intro u
  apply parity.injective
  rw [parity.apply_symm_apply, parity_parity]

theorem fourier_parity (u : Space) :
    MathPhys.L2.physicalFourier Fock.Momentum Fock.Space (parity u) =
      parity (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space u) := by
  rw [parity_eq_compLp, parity_eq_compLp]
  exact MathPhys.L2.physicalFourier_map Fock.parity.toLinearIsometry.toContinuousLinearMap u

theorem reciprocalMap_parity (p : Fock.Momentum) (u : Fock.Space) :
    reciprocalMap p (Fock.parity u) = Fock.parity (reciprocalMap p u) := by
  apply lp.ext
  funext n
  rw [reciprocalMap_apply, Fock.parity_apply, Fock.parity_apply, reciprocalMap_apply]
  exact smul_comm _ _ _

theorem reciprocalField_parity (u : Space) :
    reciprocalField.toL2 (parity u) = parity (reciprocalField.toL2 u) := by
  apply Lp.ext
  filter_upwards [reciprocalField.toL2_apply (parity u), parity_ae u,
    parity_ae (reciprocalField.toL2 u), reciprocalField.toL2_apply u] with p h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄]
  exact reciprocalMap_parity p (u p)

def parityEnergy : EnergySpace ≃ₗᵢ[ℂ] EnergySpace :=
  energyCoordinates.trans (parity.trans energyCoordinates.symm)

@[simp] theorem energyCoordinates_parity (u : EnergySpace) :
    energyCoordinates (parityEnergy u) = parity (energyCoordinates u) :=
  energyCoordinates.apply_symm_apply _

theorem energyEmbedding_parity (u : EnergySpace) :
    energyEmbedding (parityEnergy u) = parity (energyEmbedding u) := by
  apply (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).injective
  rw [fourier_energyEmbedding, fourier_parity, fourier_energyEmbedding,
    energyCoordinates_parity, reciprocalField_parity]

theorem freeForm_parity (u v : EnergySpace) :
    freeForm (parityEnergy u) (parityEnergy v) = freeForm u v := by
  rw [freeForm_apply, freeForm_apply, parityEnergy.inner_map_map,
    energyEmbedding_parity, energyEmbedding_parity, parity.inner_map_map]

theorem numberInput_parity_ae (u : EnergySpace) :
    ∀ᵐ x ∂volume, numberInput (parityEnergy u) x = Fock.parityRoot (numberInput u x) := by
  have h := numberInput_ae (parityEnergy u)
  rw [energyEmbedding_parity] at h
  filter_upwards [h, numberInput_ae u, parity_ae (energyEmbedding u)] with x hp hu hx
  apply Subtype.ext
  rw [hp, hx, Fock.parityRoot_coe, hu]

/-- The actual physical field, including its position phase, is odd under parity. -/
theorem fieldForm_parity (f : Fock.OneParticleSpace) (u v : EnergySpace) :
    fieldForm f (parityEnergy u) (parityEnergy v) = -fieldForm f u v := by
  rw [fieldForm_apply, fieldForm_apply, ← integral_neg, energyEmbedding_parity]
  apply integral_congr_ae
  filter_upwards [parity_ae (energyEmbedding u), numberInput_parity_ae v] with x hu hv
  rw [hu, hv]
  have h := Fock.parity_field (smearing f x) (numberInput v x)
  have he : Fock.field (smearing f x) (Fock.parityRoot (numberInput v x)) =
      -Fock.parity (Fock.field (smearing f x) (numberInput v x)) := by rw [h, neg_neg]
  rw [he, inner_neg_right, Fock.parity.inner_map_map]

end ParticleField
