module

public import Froehlich.Fiber.CutoffLimit
public import MathPhys.QFT.Fock.ParityField

/-!
# Parity on fiber energy and interaction forms

Parity preserves the complete fiber energy coordinates and their physical
embedding. It leaves the free form invariant and changes the sign of
every actual cutoff field. The same sign change holds for the singular
interaction by uniqueness of the ultraviolet form limit.
-/

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology NNReal

namespace Froehlich.Fiber

def parityEnergy (P : Fock.Momentum) : EnergySpace P ≃ₗᵢ[ℂ] EnergySpace P :=
  (energyCoordinates P).trans (Fock.parity.trans (energyCoordinates P).symm)

@[simp] theorem energyCoordinates_parity (P : Fock.Momentum) (u : EnergySpace P) :
    energyCoordinates P (parityEnergy P u) = Fock.parity (energyCoordinates P u) :=
  (energyCoordinates P).apply_symm_apply _

theorem energyEmbedding_parity (P : Fock.Momentum) (u : EnergySpace P) :
    energyEmbedding P (parityEnergy P u) = Fock.parity (energyEmbedding P u) := by
  apply lp.ext
  funext n
  rw [energyEmbedding_apply, energyCoordinates_parity, Fock.parity_apply,
    map_smul, Fock.parity_apply, energyEmbedding_apply]

theorem numberInput_parity (P : Fock.Momentum) (u : EnergySpace P) :
    numberInput P (parityEnergy P u) = Fock.parityRoot (numberInput P u) :=
  Subtype.ext (energyEmbedding_parity P u)

theorem freeForm_parity (P : Fock.Momentum) (u v : EnergySpace P) :
    freeForm P (parityEnergy P u) (parityEnergy P v) = freeForm P u v := by
  rw [freeForm_apply, freeForm_apply, (parityEnergy P).inner_map_map,
    energyEmbedding_parity, energyEmbedding_parity, Fock.parity.inner_map_map]

theorem cutoffInteraction_parity (α : ℝ≥0) (Λ : ℝ) (P : Fock.Momentum) (u v : EnergySpace P) :
    cutoffInteraction α Λ P (parityEnergy P u) (parityEnergy P v) =
      -cutoffInteraction α Λ P u v := by
  rw [cutoffInteraction_apply, cutoffInteraction_apply, energyEmbedding_parity, numberInput_parity]
  have h := Fock.parity_field (cutoffL2 α Λ) (numberInput P v)
  have he : Fock.field (cutoffL2 α Λ) (Fock.parityRoot (numberInput P v)) =
      -Fock.parity (Fock.field (cutoffL2 α Λ) (numberInput P v)) := by
    rw [h, neg_neg]
  rw [he, inner_neg_right, Fock.parity.inner_map_map]

theorem interaction_parity (α : ℝ≥0) (P : Fock.Momentum) (u v : EnergySpace P) :
    interaction α P (parityEnergy P u) (parityEnergy P v) = -interaction α P u v := by
  apply tendsto_nhds_unique (cutoffInteraction_tendsto α P (parityEnergy P u) (parityEnergy P v))
  simpa only [cutoffInteraction_parity] using (cutoffInteraction_tendsto α P u v).neg

end Froehlich.Fiber
