module

public import Froehlich.Fiber.CutoffLimit
public import Froehlich.FormFactor.Conjugation
public import MathPhys.QFT.Fock.ConjugationField

/-!
# The real structure of the physical fiber forms

Scalar conjugation preserves the complete free energy domain at each
fixed total momentum. The physical embedding commutes with conjugation,
and the free, cutoff, and ultraviolet-limit forms conjugate their values.
Unlike momentum reflection, this symmetry keeps the momentum parameter
unchanged.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace Topology NNReal

namespace Froehlich.Fiber

theorem sectorEnergyEmbedding_conjugation (P : Fock.Momentum) (n : ℕ) (u : Fock.Sector n) :
    sectorEnergyEmbedding P n (Fock.conjugationSector n u) =
      Fock.conjugationSector n (sectorEnergyEmbedding P n u) := by
  apply (Fock.sectorEmbedding n).injective
  apply Lp.ext
  filter_upwards [sectorEnergyEmbedding_ae P n (Fock.conjugationSector n u),
    Fock.conjugationSector_ae n u, Fock.conjugationSector_ae n (sectorEnergyEmbedding P n u),
    sectorEnergyEmbedding_ae P n u] with k he hu hc hj
  rw [← he, hu, hc, ← hj]
  simp only [reciprocalWeight, smul_eq_mul, map_mul, Complex.conj_ofReal]

/-- The actual antiunitary involution on complete energy coordinates at fixed momentum. -/
def conjugationEnergy (P : Fock.Momentum) : EnergySpace P ≃ₗᵢ⋆[ℂ] EnergySpace P :=
  (energyCoordinates P).trans (Fock.conjugation.trans (energyCoordinates P).symm)

theorem energyCoordinates_conjugation (P : Fock.Momentum) (u : EnergySpace P) :
    energyCoordinates P (conjugationEnergy P u) = Fock.conjugation (energyCoordinates P u) :=
  (energyCoordinates P).apply_symm_apply _

@[simp] theorem conjugationEnergy_involution (P : Fock.Momentum) (u : EnergySpace P) :
    conjugationEnergy P (conjugationEnergy P u) = u := by
  apply (energyCoordinates P).injective
  rw [energyCoordinates_conjugation, energyCoordinates_conjugation, Fock.conjugation_involution]

theorem conjugationEnergy_inner (P : Fock.Momentum) (u v : EnergySpace P) :
    ⟪conjugationEnergy P u, conjugationEnergy P v⟫_ℂ = (starRingEnd ℂ) ⟪u, v⟫_ℂ := by
  rw [← (energyCoordinates P).inner_map_map (conjugationEnergy P u) (conjugationEnergy P v),
    energyCoordinates_conjugation, energyCoordinates_conjugation,
    Fock.conjugation_inner, (energyCoordinates P).inner_map_map]

theorem energyEmbedding_conjugation (P : Fock.Momentum) (u : EnergySpace P) :
    energyEmbedding P (conjugationEnergy P u) = Fock.conjugation (energyEmbedding P u) := by
  apply lp.ext
  funext n
  rw [energyEmbedding_apply, energyCoordinates_conjugation, Fock.conjugation_apply,
    Fock.conjugation_apply, energyEmbedding_apply]
  exact sectorEnergyEmbedding_conjugation P n (energyCoordinates P u n)

theorem numberInput_conjugation (P : Fock.Momentum) (u : EnergySpace P) :
    numberInput P (conjugationEnergy P u) = Fock.conjugationRoot (numberInput P u) :=
  Subtype.ext (energyEmbedding_conjugation P u)

theorem freeForm_conjugation (P : Fock.Momentum) (u v : EnergySpace P) :
    freeForm P (conjugationEnergy P u) (conjugationEnergy P v) =
      (starRingEnd ℂ) (freeForm P u v) := by
  rw [freeForm_apply, freeForm_apply, conjugationEnergy_inner,
    energyEmbedding_conjugation, energyEmbedding_conjugation, Fock.conjugation_inner, map_sub]

theorem cutoffInteraction_conjugation (α : ℝ≥0) (Λ : ℝ) (P : Fock.Momentum) (u v : EnergySpace P) :
    cutoffInteraction α Λ P (conjugationEnergy P u) (conjugationEnergy P v) =
      (starRingEnd ℂ) (cutoffInteraction α Λ P u v) := by
  rw [cutoffInteraction_apply, cutoffInteraction_apply, energyEmbedding_conjugation,
    numberInput_conjugation]
  have h := Fock.conjugation_field (cutoffL2 α Λ) (numberInput P v)
  rw [cutoffL2_conjugation] at h
  rw [← h, Fock.conjugation_inner]

theorem interaction_conjugation (α : ℝ≥0) (P : Fock.Momentum) (u v : EnergySpace P) :
    interaction α P (conjugationEnergy P u) (conjugationEnergy P v) =
      (starRingEnd ℂ) (interaction α P u v) := by
  apply tendsto_nhds_unique
    (cutoffInteraction_tendsto α P (conjugationEnergy P u) (conjugationEnergy P v))
  have h := Complex.continuous_conj.continuousAt.tendsto.comp (cutoffInteraction_tendsto α P u v)
  simpa only [cutoffInteraction_conjugation, Function.comp_def] using h

theorem form_conjugation (α : ℝ≥0) (P : Fock.Momentum) (u v : EnergySpace P) :
    (form α P).form (conjugationEnergy P u) (conjugationEnergy P v) =
      (starRingEnd ℂ) ((form α P).form u v) := by
  rw [form_apply, form_apply, freeForm_conjugation, interaction_conjugation, map_add]

end Froehlich.Fiber
