module

public import Froehlich.Fiber.CutoffLimit
public import Froehlich.FormFactor.Reflection
public import MathPhys.QFT.Fock.ReflectionField

/-!
# Momentum reflection of the physical fiber forms

Simultaneous boson-momentum reflection carries the complete fiber energy
space at `P` isometrically onto the one at `-P`. It intertwines the actual
physical embeddings and preserves the free and cutoff forms. Passing to
the ultraviolet limit proves the same identity for the singular form.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace Topology NNReal

namespace Froehlich.Fiber

theorem freeSymbol_reflection (P : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) :
    freeSymbol (-P) n k = freeSymbol P n (fun i => -k i) := by
  have hs : Fock.sectorMomentum n (fun i => -k i) = -Fock.sectorMomentum n k := by
    simp only [Fock.sectorMomentum, Finset.sum_neg_distrib]
  have he : -Fock.sectorMomentum n k - P = -(Fock.sectorMomentum n k - (-P)) := by abel
  simp only [freeSymbol, hs, he, norm_neg]

theorem energyWeight_reflection (P : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) :
    energyWeight (-P) n k = energyWeight P n (fun i => -k i) := by
  simp only [energyWeight, freeSymbol_reflection]

theorem sectorEnergyEmbedding_reflection (P : Fock.Momentum) (n : ℕ) (u : Fock.Sector n) :
    sectorEnergyEmbedding (-P) n (Fock.reflectionSector n u) =
      Fock.reflectionSector n (sectorEnergyEmbedding P n u) := by
  apply (Fock.sectorEmbedding n).injective
  apply Lp.ext
  filter_upwards [sectorEnergyEmbedding_ae (-P) n (Fock.reflectionSector n u),
    Fock.reflectionSector_ae n u, Fock.reflectionSector_ae n (sectorEnergyEmbedding P n u),
    (Fock.reflectConfiguration_preserving n).quasiMeasurePreserving.ae
      (sectorEnergyEmbedding_ae P n u)] with k he hu hr hn
  change reciprocalWeight P n (fun i => -k i) •
    Fock.sectorEmbedding n u (fun i => -k i) =
      Fock.sectorEmbedding n (sectorEnergyEmbedding P n u) (fun i => -k i) at hn
  rw [← he, hu, hr, ← hn]
  simp only [reciprocalWeight, energyWeight_reflection]

/-- Isometric reflection of complete energy coordinates from momentum `P` to `-P`. -/
def reflectionEnergy (P : Fock.Momentum) : EnergySpace P ≃ₗᵢ[ℂ] EnergySpace (-P) :=
  (energyCoordinates P).trans (Fock.reflection.trans (energyCoordinates (-P)).symm)

theorem energyCoordinates_reflection (P : Fock.Momentum) (u : EnergySpace P) :
    energyCoordinates (-P) (reflectionEnergy P u) = Fock.reflection (energyCoordinates P u) :=
  (energyCoordinates (-P)).apply_symm_apply _

theorem energyEmbedding_reflection (P : Fock.Momentum) (u : EnergySpace P) :
    energyEmbedding (-P) (reflectionEnergy P u) = Fock.reflection (energyEmbedding P u) := by
  apply lp.ext
  funext n
  rw [energyEmbedding_apply, energyCoordinates_reflection, Fock.reflection_apply,
    Fock.reflection_apply, energyEmbedding_apply]
  exact sectorEnergyEmbedding_reflection P n (energyCoordinates P u n)

theorem numberInput_reflection (P : Fock.Momentum) (u : EnergySpace P) :
    numberInput (-P) (reflectionEnergy P u) = Fock.reflectionRoot (numberInput P u) :=
  Subtype.ext (energyEmbedding_reflection P u)

theorem freeForm_reflection (P : Fock.Momentum) (u v : EnergySpace P) :
    freeForm (-P) (reflectionEnergy P u) (reflectionEnergy P v) = freeForm P u v := by
  rw [freeForm_apply, freeForm_apply, (reflectionEnergy P).inner_map_map,
    energyEmbedding_reflection, energyEmbedding_reflection, Fock.reflection.inner_map_map]

theorem cutoffInteraction_reflection (α : ℝ≥0) (Λ : ℝ) (P : Fock.Momentum) (u v : EnergySpace P) :
    cutoffInteraction α Λ (-P) (reflectionEnergy P u) (reflectionEnergy P v) =
      cutoffInteraction α Λ P u v := by
  rw [cutoffInteraction_apply, cutoffInteraction_apply, energyEmbedding_reflection,
    numberInput_reflection]
  have h := Fock.reflection_field (cutoffL2 α Λ) (numberInput P v)
  rw [cutoffL2_reflection] at h
  rw [← h, Fock.reflection.inner_map_map]

theorem interaction_reflection (α : ℝ≥0) (P : Fock.Momentum) (u v : EnergySpace P) :
    interaction α (-P) (reflectionEnergy P u) (reflectionEnergy P v) = interaction α P u v := by
  apply tendsto_nhds_unique
    (cutoffInteraction_tendsto α (-P) (reflectionEnergy P u) (reflectionEnergy P v))
  simpa only [cutoffInteraction_reflection] using cutoffInteraction_tendsto α P u v

theorem form_reflection (α : ℝ≥0) (P : Fock.Momentum) (u v : EnergySpace P) :
    (form α (-P)).form (reflectionEnergy P u) (reflectionEnergy P v) = (form α P).form u v := by
  rw [form_apply, form_apply, freeForm_reflection, interaction_reflection]

end Froehlich.Fiber
