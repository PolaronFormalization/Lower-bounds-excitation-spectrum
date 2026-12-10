module

public import MathPhys.Analysis.Measure.Conjugation
public import MathPhys.QFT.Fock.SectorRealization
public import MathPhys.QFT.Fock.Basic

/-!
# Scalar conjugation on bosonic Fock space

Complex conjugation acts on the actual sector wave functions, preserves
bosonic symmetry, and fixes the scalar vacuum representation. Its direct
sum is an antiunitary involution. This real structure does not change any
momentum coordinate and is independent of momentum reflection.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Fock

def oneParticleConjugation : OneParticleSpace ≃ₗᵢ⋆[ℂ] OneParticleSpace :=
  MathPhys.L2.conjugation volume

theorem oneParticleConjugation_ae (f : OneParticleSpace) :
    oneParticleConjugation f =ᵐ[volume] fun k => (starRingEnd ℂ) (f k) :=
  MathPhys.L2.conjugation_ae volume f

@[simp] theorem oneParticleConjugation_involution (f : OneParticleSpace) :
    oneParticleConjugation (oneParticleConjugation f) = f := MathPhys.L2.conjugation_involution volume f

def ambientConjugation (n : ℕ) : AmbientSector n ≃ₗᵢ⋆[ℂ] AmbientSector n :=
  MathPhys.L2.conjugation (sectorMeasure n)

theorem ambientConjugation_ae (n : ℕ) (u : AmbientSector n) :
    ambientConjugation n u =ᵐ[sectorMeasure n] fun k => (starRingEnd ℂ) (u k) :=
  MathPhys.L2.conjugation_ae _ u

theorem ambientConjugation_mem (n : ℕ) (u : AmbientSector n) (hu : u ∈ symmetricSector n) :
    ambientConjugation n u ∈ symmetricSector n := by
  apply (symmetricSector_mem_iff n _).mpr
  intro τ
  have hs := (symmetricSector_mem_iff n u).mp hu τ
  have ha := ambientConjugation_ae n u
  filter_upwards [ha, (permute_preserving n τ).quasiMeasurePreserving.ae ha, hs]
    with k hk ht hs
  simp only [permute_eq] at ht
  rw [ht, hk, hs]

def conjugationSectorMap (n : ℕ) : Sector n →ₗᵢ⋆[ℂ] Sector n where
  toLinearMap := (sectorRealization n).symm.toLinearMap.comp
    (((ambientConjugation n).toLinearMap.comp (sectorEmbedding n).toLinearMap).codRestrict
      (symmetricSector n).toSubmodule (fun u => ambientConjugation_mem n _ (sectorEmbedding_mem n u)))
  norm_map' u := by
    change ‖(sectorRealization n).symm ⟨ambientConjugation n (sectorEmbedding n u), _⟩‖ = ‖u‖
    rw [LinearIsometryEquiv.norm_map]
    change ‖ambientConjugation n (sectorEmbedding n u)‖ = ‖u‖
    rw [LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]

theorem conjugationSectorMap_embedding (n : ℕ) (u : Sector n) :
    sectorEmbedding n (conjugationSectorMap n u) = ambientConjugation n (sectorEmbedding n u) := by
  have h := (sectorRealization n).apply_symm_apply
    (⟨ambientConjugation n (sectorEmbedding n u), ambientConjugation_mem n _ (sectorEmbedding_mem n u)⟩ :
      symmetricSector n)
  exact congrArg (fun v : symmetricSector n => (v : AmbientSector n)) h

theorem conjugationSectorMap_involution (n : ℕ) (u : Sector n) :
    conjugationSectorMap n (conjugationSectorMap n u) = u := by
  apply (sectorEmbedding n).injective
  rw [conjugationSectorMap_embedding, conjugationSectorMap_embedding]
  exact MathPhys.L2.conjugation_involution _ _

/-- Actual conjugation on every bosonic sector, including the scalar vacuum. -/
def conjugationSector (n : ℕ) : Sector n ≃ₗᵢ⋆[ℂ] Sector n :=
  LinearIsometryEquiv.ofSurjective (conjugationSectorMap n)
    (fun u => ⟨conjugationSectorMap n u, conjugationSectorMap_involution n u⟩)

theorem conjugationSector_embedding (n : ℕ) (u : Sector n) :
    sectorEmbedding n (conjugationSector n u) = ambientConjugation n (sectorEmbedding n u) :=
  conjugationSectorMap_embedding n u

theorem conjugationSector_ae (n : ℕ) (u : Sector n) :
    sectorEmbedding n (conjugationSector n u) =ᵐ[sectorMeasure n]
      fun k => (starRingEnd ℂ) (sectorEmbedding n u k) := by
  rw [conjugationSector_embedding]
  exact ambientConjugation_ae n _

@[simp] theorem conjugationSector_involution (n : ℕ) (u : Sector n) :
    conjugationSector n (conjugationSector n u) = u := conjugationSectorMap_involution n u

theorem conjugationSector_inner (n : ℕ) (u v : Sector n) :
    ⟪conjugationSector n u, conjugationSector n v⟫_ℂ = (starRingEnd ℂ) ⟪u, v⟫_ℂ := by
  rw [← (sectorEmbedding n).inner_map_map (conjugationSector n u) (conjugationSector n v),
    conjugationSector_embedding, conjugationSector_embedding]
  change ⟪MathPhys.L2.conjugation _ (sectorEmbedding n u),
    MathPhys.L2.conjugation _ (sectorEmbedding n v)⟫_ℂ = _
  rw [MathPhys.L2.conjugation_inner, (sectorEmbedding n).inner_map_map]

def conjugationMap : Space →ₗ⋆[ℂ] Space where
  toFun u := ⟨fun n => conjugationSector n (u n),
    (lp.memℓp u).mono' (fun n => (LinearIsometryEquiv.norm_map _ _).le)⟩
  map_add' u v := by
    apply lp.ext
    funext n
    exact map_add (conjugationSector n) _ _
  map_smul' c u := by
    apply lp.ext
    funext n
    exact (conjugationSector n).map_smulₛₗ c (u n)

theorem conjugationMap_involution (u : Space) : conjugationMap (conjugationMap u) = u := by
  apply lp.ext
  funext n
  exact conjugationSector_involution n (u n)

/-- The canonical antiunitary real structure of bosonic Fock space. -/
def conjugation : Space ≃ₗᵢ⋆[ℂ] Space where
  toLinearEquiv := { conjugationMap with
    invFun := conjugationMap
    left_inv := conjugationMap_involution
    right_inv := conjugationMap_involution }
  norm_map' u := by
    apply le_antisymm <;> apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
    · intro n
      exact (LinearIsometryEquiv.norm_map (conjugationSector n) (u n)).le
    · intro n
      exact (LinearIsometryEquiv.norm_map (conjugationSector n) (u n)).ge

@[simp] theorem conjugation_apply (u : Space) (n : ℕ) :
    conjugation u n = conjugationSector n (u n) := rfl

@[simp] theorem conjugation_involution (u : Space) : conjugation (conjugation u) = u :=
  conjugationMap_involution u

theorem conjugation_inner (u v : Space) :
    ⟪conjugation u, conjugation v⟫_ℂ = (starRingEnd ℂ) ⟪u, v⟫_ℂ := by
  rw [inner_eq_tsum, inner_eq_tsum, Complex.conj_tsum]
  apply tsum_congr
  intro n
  exact conjugationSector_inner n (u n) (v n)

end Fock
