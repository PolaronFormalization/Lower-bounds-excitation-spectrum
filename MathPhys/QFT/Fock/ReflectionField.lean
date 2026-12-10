module

public import MathPhys.QFT.Fock.ReflectionNumber
public import MathPhys.QFT.Fock.Field

/-!
# Reflection covariance of creation and annihilation

Reflecting all momenta replaces a field coefficient `f(k)` by `f(-k)`.
The identity follows directly by change of variables in the actual
adjacent-sector creation pairing. It holds on the maximal creation and
annihilation domains and on the common number-root form domain.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace

namespace Fock

theorem creationSector_reflection_pairing (f : OneParticleSpace) (n : ℕ)
    (u : Sector n) (v : Sector (n + 1)) :
    ⟪creationSector (oneParticleReflection f) n (reflectionSector n u),
      reflectionSector (n + 1) v⟫_ℂ = ⟪creationSector f n u, v⟫_ℂ := by
  rw [creationSector_pairing_integral, creationSector_pairing_integral]
  congr 1
  have hf := (splitCoordinates_preserving n 0).quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Momentum))
      (ν := sectorMeasure n)).ae (oneParticleReflection_ae f))
  have hu := (splitCoordinates_preserving n 0).quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Momentum))
      (ν := sectorMeasure n)).ae (reflectionSector_ae n u))
  calc
    _ = ∫ k, ⟪f (-k 0) • sectorEmbedding n u (fun i => -k i.succ),
        sectorEmbedding (n + 1) v (fun i => -k i)⟫_ℂ ∂sectorMeasure (n + 1) := by
      apply integral_congr_ae
      filter_upwards [hf, hu, reflectionSector_ae (n + 1) v] with k hf hu hv
      simp only [splitCoordinates_apply, Fin.succAbove_zero] at hf hu
      rw [hf, hu, hv]
    _ = _ := (reflectConfiguration_preserving (n + 1)).integral_comp'
      (fun k => ⟪f (k 0) • sectorEmbedding n u (fun i => k i.succ),
        sectorEmbedding (n + 1) v k⟫_ℂ)

theorem reflectionSector_creation (f : OneParticleSpace) (n : ℕ) (u : Sector n) :
    reflectionSector (n + 1) (creationSector f n u) =
      creationSector (oneParticleReflection f) n (reflectionSector n u) := by
  apply ext_inner_right ℂ
  intro v
  have h := creationSector_reflection_pairing f n u (reflectionSector (n + 1) v)
  rw [reflectionSector_involution] at h
  rw [h]
  have hi := (reflectionSector (n + 1)).inner_map_map (creationSector f n u)
    (reflectionSector (n + 1) v)
  simpa only [reflectionSector_involution] using hi

theorem reflectionSector_annihilation (f : OneParticleSpace) (n : ℕ) (v : Sector (n + 1)) :
    reflectionSector n (annihilationSector f n v) =
      annihilationSector (oneParticleReflection f) n (reflectionSector (n + 1) v) := by
  apply ext_inner_left ℂ
  intro u
  have hi := (reflectionSector n).inner_map_map (reflectionSector n u) (annihilationSector f n v)
  rw [reflectionSector_involution] at hi
  rw [hi, ← creationSector_pairing, ← creationSector_pairing]
  have h := creationSector_reflection_pairing f n (reflectionSector n u) v
  simpa only [reflectionSector_involution] using h.symm

theorem reflection_mem_creation_iff (f : OneParticleSpace) (u : Space) :
    reflection u ∈ (creation (oneParticleReflection f)).domain ↔ u ∈ (creation f).domain := by
  rw [creation_domain_iff, creation_domain_iff]
  simp only [reflection_apply, ← reflectionSector_creation, LinearIsometryEquiv.norm_map]

theorem reflection_mem_annihilation_iff (f : OneParticleSpace) (u : Space) :
    reflection u ∈ (annihilation (oneParticleReflection f)).domain ↔ u ∈ (annihilation f).domain := by
  rw [annihilation_domain_iff, annihilation_domain_iff]
  simp only [reflection_apply, ← reflectionSector_annihilation, LinearIsometryEquiv.norm_map]

theorem reflection_creation_maximal (f : OneParticleSpace) (u : (creation f).domain) :
    creation (oneParticleReflection f)
      ⟨reflection (u : Space), (reflection_mem_creation_iff f _).mpr u.property⟩ =
        reflection (creation f u) := by
  apply lp.ext
  funext n
  cases n with
  | zero => simp only [creation_zero, reflection_apply, map_zero]
  | succ n =>
    simp only [creation_succ, reflection_apply]
    exact (reflectionSector_creation f n ((u : Space) n)).symm

theorem reflection_annihilation_maximal (f : OneParticleSpace) (u : (annihilation f).domain) :
    annihilation (oneParticleReflection f)
      ⟨reflection (u : Space), (reflection_mem_annihilation_iff f _).mpr u.property⟩ =
        reflection (annihilation f u) := by
  apply lp.ext
  funext n
  simp only [annihilation_apply, reflection_apply]
  exact (reflectionSector_annihilation f n ((u : Space) (n + 1))).symm

theorem reflection_creation (f : OneParticleSpace) (u : NumberRoot) :
    reflection (creationOnRoot f u) = creationOnRoot (oneParticleReflection f) (reflectionRoot u) := by
  apply lp.ext
  funext n
  cases n with
  | zero => simp only [reflection_apply, creationOnRoot_zero, map_zero]
  | succ n =>
    simp only [reflection_apply, creationOnRoot_succ, reflectionRoot_coe]
    exact reflectionSector_creation f n ((u : Space) n)

theorem reflection_annihilation (f : OneParticleSpace) (u : NumberRoot) :
    reflection (annihilationOnRoot f u) =
      annihilationOnRoot (oneParticleReflection f) (reflectionRoot u) := by
  apply lp.ext
  funext n
  simp only [reflection_apply, annihilationOnRoot_apply, reflectionRoot_coe]
  exact reflectionSector_annihilation f n ((u : Space) (n + 1))

theorem reflection_field (f : OneParticleSpace) (u : NumberRoot) :
    reflection (field f u) = field (oneParticleReflection f) (reflectionRoot u) := by
  rw [field_apply, field_apply, map_add, reflection_creation, reflection_annihilation]

theorem reflection_skewField (f : OneParticleSpace) (u : NumberRoot) :
    reflection (skewField f u) = skewField (oneParticleReflection f) (reflectionRoot u) := by
  rw [skewField_apply, skewField_apply, map_sub, reflection_creation, reflection_annihilation]

end Fock
