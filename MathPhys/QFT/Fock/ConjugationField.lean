module

public import MathPhys.QFT.Fock.ConjugationNumber
public import MathPhys.QFT.Fock.Field

/-!
# Conjugation covariance of the actual fields

Scalar conjugation replaces every creation or annihilation coefficient
by its complex conjugate. The adjacent-sector integral pairing proves
the identity, including exact maximal domains and the common number-root
domain. Real coefficients therefore define fields commuting with this
canonical real structure.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace

namespace Fock

theorem creationSector_conjugation_pairing (f : OneParticleSpace) (n : ℕ)
    (u : Sector n) (v : Sector (n + 1)) :
    ⟪creationSector (oneParticleConjugation f) n (conjugationSector n u),
      conjugationSector (n + 1) v⟫_ℂ = (starRingEnd ℂ) ⟪creationSector f n u, v⟫_ℂ := by
  rw [creationSector_pairing_integral, creationSector_pairing_integral,
    map_mul, Complex.conj_ofReal, ← integral_conj]
  congr 1
  have hf := (splitCoordinates_preserving n 0).quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Momentum))
      (ν := sectorMeasure n)).ae (oneParticleConjugation_ae f))
  have hu := (splitCoordinates_preserving n 0).quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Momentum))
      (ν := sectorMeasure n)).ae (conjugationSector_ae n u))
  apply integral_congr_ae
  filter_upwards [hf, hu, conjugationSector_ae (n + 1) v] with k hf hu hv
  simp only [splitCoordinates_apply, Fin.succAbove_zero] at hf hu
  rw [hf, hu, hv]
  simp only [smul_eq_mul, RCLike.inner_apply, map_mul, starRingEnd_self_apply]

theorem conjugationSector_creation (f : OneParticleSpace) (n : ℕ) (u : Sector n) :
    conjugationSector (n + 1) (creationSector f n u) =
      creationSector (oneParticleConjugation f) n (conjugationSector n u) := by
  apply ext_inner_right ℂ
  intro v
  have h := creationSector_conjugation_pairing f n u (conjugationSector (n + 1) v)
  rw [conjugationSector_involution] at h
  rw [h]
  have hi := conjugationSector_inner (n + 1) (creationSector f n u)
    (conjugationSector (n + 1) v)
  simpa only [conjugationSector_involution] using hi

theorem conjugationSector_annihilation (f : OneParticleSpace) (n : ℕ) (v : Sector (n + 1)) :
    conjugationSector n (annihilationSector f n v) =
      annihilationSector (oneParticleConjugation f) n (conjugationSector (n + 1) v) := by
  apply ext_inner_left ℂ
  intro u
  have hi := conjugationSector_inner n (conjugationSector n u) (annihilationSector f n v)
  rw [conjugationSector_involution] at hi
  rw [hi, ← creationSector_pairing, ← creationSector_pairing]
  have h := creationSector_conjugation_pairing f n (conjugationSector n u) v
  simpa only [conjugationSector_involution] using h.symm

theorem conjugation_mem_creation_iff (f : OneParticleSpace) (u : Space) :
    conjugation u ∈ (creation (oneParticleConjugation f)).domain ↔ u ∈ (creation f).domain := by
  rw [creation_domain_iff, creation_domain_iff]
  simp only [conjugation_apply, ← conjugationSector_creation, LinearIsometryEquiv.norm_map]

theorem conjugation_mem_annihilation_iff (f : OneParticleSpace) (u : Space) :
    conjugation u ∈ (annihilation (oneParticleConjugation f)).domain ↔ u ∈ (annihilation f).domain := by
  rw [annihilation_domain_iff, annihilation_domain_iff]
  simp only [conjugation_apply, ← conjugationSector_annihilation, LinearIsometryEquiv.norm_map]

theorem conjugation_creation_maximal (f : OneParticleSpace) (u : (creation f).domain) :
    creation (oneParticleConjugation f)
      ⟨conjugation (u : Space), (conjugation_mem_creation_iff f _).mpr u.property⟩ =
        conjugation (creation f u) := by
  apply lp.ext
  funext n
  cases n with
  | zero => simp only [creation_zero, conjugation_apply, map_zero]
  | succ n =>
    simp only [creation_succ, conjugation_apply]
    exact (conjugationSector_creation f n ((u : Space) n)).symm

theorem conjugation_annihilation_maximal (f : OneParticleSpace) (u : (annihilation f).domain) :
    annihilation (oneParticleConjugation f)
      ⟨conjugation (u : Space), (conjugation_mem_annihilation_iff f _).mpr u.property⟩ =
        conjugation (annihilation f u) := by
  apply lp.ext
  funext n
  simp only [annihilation_apply, conjugation_apply]
  exact (conjugationSector_annihilation f n ((u : Space) (n + 1))).symm

theorem conjugation_creation (f : OneParticleSpace) (u : NumberRoot) :
    conjugation (creationOnRoot f u) = creationOnRoot (oneParticleConjugation f) (conjugationRoot u) := by
  apply lp.ext
  funext n
  cases n with
  | zero => simp only [conjugation_apply, creationOnRoot_zero, map_zero]
  | succ n =>
    simp only [conjugation_apply, creationOnRoot_succ, conjugationRoot_coe]
    exact conjugationSector_creation f n ((u : Space) n)

theorem conjugation_annihilation (f : OneParticleSpace) (u : NumberRoot) :
    conjugation (annihilationOnRoot f u) =
      annihilationOnRoot (oneParticleConjugation f) (conjugationRoot u) := by
  apply lp.ext
  funext n
  simp only [conjugation_apply, annihilationOnRoot_apply, conjugationRoot_coe]
  exact conjugationSector_annihilation f n ((u : Space) (n + 1))

theorem conjugation_field (f : OneParticleSpace) (u : NumberRoot) :
    conjugation (field f u) = field (oneParticleConjugation f) (conjugationRoot u) := by
  rw [field_apply, field_apply, map_add, conjugation_creation, conjugation_annihilation]

theorem conjugation_skewField (f : OneParticleSpace) (u : NumberRoot) :
    conjugation (skewField f u) = skewField (oneParticleConjugation f) (conjugationRoot u) := by
  rw [skewField_apply, skewField_apply, map_sub, conjugation_creation, conjugation_annihilation]

end Fock
