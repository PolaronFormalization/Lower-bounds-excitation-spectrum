module

public import StrongCoupling.Fock.Dilation
public import MathPhys.QFT.Fock.Field

/-!
# Dilation covariance of the ordinary fields

The proof uses the coordinate action of the one-particle dilation. It
applies to any representatives of the two L² smearings. In particular it
applies to the ultraviolet cutoff interaction and keeps the maximal domains
of the creation and annihilation operators.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Fock

variable (a : ℝ) (ha : 0 < a)

theorem ambientDilation_permutation (n : ℕ) (τ : Equiv.Perm (Fin n)) (u : AmbientSector n) :
    ambientDilation a ha n (permutation n τ u) = permutation n τ (ambientDilation a ha n u) := by
  apply Lp.ext
  filter_upwards [ambientDilation_ae a ha n (permutation n τ u),
    (dilation_quasiMeasurePreserving ha n).ae (permutation_ae n τ u),
    permutation_ae n τ (ambientDilation a ha n u),
    (permute_preserving n τ).quasiMeasurePreserving.ae (ambientDilation_ae a ha n u)]
    with k h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, permute_eq, permute_eq]
  rfl

theorem ambientDilation_symmetrizer (n : ℕ) (u : AmbientSector n) :
    ambientDilation a ha n (symmetrizer n u) = symmetrizer n (ambientDilation a ha n u) := by
  simp only [symmetrizer_apply, map_smul, map_sum, ambientDilation_permutation]

variable {f g : OneParticleSpace}
  (hg : g =ᵐ[volume] fun k => ((a * Real.sqrt a : ℝ) : ℂ) • f (a • k))

include hg

theorem ambientDilation_prepend (n : ℕ) (u : AmbientSector n) :
    ambientDilation a ha (n + 1) (prepend f n u) = prepend g n (ambientDilation a ha n u) := by
  apply Lp.ext
  have hf := (splitCoordinates_preserving n 0).quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Momentum))
      (ν := sectorMeasure n)).ae hg)
  have hu := (splitCoordinates_preserving n 0).quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Momentum))
      (ν := sectorMeasure n)).ae (ambientDilation_ae a ha n u))
  filter_upwards [ambientDilation_ae a ha (n + 1) (prepend f n u),
    (dilation_quasiMeasurePreserving ha (n + 1)).ae (prepend_ae f n u),
    prepend_ae g n (ambientDilation a ha n u), hf, hu] with k hd hp hq hf hu
  simp only [splitCoordinates_apply, Fin.succAbove_zero] at hf hu
  rw [hd, hp, hq, hf, hu]
  change (dilationWeight a (n + 1) : ℂ) * (f (a • k 0) • u (a • fun i => k i.succ)) = _
  simp only [smul_eq_mul, dilationWeight, pow_succ, Complex.ofReal_mul]
  ring

theorem sectorDilation_creation (n : ℕ) (u : Sector n) :
    sectorDilation a ha (n + 1) (creationSector f n u) =
      creationSector g n (sectorDilation a ha n u) := by
  apply (sectorEmbedding (n + 1)).injective
  rw [sectorDilation_embedding, creationSector_coe, map_smul, ambientDilation_symmetrizer,
    ambientDilation_prepend a ha hg, creationSector_coe, sectorDilation_embedding]

theorem sectorDilation_annihilation (n : ℕ) (u : Sector (n + 1)) :
    sectorDilation a ha n (annihilationSector f n u) =
      annihilationSector g n (sectorDilation a ha (n + 1) u) := by
  apply ext_inner_left ℂ
  intro v
  obtain ⟨w, rfl⟩ := (sectorDilation a ha n).surjective v
  rw [LinearIsometryEquiv.inner_map_map, ← creationSector_pairing,
    ← creationSector_pairing, ← sectorDilation_creation a ha hg, LinearIsometryEquiv.inner_map_map]

theorem dilation_mem_creation_iff (u : Space) :
    dilation a ha u ∈ (creation g).domain ↔ u ∈ (creation f).domain := by
  simp only [creation_domain_iff, dilation_apply, ← sectorDilation_creation a ha hg,
    LinearIsometryEquiv.norm_map]

theorem dilation_mem_annihilation_iff (u : Space) :
    dilation a ha u ∈ (annihilation g).domain ↔ u ∈ (annihilation f).domain := by
  simp only [annihilation_domain_iff, dilation_apply, ← sectorDilation_annihilation a ha hg,
    LinearIsometryEquiv.norm_map]

omit hg in
/-- Dilation as an operation on the square-root number domain. -/
def dilationRoot (u : NumberRoot) : NumberRoot :=
  ⟨dilation a ha u.val, (dilation_mem_numberPower_iff a ha (1 / 2) u.val).mpr u.property⟩

omit hg in
@[simp] theorem dilationRoot_coe (u : NumberRoot) :
    (dilationRoot a ha u : Space) = dilation a ha (u : Space) := rfl

theorem dilation_creation (u : NumberRoot) :
    dilation a ha (creationOnRoot f u) = creationOnRoot g (dilationRoot a ha u) := by
  apply lp.ext
  funext n
  cases n with
  | zero => simp only [dilation_apply, creationOnRoot_zero, map_zero]
  | succ n =>
    simp only [dilation_apply, creationOnRoot_succ, dilationRoot_coe]
    exact sectorDilation_creation a ha hg n ((u : Space) n)

theorem dilation_annihilation (u : NumberRoot) :
    dilation a ha (annihilationOnRoot f u) = annihilationOnRoot g (dilationRoot a ha u) := by
  apply lp.ext
  funext n
  simp only [dilation_apply, annihilationOnRoot_apply, dilationRoot_coe]
  exact sectorDilation_annihilation a ha hg n ((u : Space) (n + 1))

theorem dilation_field (u : NumberRoot) :
    dilation a ha (field f u) = field g (dilationRoot a ha u) := by
  rw [field_apply, map_add, dilation_creation a ha hg, dilation_annihilation a ha hg, field_apply]

end Fock
