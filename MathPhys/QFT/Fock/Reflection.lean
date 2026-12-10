module

public import MathPhys.QFT.Fock.SectorRealization
public import MathPhys.QFT.Fock.Basic
public import MathPhys.Analysis.Measure.Equivalence
public import MathPhys.Analysis.Operators.DiagonalMap

/-!
# Reflection of all boson momenta

Reflection sends a configuration to the negatives of all its momenta.
It preserves the product Lebesgue measure and the symmetric sectors,
including the scalar vacuum. The induced Fock operator is the actual
involutive unitary pullback, distinct from phonon-number parity.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace Fock

theorem momentumReflection_preserving :
    MeasurePreserving (fun k : Momentum => -k) volume volume :=
  (LinearIsometryEquiv.neg ℝ : Momentum ≃ₗᵢ[ℝ] Momentum).measurePreserving

/-- Simultaneous reflection of every momentum in a configuration. -/
def reflectConfiguration (n : ℕ) : Configuration n ≃ᵐ Configuration n where
  toFun k i := -k i
  invFun k i := -k i
  left_inv k := by funext i; exact neg_neg _
  right_inv k := by funext i; exact neg_neg _
  measurable_toFun := Measurable.of_eval (fun i => (measurable_pi_apply i).neg)
  measurable_invFun := Measurable.of_eval (fun i => (measurable_pi_apply i).neg)

@[simp] theorem reflectConfiguration_apply (n : ℕ) (k : Configuration n) (i : Fin n) :
    reflectConfiguration n k i = -k i := rfl

theorem reflectConfiguration_preserving (n : ℕ) :
    MeasurePreserving (reflectConfiguration n) (sectorMeasure n) (sectorMeasure n) :=
  measurePreserving_pi (fun _ : Fin n => (volume : Measure Momentum))
    (fun _ : Fin n => (volume : Measure Momentum)) (fun _ => momentumReflection_preserving)

/-- Reflection on the one-particle momentum space. -/
def oneParticleReflection : OneParticleSpace ≃ₗᵢ[ℂ] OneParticleSpace :=
  MathPhys.L2.pullback (MeasurableEquiv.neg Momentum) momentumReflection_preserving

theorem oneParticleReflection_ae (f : OneParticleSpace) :
    oneParticleReflection f =ᵐ[volume] fun k => f (-k) := MathPhys.L2.pullback_ae _ _ f

@[simp] theorem oneParticleReflection_involution (f : OneParticleSpace) :
    oneParticleReflection (oneParticleReflection f) = f := by
  apply Lp.ext
  filter_upwards [oneParticleReflection_ae (oneParticleReflection f),
    momentumReflection_preserving.quasiMeasurePreserving.ae (oneParticleReflection_ae f)] with k hk hf
  rw [hk]
  simpa only [neg_neg] using hf

/-- Reflection on the full ambient sector before imposing bosonic symmetry. -/
def ambientReflection (n : ℕ) : AmbientSector n ≃ₗᵢ[ℂ] AmbientSector n :=
  MathPhys.L2.pullback (reflectConfiguration n) (reflectConfiguration_preserving n)

theorem ambientReflection_ae (n : ℕ) (u : AmbientSector n) :
    ambientReflection n u =ᵐ[sectorMeasure n] fun k => u (fun i => -k i) :=
  MathPhys.L2.pullback_ae _ _ u

@[simp] theorem ambientReflection_involution (n : ℕ) (u : AmbientSector n) :
    ambientReflection n (ambientReflection n u) = u := by
  apply Lp.ext
  filter_upwards [ambientReflection_ae n (ambientReflection n u),
    (reflectConfiguration_preserving n).quasiMeasurePreserving.ae (ambientReflection_ae n u)]
    with k hk hu
  rw [hk]
  change ambientReflection n u (fun i => -k i) = u (fun i => -(-k i)) at hu
  simpa only [neg_neg] using hu

theorem ambientReflection_mem (n : ℕ) (u : AmbientSector n) (hu : u ∈ symmetricSector n) :
    ambientReflection n u ∈ symmetricSector n := by
  apply (symmetricSector_mem_iff n _).mpr
  intro τ
  have hs := (reflectConfiguration_preserving n).quasiMeasurePreserving.ae
    ((symmetricSector_mem_iff n u).mp hu τ)
  have ha := ambientReflection_ae n u
  filter_upwards [ha, (permute_preserving n τ).quasiMeasurePreserving.ae ha, hs]
    with k hk ht hs
  simp only [permute_eq] at ht
  rw [ht, hk]
  exact hs

def reflectionSectorMap (n : ℕ) : Sector n →ₗᵢ[ℂ] Sector n where
  toLinearMap := (sectorRealization n).symm.toLinearMap.comp
    (((ambientReflection n).toLinearMap.comp (sectorEmbedding n).toLinearMap).codRestrict
      (symmetricSector n).toSubmodule (fun u => ambientReflection_mem n _ (sectorEmbedding_mem n u)))
  norm_map' u := by
    change ‖(sectorRealization n).symm ⟨ambientReflection n (sectorEmbedding n u), _⟩‖ = ‖u‖
    rw [LinearIsometryEquiv.norm_map]
    change ‖ambientReflection n (sectorEmbedding n u)‖ = ‖u‖
    rw [LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]

theorem reflectionSectorMap_embedding (n : ℕ) (u : Sector n) :
    sectorEmbedding n (reflectionSectorMap n u) = ambientReflection n (sectorEmbedding n u) := by
  have h := (sectorRealization n).apply_symm_apply
    (⟨ambientReflection n (sectorEmbedding n u), ambientReflection_mem n _ (sectorEmbedding_mem n u)⟩ :
      symmetricSector n)
  exact congrArg (fun v : symmetricSector n => (v : AmbientSector n)) h

theorem reflectionSectorMap_involution (n : ℕ) (u : Sector n) :
    reflectionSectorMap n (reflectionSectorMap n u) = u := by
  apply (sectorEmbedding n).injective
  rw [reflectionSectorMap_embedding, reflectionSectorMap_embedding, ambientReflection_involution]

/-- Reflection restricted to the actual bosonic sector, uniformly including the vacuum. -/
def reflectionSector (n : ℕ) : Sector n ≃ₗᵢ[ℂ] Sector n :=
  LinearIsometryEquiv.ofSurjective (reflectionSectorMap n)
    (fun u => ⟨reflectionSectorMap n u, reflectionSectorMap_involution n u⟩)

theorem reflectionSector_embedding (n : ℕ) (u : Sector n) :
    sectorEmbedding n (reflectionSector n u) = ambientReflection n (sectorEmbedding n u) :=
  reflectionSectorMap_embedding n u

theorem reflectionSector_ae (n : ℕ) (u : Sector n) :
    sectorEmbedding n (reflectionSector n u) =ᵐ[sectorMeasure n]
      fun k => sectorEmbedding n u (fun i => -k i) := by
  rw [reflectionSector_embedding]
  exact ambientReflection_ae n _

@[simp] theorem reflectionSector_involution (n : ℕ) (u : Sector n) :
    reflectionSector n (reflectionSector n u) = u := reflectionSectorMap_involution n u

def reflectionMap : Space →ₗ[ℂ] Space where
  toFun u := ⟨fun n => reflectionSector n (u n),
    (lp.memℓp u).mono' (fun n => (LinearIsometryEquiv.norm_map _ _).le)⟩
  map_add' u v := by
    apply lp.ext
    funext n
    exact map_add (reflectionSector n) _ _
  map_smul' c u := by
    apply lp.ext
    funext n
    exact map_smul (reflectionSector n) c (u n)

theorem reflectionMap_involution (u : Space) : reflectionMap (reflectionMap u) = u := by
  apply lp.ext
  funext n
  exact reflectionSector_involution n (u n)

/-- Simultaneous momentum reflection on the full bosonic Fock space. -/
def reflection : Space ≃ₗᵢ[ℂ] Space where
  toLinearEquiv := { reflectionMap with
    invFun := reflectionMap
    left_inv := reflectionMap_involution
    right_inv := reflectionMap_involution }
  norm_map' u := by
    apply le_antisymm <;> apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
    · intro n
      exact (LinearIsometryEquiv.norm_map (reflectionSector n) (u n)).le
    · intro n
      exact (LinearIsometryEquiv.norm_map (reflectionSector n) (u n)).ge

@[simp] theorem reflection_apply (u : Space) (n : ℕ) :
    reflection u n = reflectionSector n (u n) := rfl

@[simp] theorem reflection_involution (u : Space) : reflection (reflection u) = u :=
  reflectionMap_involution u

@[simp] theorem reflection_symm : reflection.symm = reflection := by
  apply LinearIsometryEquiv.ext
  intro u
  rfl

end Fock
