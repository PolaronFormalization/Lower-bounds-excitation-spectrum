module

public import MathPhys.QFT.Fock.Coordinates
public import MathPhys.QFT.Fock.Symmetrization
public import MathPhys.Analysis.Measure.Tensor
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Creation and annihilation between particle sectors

Creation by `f ∈ L²(ℝ³)` sends `ψₙ` to `√(n+1) Sₙ₊₁(f ⊗ ψₙ)`.
The scalar vacuum is included using its constant empty-product realization.
Annihilation between two adjacent sectors is the Hilbert-space adjoint of
this bounded creation map. Both maps have norm at most `√(n+1) ‖f‖`.
The integral pairing identifies the construction with its momentum-space formula.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Fock

/-- Prepend an unsymmetrized one-particle factor to an ambient sector. -/
def prepend (f : OneParticleSpace) (n : ℕ) :
    AmbientSector n →L[ℂ] AmbientSector (n + 1) :=
  (Lp.compMeasurePreservingₗᵢ ℂ (splitCoordinates n 0)
    (splitCoordinates_preserving n 0)).toContinuousLinearMap.comp
      (MathPhys.L2.tensorLeft f)

theorem prepend_ae (f : OneParticleSpace) (n : ℕ) (u : AmbientSector n) :
    prepend f n u =ᵐ[sectorMeasure (n + 1)]
      fun k => f (k 0) • u (fun i => k i.succ) := by
  refine (Lp.coeFn_compMeasurePreserving (MathPhys.L2.tensor f u)
    (splitCoordinates_preserving n 0)).trans ?_
  have h := (splitCoordinates_preserving n 0).quasiMeasurePreserving.ae
    (MathPhys.L2.tensor_ae f u)
  filter_upwards [h] with k hk
  change MathPhys.L2.tensor f u (splitCoordinates n 0 k) = _
  simpa only [splitCoordinates_apply, Fin.succAbove_zero] using hk

theorem prepend_norm (f : OneParticleSpace) (n : ℕ) (u : AmbientSector n) :
    ‖prepend f n u‖ = ‖f‖ * ‖u‖ := by
  change ‖Lp.compMeasurePreservingₗᵢ ℂ (splitCoordinates n 0)
    (splitCoordinates_preserving n 0) (MathPhys.L2.tensor f u)‖ = _
  rw [LinearIsometry.norm_map, MathPhys.L2.norm_tensor]

theorem prepend_add (f g : OneParticleSpace) (n : ℕ) (u : AmbientSector n) :
    prepend (f + g) n u = prepend f n u + prepend g n u := by
  change Lp.compMeasurePreserving _ _ (MathPhys.L2.tensor (f + g) u) = _
  rw [MathPhys.L2.tensor_add_left, map_add]
  rfl

theorem prepend_smul (c : ℂ) (f : OneParticleSpace) (n : ℕ) (u : AmbientSector n) :
    prepend (c • f) n u = c • prepend f n u := by
  change Lp.compMeasurePreservingₗᵢ ℂ (splitCoordinates n 0)
    (splitCoordinates_preserving n 0) (MathPhys.L2.tensor (c • f) u) = _
  rw [MathPhys.L2.tensor_smul_left, map_smul]
  rfl

/-- Orthogonal projection to the symmetric sector, with its codomain restricted. -/
def symmetricProjection (n : ℕ) : AmbientSector n →L[ℂ] symmetricSector n :=
  (symmetrizer n).codRestrict (symmetricSector n).toSubmodule (symmetrizer_mem n)

/-- Normalized creation between the `n` and `n+1` bosonic sectors. -/
def creationSector (f : OneParticleSpace) (n : ℕ) : Sector n →L[ℂ] Sector (n + 1) :=
  ((Real.sqrt (n + 1 : ℕ) : ℂ) • symmetricProjection (n + 1)).comp
    ((prepend f n).comp (sectorEmbedding n).toContinuousLinearMap)

theorem creationSector_coe (f : OneParticleSpace) (n : ℕ) (u : Sector n) :
    sectorEmbedding (n + 1) (creationSector f n u) =
      (Real.sqrt (n + 1 : ℕ) : ℂ) •
        symmetrizer (n + 1) (prepend f n (sectorEmbedding n u)) := rfl

theorem creationSector_bound (f : OneParticleSpace) (n : ℕ) (u : Sector n) :
    ‖creationSector f n u‖ ≤ (Real.sqrt (n + 1 : ℕ) * ‖f‖) * ‖u‖ := by
  rw [← (sectorEmbedding (n + 1)).norm_map (creationSector f n u),
    creationSector_coe, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ Real.sqrt (n + 1 : ℕ) * ‖prepend f n (sectorEmbedding n u)‖ :=
      mul_le_mul_of_nonneg_left (symmetrizer_norm_le _ _) (Real.sqrt_nonneg _)
    _ = _ := by rw [prepend_norm, LinearIsometry.norm_map, mul_assoc]

theorem creationSector_norm_le (f : OneParticleSpace) (n : ℕ) :
    ‖creationSector f n‖ ≤ Real.sqrt (n + 1 : ℕ) * ‖f‖ :=
  (creationSector f n).opNorm_le_bound
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (creationSector_bound f n)

theorem creationSector_add (f g : OneParticleSpace) (n : ℕ) (u : Sector n) :
    creationSector (f + g) n u = creationSector f n u + creationSector g n u := by
  apply (sectorEmbedding (n + 1)).injective
  rw [map_add, creationSector_coe, creationSector_coe, creationSector_coe,
    prepend_add, map_add, smul_add]

theorem creationSector_smul (c : ℂ) (f : OneParticleSpace) (n : ℕ) (u : Sector n) :
    creationSector (c • f) n u = c • creationSector f n u := by
  apply (sectorEmbedding (n + 1)).injective
  rw [map_smul, creationSector_coe, creationSector_coe, prepend_smul, map_smul, smul_comm]

/-- Annihilation between adjacent sectors is the adjoint creation map. -/
def annihilationSector (f : OneParticleSpace) (n : ℕ) : Sector (n + 1) →L[ℂ] Sector n :=
  (creationSector f n).adjoint

theorem annihilationSector_norm_le (f : OneParticleSpace) (n : ℕ) :
    ‖annihilationSector f n‖ ≤ Real.sqrt (n + 1 : ℕ) * ‖f‖ := by
  rw [annihilationSector, ContinuousLinearMap.adjoint.norm_map]
  exact creationSector_norm_le f n

/-- Creation and annihilation satisfy the sectorwise adjoint pairing. -/
theorem creationSector_pairing (f : OneParticleSpace) (n : ℕ)
    (u : Sector n) (v : Sector (n + 1)) :
    ⟪creationSector f n u, v⟫_ℂ = ⟪u, annihilationSector f n v⟫_ℂ :=
  ((creationSector f n).adjoint_inner_right u v).symm

theorem annihilationSector_add (f g : OneParticleSpace) (n : ℕ) (v : Sector (n + 1)) :
    annihilationSector (f + g) n v = annihilationSector f n v + annihilationSector g n v := by
  apply ext_inner_left ℂ
  intro u
  rw [inner_add_right, ← creationSector_pairing, ← creationSector_pairing,
    ← creationSector_pairing, creationSector_add, inner_add_left]

theorem annihilationSector_smul (c : ℂ) (f : OneParticleSpace) (n : ℕ)
    (v : Sector (n + 1)) :
    annihilationSector (c • f) n v = (starRingEnd ℂ) c • annihilationSector f n v := by
  apply ext_inner_left ℂ
  intro u
  rw [inner_smul_right, ← creationSector_pairing, ← creationSector_pairing,
    creationSector_smul, inner_smul_left]

theorem creationSector_pairing_integrable (f : OneParticleSpace) (n : ℕ)
    (u : Sector n) (v : Sector (n + 1)) :
    Integrable (fun k => ⟪f (k 0) • sectorEmbedding n u (fun i => k i.succ),
      sectorEmbedding (n + 1) v k⟫_ℂ) (sectorMeasure (n + 1)) := by
  apply (MeasureTheory.L2.integrable_inner (𝕜 := ℂ)
    (prepend f n (sectorEmbedding n u)) (sectorEmbedding (n + 1) v)).congr
  filter_upwards [prepend_ae f n (sectorEmbedding n u)] with k hk
  rw [hk]

/-- The momentum-space creation pairing, with its exact normalization. -/
theorem creationSector_pairing_integral (f : OneParticleSpace) (n : ℕ)
    (u : Sector n) (v : Sector (n + 1)) :
    ⟪creationSector f n u, v⟫_ℂ = (Real.sqrt (n + 1 : ℕ) : ℂ) *
      ∫ k, ⟪f (k 0) • sectorEmbedding n u (fun i => k i.succ),
        sectorEmbedding (n + 1) v k⟫_ℂ ∂sectorMeasure (n + 1) := by
  rw [← (sectorEmbedding (n + 1)).inner_map_map (creationSector f n u) v,
    creationSector_coe, inner_smul_left, symmetrizer_pairing,
    symmetrizer_of_fixed _ _ (sectorEmbedding_mem (n + 1) v)]
  simp only [Complex.conj_ofReal]
  congr 1
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [prepend_ae f n (sectorEmbedding n u)] with k hk
  rw [hk]

end Fock
