module

public import MathPhys.QFT.Fock.Creation
public import MathPhys.QFT.Fock.Multiplier
public import MathPhys.QFT.Fock.TensorSplit
public import MathPhys.Analysis.Measure.WeightedTensor

/-!
# Weighted creation estimates

A symmetric multiplier commutes with the bosonic projection. Thus a
weighted creation sector is bounded by the corresponding weighted tensor
before symmetrization. A uniform integral bound in the distinguished
momentum variable controls this tensor and hence its adjoint annihilation.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace

namespace Fock

theorem multiplier_permutation (n : ℕ) (m : Configuration n → ℂ) (hm : Measurable m)
    (hs : ∀ (τ : Equiv.Perm (Fin n)) k, m (fun i => k (τ i)) = m k)
    {M : ℝ} (hM : ∀ k, ‖m k‖ ≤ M) (τ : Equiv.Perm (Fin n)) (u : AmbientSector n) :
    MathPhys.L2.boundedMultiplier m hm (Eventually.of_forall hM) (permutation n τ u) =
      permutation n τ (MathPhys.L2.boundedMultiplier m hm (Eventually.of_forall hM) u) := by
  apply Lp.ext
  filter_upwards [MathPhys.L2.boundedMultiplier_ae m hm (Eventually.of_forall hM) (permutation n τ u),
    permutation_ae n τ u,
    permutation_ae n τ (MathPhys.L2.boundedMultiplier m hm (Eventually.of_forall hM) u),
    (permute_preserving n τ).quasiMeasurePreserving.ae
      (MathPhys.L2.boundedMultiplier_ae m hm (Eventually.of_forall hM) u)] with k hm hp hq hr
  rw [← hm, hp, hq, ← hr, permute_eq, hs]

theorem multiplier_symmetrizer (n : ℕ) (m : Configuration n → ℂ) (hm : Measurable m)
    (hs : ∀ (τ : Equiv.Perm (Fin n)) k, m (fun i => k (τ i)) = m k)
    {M : ℝ} (hM : ∀ k, ‖m k‖ ≤ M) (u : AmbientSector n) :
    MathPhys.L2.boundedMultiplier m hm (Eventually.of_forall hM) (symmetrizer n u) =
      symmetrizer n (MathPhys.L2.boundedMultiplier m hm (Eventually.of_forall hM) u) := by
  rw [symmetrizer_apply, map_smul, map_sum, symmetrizer_apply]
  congr 1
  exact Finset.sum_congr rfl (fun τ _ => multiplier_permutation n m hm hs hM τ u)

theorem sectorMultiplier_embedding (n : ℕ) (m : Configuration n → ℂ) (hm : Measurable m)
    (hs : ∀ (τ : Equiv.Perm (Fin n)) k, m (fun i => k (τ i)) = m k)
    {M : ℝ} (hM : ∀ k, ‖m k‖ ≤ M) (u : Sector n) :
    sectorEmbedding n (sectorMultiplier n m hm hs hM u) =
      MathPhys.L2.boundedMultiplier m hm (Eventually.of_forall hM) (sectorEmbedding n u) := by
  apply Lp.ext
  exact (sectorMultiplier_ae n m hm hs hM u).symm.trans
    (MathPhys.L2.boundedMultiplier_ae m hm (Eventually.of_forall hM) (sectorEmbedding n u))

/-- Symmetric weighting can be performed before the contraction given by symmetrization. -/
theorem weighted_creation_bound (n : ℕ) (m : Configuration (n + 1) → ℂ) (hm : Measurable m)
    (hs : ∀ (τ : Equiv.Perm (Fin (n + 1))) k, m (fun i => k (τ i)) = m k)
    {M : ℝ} (hM : ∀ k, ‖m k‖ ≤ M) (f : OneParticleSpace) (u : Sector n) :
    ‖sectorMultiplier (n + 1) m hm hs hM (creationSector f n u)‖ ≤
      Real.sqrt (n + 1 : ℕ) *
        ‖MathPhys.L2.boundedMultiplier m hm (Eventually.of_forall hM)
          (prepend f n (sectorEmbedding n u))‖ := by
  rw [← (sectorEmbedding (n + 1)).norm_map, sectorMultiplier_embedding _ m hm hs hM,
    creationSector_coe, map_smul, multiplier_symmetrizer _ m hm hs hM, norm_smul,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (symmetrizer_norm_le _ _) (Real.sqrt_nonneg _)

/-- Splitting one coordinate turns a weighted prepended factor into a weighted tensor. -/
theorem splitSector_weighted_prepend (n : ℕ) (m : Configuration (n + 1) → ℂ)
    (hm : Measurable m) {M : ℝ} (hM : ∀ k, ‖m k‖ ≤ M)
    (f : OneParticleSpace) (u : AmbientSector n) :
    splitSector n 0 (MathPhys.L2.boundedMultiplier m hm (Eventually.of_forall hM) (prepend f n u)) =
      MathPhys.L2.boundedMultiplier (m ∘ (splitCoordinates n 0).symm)
        (hm.comp (splitCoordinates n 0).symm.measurable)
        (Eventually.of_forall (fun p => hM ((splitCoordinates n 0).symm p))) (MathPhys.L2.tensor f u) := by
  apply Lp.ext
  have hp := ((splitCoordinates_preserving n 0).symm _).quasiMeasurePreserving.ae
    (MathPhys.L2.boundedMultiplier_ae m hm (Eventually.of_forall hM) (prepend f n u))
  have ht := splitSector_ae n 0 (prepend f n u)
  rw [splitSector_prepend] at ht
  filter_upwards [splitSector_ae n 0
    (MathPhys.L2.boundedMultiplier m hm (Eventually.of_forall hM) (prepend f n u)), hp, ht,
    MathPhys.L2.boundedMultiplier_ae (m ∘ (splitCoordinates n 0).symm)
      (hm.comp (splitCoordinates n 0).symm.measurable)
      (Eventually.of_forall (fun p => hM ((splitCoordinates n 0).symm p))) (MathPhys.L2.tensor f u)]
    with p hl hm ht hr
  rw [hl, ← hm, ← ht, ← hr]
  rfl

theorem weighted_prepend_norm_sq_le (n : ℕ) (m : Configuration (n + 1) → ℂ)
    (hm : Measurable m) {M C : ℝ} (hM : ∀ k, ‖m k‖ ≤ M)
    (f : OneParticleSpace) (u : AmbientSector n)
    (hC : ∀ k : Configuration n,
      (∫ p : Momentum, ‖m ((splitCoordinates n 0).symm (p, k))‖ ^ 2 * ‖f p‖ ^ 2) ≤ C) :
    ‖MathPhys.L2.boundedMultiplier m hm (Eventually.of_forall hM) (prepend f n u)‖ ^ 2 ≤
      C * ‖u‖ ^ 2 := by
  rw [← (splitSector n 0).norm_map, splitSector_weighted_prepend n m hm hM]
  exact MathPhys.L2.weightedTensor_norm_sq_le _ _
    (fun p => hM ((splitCoordinates n 0).symm p)) f u hC

/-- A normalized integral bound controls weighted creation uniformly in particle number. -/
theorem weighted_creation_norm_le (n : ℕ) (m : Configuration (n + 1) → ℂ)
    (hm : Measurable m)
    (hs : ∀ (τ : Equiv.Perm (Fin (n + 1))) k, m (fun i => k (τ i)) = m k)
    {M C : ℝ} (hM : ∀ k, ‖m k‖ ≤ M) (hC0 : 0 ≤ C) (f : OneParticleSpace)
    (hC : ∀ k : Configuration n, (n + 1 : ℝ) *
      (∫ p : Momentum, ‖m ((splitCoordinates n 0).symm (p, k))‖ ^ 2 * ‖f p‖ ^ 2) ≤ C) :
    ‖(sectorMultiplier (n + 1) m hm hs hM).comp (creationSector f n)‖ ≤ Real.sqrt C := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg C)
  intro u
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hi := weighted_prepend_norm_sq_le n m hm hM f (sectorEmbedding n u)
    (fun k => (le_div_iff₀ hn).mpr (by simpa only [mul_comm] using hC k))
  have hb := weighted_creation_bound n m hm hs hM f u
  have hsqrt : (Real.sqrt (n + 1 : ℕ)) ^ 2 = (n + 1 : ℝ) := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_add, Nat.cast_one]
  have hb2 := (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mpr hb
  have hi' := mul_le_mul_of_nonneg_left hi hn.le
  rw [LinearIsometry.norm_map] at hi'
  have he : (n + 1 : ℝ) * (C / (n + 1)) = C := mul_div_cancel₀ _ hn.ne'
  rw [← mul_assoc, he] at hi'
  change ‖sectorMultiplier (n + 1) m hm hs hM (creationSector f n u)‖ ≤ Real.sqrt C * ‖u‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hC0]
  rw [mul_pow, hsqrt] at hb2
  exact hb2.trans hi'

/-- Taking the adjoint gives the same bound for annihilation after real weighting. -/
theorem weighted_annihilation_norm_le (n : ℕ) (m : Configuration (n + 1) → ℂ)
    (hm : Measurable m)
    (hs : ∀ (τ : Equiv.Perm (Fin (n + 1))) k, m (fun i => k (τ i)) = m k)
    {M C : ℝ} (hM : ∀ k, ‖m k‖ ≤ M) (hr : ∀ k, star (m k) = m k)
    (hC0 : 0 ≤ C) (f : OneParticleSpace)
    (hC : ∀ k : Configuration n, (n + 1 : ℝ) *
      (∫ p : Momentum, ‖m ((splitCoordinates n 0).symm (p, k))‖ ^ 2 * ‖f p‖ ^ 2) ≤ C) :
    ‖(annihilationSector f n).comp (sectorMultiplier (n + 1) m hm hs hM)‖ ≤ Real.sqrt C := by
  have hself : (sectorMultiplier (n + 1) m hm hs hM).adjoint =
      sectorMultiplier (n + 1) m hm hs hM := by
    symm
    exact (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
      (sectorMultiplier_symmetric (n + 1) m hm hs hM hr)
  have he : ((sectorMultiplier (n + 1) m hm hs hM).comp (creationSector f n)).adjoint =
      (annihilationSector f n).comp (sectorMultiplier (n + 1) m hm hs hM) := by
    rw [ContinuousLinearMap.adjoint_comp, hself]
    rfl
  rw [← he, ContinuousLinearMap.adjoint.norm_map]
  exact weighted_creation_norm_le n m hm hs hM hC0 f hC

end Fock
