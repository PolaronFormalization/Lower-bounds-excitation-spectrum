module

public import MathPhys.QFT.Fock.Coordinates
public import MathPhys.Analysis.Operators.MultiplierSubspace

/-!
# Symmetric multiplication in particle sectors

A bounded measurable coefficient invariant under particle permutations
acts on each bosonic sector. The scalar vacuum is included explicitly,
and the action has one uniform almost-everywhere formula through the
isometric sector embedding. Symmetric real weights satisfy the invariant
subspace hypothesis used for maximal self-adjoint multiplication.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace Fock

/-- A permutation-invariant coefficient preserves the closed symmetric subspace. -/
theorem multiplier_mem (n : ℕ) (m : Configuration n → ℂ) (hm : Measurable m)
    (hs : ∀ (τ : Equiv.Perm (Fin n)) k, m (fun i => k (τ i)) = m k)
    {C : ℝ} (hC : ∀ k, ‖m k‖ ≤ C) (u : symmetricSector n) :
    MathPhys.L2.boundedMultiplier m hm (Eventually.of_forall hC)
      (u : AmbientSector n) ∈ symmetricSector n := by
  apply (symmetricSector_mem_iff n _).mpr
  intro τ
  have hu := (symmetricSector_mem_iff n _).mp u.property τ
  have hp := MathPhys.L2.boundedMultiplier_ae m hm (Eventually.of_forall hC)
    (u : AmbientSector n)
  filter_upwards [hp, (permute_preserving n τ).quasiMeasurePreserving.ae hp, hu]
    with k hout hin hu
  simp only [permute_eq] at hin
  rw [← hin, ← hout, hs τ k, hu]

/-- Multiplication by a bounded symmetric coefficient, including the scalar vacuum. -/
def sectorMultiplier (n : ℕ) (m : Configuration n → ℂ) (hm : Measurable m)
    (hs : ∀ (τ : Equiv.Perm (Fin n)) k, m (fun i => k (τ i)) = m k)
    {C : ℝ} (hC : ∀ k, ‖m k‖ ≤ C) : Sector n →L[ℂ] Sector n := by
  cases n with
  | zero => exact m (fun i => Fin.elim0 i) • ContinuousLinearMap.id ℂ ℂ
  | succ n =>
    exact ((MathPhys.L2.boundedMultiplier m hm (Eventually.of_forall hC)).comp
      (symmetricSector (n + 1)).toSubmodule.subtypeL).codRestrict
        (symmetricSector (n + 1)).toSubmodule (multiplier_mem (n + 1) m hm hs hC)

theorem sectorMultiplier_ae (n : ℕ) (m : Configuration n → ℂ) (hm : Measurable m)
    (hs : ∀ (τ : Equiv.Perm (Fin n)) k, m (fun i => k (τ i)) = m k)
    {C : ℝ} (hC : ∀ k, ‖m k‖ ≤ C) (u : Sector n) :
    (fun k => m k • sectorEmbedding n u k) =ᵐ[sectorMeasure n]
      sectorEmbedding n (sectorMultiplier n m hm hs hC u) := by
  cases n with
  | zero =>
    filter_upwards [vacuumEmbedding_ae u,
      vacuumEmbedding_ae (m (fun i => Fin.elim0 i) • u)] with k hu hm
    change m k • vacuumEmbedding u k = vacuumEmbedding (m (fun i => Fin.elim0 i) • u) k
    rw [hu, hm]
    have hk : k = (fun i => Fin.elim0 i) := Subsingleton.elim _ _
    rw [hk]
    rfl
  | succ n =>
    exact MathPhys.L2.boundedMultiplier_ae m hm (Eventually.of_forall hC)
      (sectorEmbedding (n + 1) u)

theorem sectorMultiplier_norm_le (n : ℕ) (m : Configuration n → ℂ) (hm : Measurable m)
    (hs : ∀ (τ : Equiv.Perm (Fin n)) k, m (fun i => k (τ i)) = m k)
    {C : ℝ} (hC : ∀ k, ‖m k‖ ≤ C) (u : Sector n) :
    ‖sectorMultiplier n m hm hs hC u‖ ≤ C * ‖u‖ := by
  rw [← (sectorEmbedding n).norm_map, ← (sectorEmbedding n).norm_map u]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [sectorMultiplier_ae n m hm hs hC u] with k hk
  rw [← hk, norm_smul]
  exact mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _)

theorem sectorMultiplier_opNorm_le (n : ℕ) (m : Configuration n → ℂ) (hm : Measurable m)
    (hs : ∀ (τ : Equiv.Perm (Fin n)) k, m (fun i => k (τ i)) = m k)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ k, ‖m k‖ ≤ C) :
    ‖sectorMultiplier n m hm hs hC‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC0 (sectorMultiplier_norm_le n m hm hs hC)

/-- Uniform closeness of two coefficients bounds the difference of their operators. -/
theorem sectorMultiplier_sub_norm_le (n : ℕ) (a b : Configuration n → ℂ)
    (ha : Measurable a) (hb : Measurable b)
    (hsa : ∀ (τ : Equiv.Perm (Fin n)) k, a (fun i => k (τ i)) = a k)
    (hsb : ∀ (τ : Equiv.Perm (Fin n)) k, b (fun i => k (τ i)) = b k)
    {C D ε : ℝ} (hC : ∀ k, ‖a k‖ ≤ C) (hD : ∀ k, ‖b k‖ ≤ D)
    (hε : 0 ≤ ε) (hab : ∀ k, ‖a k - b k‖ ≤ ε) :
    ‖sectorMultiplier n a ha hsa hC - sectorMultiplier n b hb hsb hD‖ ≤ ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ hε
  intro u
  rw [sub_apply, ← (sectorEmbedding n).norm_map, map_sub,
    ← (sectorEmbedding n).norm_map u]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [sectorMultiplier_ae n a ha hsa hC u, sectorMultiplier_ae n b hb hsb hD u,
    Lp.coeFn_sub (sectorEmbedding n (sectorMultiplier n a ha hsa hC u))
      (sectorEmbedding n (sectorMultiplier n b hb hsb hD u))] with k ha hb hs
  rw [hs]
  simp only [Pi.sub_apply]
  rw [← ha, ← hb, ← sub_smul, norm_smul]
  exact mul_le_mul_of_nonneg_right (hab k) (norm_nonneg _)

/-- Real-valued symmetric coefficients give symmetric bounded sector maps. -/
theorem sectorMultiplier_symmetric (n : ℕ) (m : Configuration n → ℂ) (hm : Measurable m)
    (hs : ∀ (τ : Equiv.Perm (Fin n)) k, m (fun i => k (τ i)) = m k)
    {C : ℝ} (hC : ∀ k, ‖m k‖ ≤ C) (hr : ∀ k, star (m k) = m k) (u v : Sector n) :
    inner ℂ (sectorMultiplier n m hm hs hC u) v =
      inner ℂ u (sectorMultiplier n m hm hs hC v) := by
  rw [← (sectorEmbedding n).inner_map_map (sectorMultiplier n m hm hs hC u) v,
    ← (sectorEmbedding n).inner_map_map u (sectorMultiplier n m hm hs hC v),
    MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [sectorMultiplier_ae n m hm hs hC u, sectorMultiplier_ae n m hm hs hC v]
    with k hu hv
  rw [← hu, ← hv, inner_smul_left, inner_smul_right]
  exact congrArg (fun c : ℂ => c * inner ℂ (sectorEmbedding n u k) (sectorEmbedding n v k)) (hr k)

/-- The sector norm as an integral, uniformly for the vacuum and positive sectors. -/
theorem sector_norm_sq (n : ℕ) (u : Sector n) :
    ‖u‖ ^ 2 = ∫ k, ‖sectorEmbedding n u k‖ ^ 2 ∂sectorMeasure n := by
  rw [← (sectorEmbedding n).norm_map u, MathPhys.L2.norm_sq (𝕜 := ℂ)]

/-- An actual sector multiplication graph determines its energy integral. -/
theorem real_product_norm_sq (n : ℕ) (m : Configuration n → ℝ) (u v : Sector n)
    (h : (fun k => (m k : ℂ) • sectorEmbedding n u k) =ᵐ[sectorMeasure n]
      sectorEmbedding n v) :
    Integrable (fun k => m k ^ 2 * ‖sectorEmbedding n u k‖ ^ 2) (sectorMeasure n) ∧
      ‖v‖ ^ 2 = ∫ k, m k ^ 2 * ‖sectorEmbedding n u k‖ ^ 2 ∂sectorMeasure n := by
  have he : (fun k => ‖sectorEmbedding n v k‖ ^ 2) =ᵐ[sectorMeasure n]
      (fun k => m k ^ 2 * ‖sectorEmbedding n u k‖ ^ 2) := by
    filter_upwards [h] with k hk
    rw [← hk, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  constructor
  · exact ((Lp.memLp (sectorEmbedding n v)).integrable_norm_pow (p := 2) (by norm_num)).congr he
  · rw [sector_norm_sq]
    exact integral_congr_ae he

theorem sectorMultiplier_norm_sq (n : ℕ) (m : Configuration n → ℂ) (hm : Measurable m)
    (hs : ∀ (τ : Equiv.Perm (Fin n)) k, m (fun i => k (τ i)) = m k)
    {C : ℝ} (hC : ∀ k, ‖m k‖ ≤ C) (u : Sector n) :
    ‖sectorMultiplier n m hm hs hC u‖ ^ 2 =
      ∫ k, ‖m k • sectorEmbedding n u k‖ ^ 2 ∂sectorMeasure n := by
  rw [sector_norm_sq]
  apply integral_congr_ae
  filter_upwards [sectorMultiplier_ae n m hm hs hC u] with k hk
  rw [hk]

/-- A symmetric real weight admits the full bounded Borel invariance calculus. -/
theorem symmetricWeight_invariant (n : ℕ) {w : Configuration n → ℝ} (hw : Measurable w)
    (hs : ∀ (τ : Equiv.Perm (Fin n)) k, w (fun i => k (τ i)) = w k) :
    MathPhys.L2.MultiplierInvariant (symmetricSector n) hw := by
  intro a ha C hC u
  apply multiplier_mem n (a ∘ w) (ha.comp hw)
  · intro τ k
    exact congrArg a (hs τ k)
  · intro k
    exact hC (w k)

end Fock
