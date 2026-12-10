module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import StrongCoupling.Analysis.Spectral.OrthonormalSeries
public import StrongCoupling.Classical.Hessian.Operator.Summability

/-!
# Compactness by finite-column approximation
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2 StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz StrongCoupling.Analysis.Spectral

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter Finset
open scoped Topology InnerProductSpace ContDiff
namespace HilbertBasis

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K]

/-- Squared-summable columns bound the action on every vector. -/
theorem norm_apply_sq_le_norm_sq_mul_tsum_norm_image_sq (e : HilbertBasis ℕ ℂ H) (A : H →L[ℂ] K)
    (hs : Summable (fun j => ‖A (e j)‖ ^ 2)) (x : H) :
    ‖A x‖ ^ 2 ≤ ‖x‖ ^ 2 * ∑' j, ‖A (e j)‖ ^ 2 := by
  have hb (s : Finset ℕ) :
      ‖∑ j ∈ s, e.repr x j • A (e j)‖ ^ 2 ≤
        ‖x‖ ^ 2 * ∑' j, ‖A (e j)‖ ^ 2 := by
    have htri : ‖∑ j ∈ s, e.repr x j • A (e j)‖ ≤
        ∑ j ∈ s, ‖e.repr x j‖ * ‖A (e j)‖ := by
      calc
        _ ≤ ∑ j ∈ s, ‖e.repr x j • A (e j)‖ := norm_sum_le _ _
        _ = _ := by simp only [norm_smul]
    have hsq : ‖∑ j ∈ s, e.repr x j • A (e j)‖ ^ 2 ≤
        (∑ j ∈ s, ‖e.repr x j‖ * ‖A (e j)‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (sum_nonneg (fun j _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))).2 htri
    have hcs := sum_mul_sq_le_sq_mul_sq s
      (fun j => ‖e.repr x j‖) (fun j => ‖A (e j)‖)
    have hcoeff : ∑ j ∈ s, ‖e.repr x j‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      simpa only [HilbertBasis.repr_apply_apply] using
        (e.orthonormal.sum_inner_products_le (s := s) x)
    have hcol : ∑ j ∈ s, ‖A (e j)‖ ^ 2 ≤ ∑' j, ‖A (e j)‖ ^ 2 :=
      hs.sum_le_tsum s (fun j _ => sq_nonneg _)
    have hnon : 0 ≤ ∑ j ∈ s, ‖A (e j)‖ ^ 2 := sum_nonneg (fun j _ => sq_nonneg _)
    exact hsq.trans (hcs.trans (mul_le_mul hcoeff hcol hnon (sq_nonneg _)))
  have ht : Tendsto (fun n : ℕ => ∑ j ∈ range n, e.repr x j • A (e j)) atTop (𝓝 (A x)) := by
    have hm := (A.continuous.tendsto x).comp (e.hasSum_repr x).tendsto_sum_nat
    simpa only [Function.comp_def, map_sum, map_smul] using hm
  exact le_of_tendsto ((continuous_norm.tendsto (A x)).pow 2 |>.comp ht)
    (Eventually.of_forall (fun n => hb (range n)))

end HilbertBasis

namespace StrongCoupling.Pekar

/-- Orthogonal projection onto the first N basis vectors. -/
def hessianFiniteProjection (e : HilbertBasis ℕ ℂ L²₃) (N : ℕ) :
    L²₃ →L[ℂ] L²₃ :=
  ∑ j ∈ Finset.range N, (innerSL ℂ (e j)).smulRight (e j)

lemma hessianFiniteProjection_apply (e : HilbertBasis ℕ ℂ L²₃)
    (N : ℕ) (x : L²₃) :
    hessianFiniteProjection e N x = ∑ j ∈ Finset.range N, e.repr x j • e j := by
  simp only [hessianFiniteProjection, sum_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, HilbertBasis.repr_apply_apply]

lemma hessianFiniteProjection_basis (e : HilbertBasis ℕ ℂ L²₃)
    (N j : ℕ) : hessianFiniteProjection e N (e j) = if j < N then e j else 0 := by
  classical
  rw [hessianFiniteProjection_apply]
  simp only [HilbertBasis.repr_apply_apply, orthonormal_iff_ite.mp e.orthonormal]
  simp [Finset.sum_ite_eq', Finset.mem_range]

/-- The squared column tail controls the error of finite-dimensional approximation. -/
theorem norm_sub_hessianFiniteProjection_apply_sq_le
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    (e : HilbertBasis ℕ ℂ L²₃) (A : L²₃ →L[ℂ] K)
    (hs : Summable (fun j => ‖A (e j)‖ ^ 2)) (N : ℕ) (x : L²₃) :
    ‖A (x - hessianFiniteProjection e N x)‖ ^ 2 ≤
      ‖x‖ ^ 2 * ∑' j, if N ≤ j then ‖A (e j)‖ ^ 2 else 0 := by
  let D := A.comp (ContinuousLinearMap.id ℂ L²₃ - hessianFiniteProjection e N)
  have hd (j : ℕ) : ‖D (e j)‖ ^ 2 = if N ≤ j then ‖A (e j)‖ ^ 2 else 0 := by
    change ‖A (e j - hessianFiniteProjection e N (e j))‖ ^ 2 = _
    rw [hessianFiniteProjection_basis]
    by_cases hj : j < N
    · simp [hj, Nat.not_le.mpr hj]
    · simp [hj, Nat.le_of_not_gt hj]
  have hdom (j : ℕ) : ‖D (e j)‖ ^ 2 ≤ ‖A (e j)‖ ^ 2 := by
    rw [hd]
    split_ifs
    · exact le_rfl
    · exact sq_nonneg _
  have hD : Summable (fun j => ‖D (e j)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun j => sq_nonneg _) hdom hs
  have hb := e.norm_apply_sq_le_norm_sq_mul_tsum_norm_image_sq D hD x
  simp_rw [hd] at hb
  simpa only [D, ContinuousLinearMap.comp_apply, sub_apply,
    ContinuousLinearMap.id_apply] using hb

/-- The column tail bounds the norm of the response discarded by the projection. -/
theorem hessianElectronResponse_projection_tail
    (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (r : ℝ³ → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (ψ : ℝ³ → ℂ)
    (h1 : Integrable ψ (volume : Measure ℝ³))
    (h2 : MemLp ψ 2 (volume : Measure ℝ³))
    (h3 : MemLp ψ 3 (volume : Measure ℝ³))
    (c : ℝ) (hc : 0 < c)
    (hco : ∀ h : WeakSpace 1, h ∈ electronOrthogonal u →
      c * ‖h‖ ^ 2 ≤ electronForm u h)
    (e : HilbertBasis ℕ ℂ L²₃) (N : ℕ) (x : L²₃) :
    ‖hessianElectronResponse u hmass henergy r hr hpos hu ψ h3
      (x - hessianFiniteProjection e N x)‖ ^ 2 ≤
      ‖x‖ ^ 2 * ∑' j, if N ≤ j then
        ‖hessianElectronResponse u hmass henergy r hr hpos hu ψ h3 (e j)‖ ^ 2 else 0 := by
  exact norm_sub_hessianFiniteProjection_apply_sq_le e _
    (hessianElectronResponse_h1_column_summable u hmass henergy r hr hpos hu
      ψ h1 h2 h3 c hc hco e e.orthonormal) N x

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped Topology InnerProductSpace ContDiff
namespace StrongCoupling.Pekar

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]

/-- The exact finite-projection tail controls the operator norm. -/
theorem norm_sub_hessianFiniteProjection_le
    (e : HilbertBasis ℕ ℂ L²₃) (A : L²₃ →L[ℂ] K)
    (hs : Summable (fun j => ‖A (e j)‖ ^ 2)) (N : ℕ) :
    ‖A - A.comp (hessianFiniteProjection e N)‖ ≤
      Real.sqrt (∑' j, if N ≤ j then ‖A (e j)‖ ^ 2 else 0) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  have hb := norm_sub_hessianFiniteProjection_apply_sq_le e A hs N x
  have hr := Real.le_sqrt_of_sq_le hb
  rw [Real.sqrt_mul (sq_nonneg ‖x‖), Real.sqrt_sq (norm_nonneg x)] at hr
  change ‖A x - A (hessianFiniteProjection e N x)‖ ≤ _
  rw [← map_sub]
  exact hr.trans_eq (mul_comm _ _)

/-- The squared-column tail vanishes along the prescribed P_N. -/
lemma hessian_column_tail_tendsto_zero
    (e : HilbertBasis ℕ ℂ L²₃) (A : L²₃ →L[ℂ] K) :
    Tendsto (fun N : ℕ => ∑' j, if N ≤ j then ‖A (e j)‖ ^ 2 else 0)
      atTop (𝓝 0) := by
  have ht := (tendsto_tsum_compl_atTop_zero (fun j : ℕ => ‖A (e j)‖ ^ 2)).comp
    tendsto_finset_range
  have he (N : ℕ) :
      (∑' j : {j : ℕ // j ∉ Finset.range N}, ‖A (e j)‖ ^ 2) =
        ∑' j, if N ≤ j then ‖A (e j)‖ ^ 2 else 0 := by
    calc
      _ = ∑' j, ({j : ℕ | j ∉ Finset.range N}).indicator
          (fun j => ‖A (e j)‖ ^ 2) j :=
        tsum_subtype {j : ℕ | j ∉ Finset.range N} (fun j => ‖A (e j)‖ ^ 2)
      _ = _ := by
        apply tsum_congr
        intro j
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, Finset.mem_range, not_lt]
  simpa only [Function.comp_def, he] using ht

/-- Finite-column operators converge in the operator norm. -/
theorem hessianFiniteProjection_comp_tendsto
    (e : HilbertBasis ℕ ℂ L²₃) (A : L²₃ →L[ℂ] K)
    (hs : Summable (fun j => ‖A (e j)‖ ^ 2)) :
    Tendsto (fun N => A.comp (hessianFiniteProjection e N)) atTop (𝓝 A) := by
  have ht := Real.continuous_sqrt.continuousAt.tendsto.comp
    (hessian_column_tail_tendsto_zero e A)
  have hn : Tendsto (fun N => ‖A - A.comp (hessianFiniteProjection e N)‖) atTop (𝓝 0) :=
    squeeze_zero (fun N => ContinuousLinearMap.opNorm_nonneg _)
      (fun N => norm_sub_hessianFiniteProjection_le e A hs N) (by simpa only [Function.comp_def, Real.sqrt_zero] using ht)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [norm_sub_rev] using hn

/-- Each finite projection has finite rank and is compact. -/
lemma isCompactOperator_hessianFiniteProjection
    (e : HilbertBasis ℕ ℂ L²₃) (N : ℕ) :
    IsCompactOperator (hessianFiniteProjection e N) := by
  change hessianFiniteProjection e N ∈
    compactOperator (RingHom.id ℂ) L²₃ L²₃
  unfold hessianFiniteProjection
  apply Submodule.sum_mem
  intro j hj
  change IsCompactOperator ((innerSL ℂ (e j)).smulRight (e j))
  have hc : IsCompactOperator (innerSL ℂ (e j)) :=
    isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (e j))
  exact hc.continuous_comp (continuous_id.smul continuous_const)

/-- Summable columns imply compactness by verified PN approximation. -/
theorem isCompactOperator_of_hessian_columns [CompleteSpace K]
    (e : HilbertBasis ℕ ℂ L²₃) (A : L²₃ →L[ℂ] K)
    (hs : Summable (fun j => ‖A (e j)‖ ^ 2)) : IsCompactOperator A := by
  apply isCompactOperator_of_tendsto (hessianFiniteProjection_comp_tendsto e A hs)
  exact Eventually.of_forall (fun N =>
    (isCompactOperator_hessianFiniteProjection e N).clm_comp A)

/-- The reduced response is the operator norm limit of compact approximations. -/
theorem isCompactOperator_hessianElectronResponse
    (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (r : ℝ³ → ℝ) (hr : ContDiff ℝ ∞ r) (hpos : ∀ x, 0 < r x)
    (hu : u.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (ψ : ℝ³ → ℂ)
    (h1 : Integrable ψ (volume : Measure ℝ³))
    (h2 : MemLp ψ 2 (volume : Measure ℝ³))
    (h3 : MemLp ψ 3 (volume : Measure ℝ³))
    (e : HilbertBasis ℕ ℂ L²₃) :
    IsCompactOperator (hessianElectronResponse u hmass henergy r hr hpos hu ψ h3) := by
  obtain ⟨c, C, hc, hC, hco⟩ :=
    exists_electronForm_h1_equivalence u hmass henergy r hr hpos hu
  apply isCompactOperator_of_hessian_columns e
  exact hessianElectronResponse_h1_column_summable u hmass henergy r hr hpos hu
    ψ h1 h2 h3 c hc
    (fun h hh => (hco h ((mem_electronOrthogonal u h).mp hh)).1) e e.orthonormal

end StrongCoupling.Pekar

end
