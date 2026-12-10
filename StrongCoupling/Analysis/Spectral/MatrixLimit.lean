module

public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Cauchy estimates for unitary matrix columns

When a column is extended to more modes, its old coordinates can all
change by one common factor. Parseval then identifies that factor with
the overlap of the two unit vectors. Summability of the deviations of
the individual factors from one controls every tail product.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology InnerProductSpace

namespace StrongCoupling.Analysis.Spectral

/-- Tail products of contractions are uniformly close to one if the deviations
of the individual factors from one have summable norms. -/
theorem exists_prod_tail_bound (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1)
    (hs : Summable (fun n => ‖1 - a n‖)) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧
      ∀ M N, M ≤ N → ‖1 - ∏ n ∈ Finset.Ico M N, a n‖ ≤ r M := by
  have hprod (s : Finset ℕ) : ‖1 - ∏ n ∈ s, a n‖ ≤ ∑ n ∈ s, ‖1 - a n‖ := by
    induction s using Finset.induction with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      calc
        _ = ‖(1 - a j) + a j * (1 - ∏ n ∈ s, a n)‖ := by congr 1; ring
        _ ≤ ‖1 - a j‖ + ‖a j * (1 - ∏ n ∈ s, a n)‖ := norm_add_le _ _
        _ ≤ _ := by
          rw [norm_mul]
          exact add_le_add le_rfl ((mul_le_of_le_one_left (norm_nonneg _) (ha j)).trans ih)
  refine ⟨fun M => (∑' n, ‖1 - a n‖) - ∑ n ∈ Finset.range M, ‖1 - a n‖, ?_, ?_⟩
  · simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' n, ‖1 - a n‖)).sub hs.hasSum.tendsto_sum_nat
  · intro M N hMN
    apply (hprod _).trans
    rw [le_sub_iff_add_le, add_comm, Finset.sum_range_add_sum_Ico _ hMN]
    exact hs.sum_le_tsum _ (fun n _ => norm_nonneg _)

variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A unitary matrix column is Cauchy if on the support of each sufficiently
late column all later columns agree up to a common factor uniformly close to one. -/
theorem cauchySeq_of_matrix_tail (b : HilbertBasis I ℂ H) (U : ℕ → H ≃ₗᵢ[ℂ] H)
    (i : I) (z : ℕ → ℕ → ℂ) (r : ℕ → ℝ)
    (hr : Tendsto r atTop (𝓝 0)) (hz : ∀ M N, M ≤ N → ‖1 - z M N‖ ≤ r M)
    (hs : ∀ᶠ M in atTop, ∃ S : Set I, (∀ j, j ∉ S → b.repr (U M (b i)) j = 0) ∧
      ∀ N, M ≤ N → ∀ j ∈ S, b.repr (U N (b i)) j = z M N * b.repr (U M (b i)) j) :
    CauchySeq (fun M => U M (b i)) := by
  have hunit (M : ℕ) : ‖U M (b i)‖ = 1 := ((U M).norm_map _).trans (b.orthonormal.norm_eq_one i)
  refine Metric.cauchySeq_iff'.2 ?_
  intro ε hε
  obtain ⟨M, ⟨S, hS, hN⟩, hM⟩ :=
    (hs.and (hr.eventually (gt_mem_nhds (show (0 : ℝ) < ε ^ 2 / 2 by positivity)))).exists
  refine ⟨M, ?_⟩
  intro N hMN
  have hinner : ⟪U M (b i), U N (b i)⟫_ℂ = z M N := by
    rw [← b.repr.inner_map_map]
    calc
      _ = ⟪b.repr (U M (b i)), z M N • b.repr (U M (b i))⟫_ℂ := by
        rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
        apply tsum_congr
        intro j
        by_cases hj : j ∈ S
        · rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hN N hMN j hj]
        · rw [hS j hj, inner_zero_left, inner_zero_left]
      _ = _ := by
        rw [inner_smul_right, inner_self_eq_norm_sq_to_K, LinearIsometryEquiv.norm_map, hunit]
        simp
  have hre := (Complex.re_le_norm (1 - z M N)).trans (hz M N hMN)
  rw [Complex.sub_re, Complex.one_re] at hre
  rw [dist_comm, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le, norm_sub_sq (𝕜 := ℂ),
    hunit, hunit, hinner]
  change 1 ^ 2 - 2 * (z M N).re + 1 ^ 2 < ε ^ 2
  linarith

end StrongCoupling.Analysis.Spectral

end
