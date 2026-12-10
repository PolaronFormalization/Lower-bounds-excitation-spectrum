module

public import MathPhys.Analysis.Operators.Truncation

/-!
# Bounded diagonal maps on Hilbert sums

A uniformly bounded family of continuous linear maps acts coordinatewise
on the Hilbert sum. Its norm has the same uniform bound. Injectivity and
dense range pass from the component maps to the diagonal map; density is
proved using finite-coordinate truncations.
-/

@[expose] public section

noncomputable section

open scoped Topology ENNReal

namespace lp

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)]
  [∀ n, NormedSpace ℂ (E n)]

theorem diagonal_bound (T : ∀ n, E n →L[ℂ] E n) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ n, ‖T n‖ ≤ C) (u : lp E 2) (n : ℕ) :
    ‖T n (u n)‖ ≤ ‖((C : ℂ) • u) n‖ := by
  change ‖T n (u n)‖ ≤ ‖(C : ℂ) • u n‖
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC]
  exact ((T n).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hT n) (norm_nonneg _))

/-- Coordinatewise action of uniformly bounded continuous linear maps. -/
def diagonalMap (T : ∀ n, E n →L[ℂ] E n) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ n, ‖T n‖ ≤ C) : lp E 2 →L[ℂ] lp E 2 := by
  let L : lp E 2 →ₗ[ℂ] lp E 2 :=
    { toFun := fun u => ⟨fun n => T n (u n),
        (lp.memℓp ((C : ℂ) • u)).mono' (diagonal_bound T hC hT u)⟩
      map_add' := by intro u v; apply lp.ext; funext n; exact map_add (T n) _ _
      map_smul' := by intro c u; apply lp.ext; funext n; exact map_smul (T n) _ _ }
  refine L.mkContinuous C (fun u => ?_)
  calc
    ‖L u‖ ≤ ‖(C : ℂ) • u‖ := lp.norm_mono (by norm_num) (diagonal_bound T hC hT u)
    _ = C * ‖u‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC]

@[simp] theorem diagonalMap_apply (T : ∀ n, E n →L[ℂ] E n) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ n, ‖T n‖ ≤ C) (u : lp E 2) (n : ℕ) :
    diagonalMap T hC hT u n = T n (u n) := rfl

theorem diagonalMap_norm_le (T : ∀ n, E n →L[ℂ] E n) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ n, ‖T n‖ ≤ C) (u : lp E 2) : ‖diagonalMap T hC hT u‖ ≤ C * ‖u‖ := by
  calc
    ‖diagonalMap T hC hT u‖ ≤ ‖(C : ℂ) • u‖ :=
      lp.norm_mono (by norm_num) (diagonal_bound T hC hT u)
    _ = C * ‖u‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC]

theorem diagonalMap_opNorm_le (T : ∀ n, E n →L[ℂ] E n) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ n, ‖T n‖ ≤ C) : ‖diagonalMap T hC hT‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC (diagonalMap_norm_le T hC hT)

/-- The operator norm of a diagonal difference is bounded componentwise. -/
theorem diagonalMap_sub_norm_le (T S : ∀ n, E n →L[ℂ] E n) {C D ε : ℝ}
    (hC : 0 ≤ C) (hT : ∀ n, ‖T n‖ ≤ C) (hD : 0 ≤ D) (hS : ∀ n, ‖S n‖ ≤ D)
    (hε : 0 ≤ ε) (hTS : ∀ n, ‖T n - S n‖ ≤ ε) :
    ‖diagonalMap T hC hT - diagonalMap S hD hS‖ ≤ ε := by
  have he : diagonalMap T hC hT - diagonalMap S hD hS =
      diagonalMap (fun n => T n - S n) hε hTS := by
    ext u n
    rfl
  rw [he]
  exact diagonalMap_opNorm_le _ hε hTS

section InnerProduct

variable {F : ℕ → Type*} [∀ n, NormedAddCommGroup (F n)]
  [∀ n, InnerProductSpace ℂ (F n)]

/-- Symmetry of every component gives symmetry of the bounded diagonal map. -/
theorem diagonalMap_symmetric (T : ∀ n, F n →L[ℂ] F n) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ n, ‖T n‖ ≤ C)
    (hs : ∀ n (u v : F n), inner ℂ (T n u) v = inner ℂ u (T n v)) (u v : lp F 2) :
    inner ℂ (diagonalMap T hC hT u) v = inner ℂ u (diagonalMap T hC hT v) := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact tsum_congr (fun n => hs n (u n) (v n))

end InnerProduct

theorem diagonalMap_injective (T : ∀ n, E n →L[ℂ] E n) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ n, ‖T n‖ ≤ C) (hi : ∀ n, Function.Injective (T n)) :
    Function.Injective (diagonalMap T hC hT) := by
  intro u v h
  apply lp.ext
  funext n
  exact hi n (congrArg (fun z : lp E 2 => z n) h)

theorem diagonalMap_single (T : ∀ n, E n →L[ℂ] E n) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ n, ‖T n‖ ≤ C) (n : ℕ) (u : E n) :
    diagonalMap T hC hT (lp.single 2 n u) = lp.single 2 n (T n u) := by
  apply lp.ext
  funext j
  rw [diagonalMap_apply]
  by_cases hj : j = n
  · subst j
    simp only [lp.single_apply_self]
  · simp only [lp.single_apply_ne _ _ _ hj, map_zero]

theorem diagonalMap_denseRange (T : ∀ n, E n →L[ℂ] E n) {C : ℝ} (hC : 0 ≤ C)
    (hT : ∀ n, ‖T n‖ ≤ C) (hd : ∀ n, DenseRange (T n)) :
    DenseRange (diagonalMap T hC hT) := by
  let D := diagonalMap T hC hT
  let R := D.range.topologicalClosure
  have hs (n : ℕ) (u : E n) : lp.single 2 n u ∈ R := by
    have hc : IsClosed {v : E n | lp.single 2 n v ∈ R} :=
      D.range.isClosed_topologicalClosure.preimage
        (lp.singleContinuousLinearMap ℂ E 2 n).continuous
    have hr : Set.range (T n) ⊆ {v : E n | lp.single 2 n v ∈ R} := by
      rintro _ ⟨v, rfl⟩
      apply D.range.le_topologicalClosure
      exact ⟨lp.single 2 n v, diagonalMap_single T hC hT n v⟩
    exact closure_minimal hr hc (hd n u)
  intro u
  have ht (n : ℕ) : truncation E n u ∈ R := by
    rw [truncation_sum]
    exact R.sum_mem (fun j _ => hs j (u j))
  exact D.range.isClosed_topologicalClosure.mem_of_tendsto (truncation_tendsto E u)
    (Filter.Eventually.of_forall ht)

end lp
