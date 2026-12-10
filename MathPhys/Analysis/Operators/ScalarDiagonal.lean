module

public import MathPhys.Analysis.Operators.DiagonalMap
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Bounded scalar multipliers on Hilbert sums

A bounded sequence of complex numbers acts diagonally on a Hilbert sum.
Uniform coefficient bounds control the operator norm and differences.
Nonzero coefficients give injectivity, and real coefficients give a
self-adjoint bounded map.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace lp

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)]
  [∀ n, NormedSpace ℂ (E n)]

theorem scalarComponent_norm_le (a : ℂ) {C : ℝ} (hC : 0 ≤ C) (ha : ‖a‖ ≤ C)
    (n : ℕ) : ‖a • ContinuousLinearMap.id ℂ (E n)‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro u
  change ‖a • u‖ ≤ C * ‖u‖
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)

/-- Bounded scalar multiplication in each summand. -/
def scalarMap (a : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C) (ha : ∀ n, ‖a n‖ ≤ C) :
    lp E 2 →L[ℂ] lp E 2 :=
  diagonalMap (fun n => a n • ContinuousLinearMap.id ℂ (E n)) hC
    (fun n => scalarComponent_norm_le (a n) hC (ha n) n)

@[simp] theorem scalarMap_apply (a : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ n, ‖a n‖ ≤ C) (u : lp E 2) (n : ℕ) :
    scalarMap a hC ha u n = a n • u n := rfl

theorem scalarMap_norm_le (a : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ n, ‖a n‖ ≤ C) : ‖scalarMap (E := E) a hC ha‖ ≤ C :=
  diagonalMap_opNorm_le _ hC _

theorem scalarMap_sub_norm_le (a b : ℕ → ℂ) {C D ε : ℝ}
    (hC : 0 ≤ C) (ha : ∀ n, ‖a n‖ ≤ C)
    (hD : 0 ≤ D) (hb : ∀ n, ‖b n‖ ≤ D)
    (hε : 0 ≤ ε) (hab : ∀ n, ‖a n - b n‖ ≤ ε) :
    ‖scalarMap (E := E) a hC ha - scalarMap b hD hb‖ ≤ ε := by
  have he : scalarMap (E := E) a hC ha - scalarMap b hD hb =
      scalarMap (fun n => a n - b n) hε hab := by
    ext u n
    change a n • u n - b n • u n = (a n - b n) • u n
    rw [sub_smul]
  rw [he]
  exact scalarMap_norm_le _ hε hab

theorem scalarMap_injective (a : ℕ → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ n, ‖a n‖ ≤ C) (hne : ∀ n, a n ≠ 0) :
    Function.Injective (scalarMap (E := E) a hC ha) := by
  intro u v huv
  apply lp.ext
  funext n
  have hn := congrArg (fun w : lp E 2 => w n) huv
  exact (smul_right_injective (E n) (hne n)) hn

section InnerProduct

variable {F : ℕ → Type*} [∀ n, NormedAddCommGroup (F n)]
  [∀ n, InnerProductSpace ℂ (F n)]

theorem scalarMap_symmetric (a : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (ha : ∀ n, ‖(a n : ℂ)‖ ≤ C) (u v : lp F 2) :
    ⟪scalarMap (fun n => (a n : ℂ)) hC ha u, v⟫_ℂ =
      ⟪u, scalarMap (fun n => (a n : ℂ)) hC ha v⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  simp only [scalarMap_apply, inner_smul_left, inner_smul_right, Complex.conj_ofReal]

end InnerProduct

end lp
