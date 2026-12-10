module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Tactic.NormNum

/-!
# Truncations of Hilbert sums

For a sequence of complex normed spaces, `lp.truncation E m` retains the
coordinates from zero through `m`. These contractions converge strongly to
the identity. The vectors supported on finitely many coordinates form a
dense submodule, which will provide cores for diagonal operators.
-/

@[expose] public section

noncomputable section

open scoped Topology InnerProductSpace ENNReal

namespace lp

variable (E : ℕ → Type*) [∀ n, NormedAddCommGroup (E n)]
  [∀ n, NormedSpace ℂ (E n)]

/-- The projection onto coordinates zero through `m`. -/
def truncation (m : ℕ) : lp E 2 →L[ℂ] lp E 2 :=
  ∑ j ∈ Finset.range (m + 1),
    (lp.singleContinuousLinearMap ℂ E 2 j).comp (lp.evalCLM ℂ E 2 j)

theorem truncation_sum (m : ℕ) (u : lp E 2) :
    truncation E m u = ∑ j ∈ Finset.range (m + 1), lp.single 2 j (u j) := by
  simp only [truncation, sum_apply, ContinuousLinearMap.comp_apply,
    lp.singleContinuousLinearMap_apply]
  rfl

@[simp] theorem truncation_apply (m : ℕ) (u : lp E 2) (n : ℕ) :
    truncation E m u n = if n ≤ m then u n else 0 := by
  rw [truncation_sum]
  simp only [lp.coeFn_sum, lp.coeFn_single, Finset.sum_apply, Finset.sum_pi_single,
    Finset.mem_range, Nat.lt_succ_iff]

theorem truncation_norm_le (m : ℕ) (u : lp E 2) : ‖truncation E m u‖ ≤ ‖u‖ := by
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro n
  calc
    ‖truncation E m u n‖ = ‖if n ≤ m then u n else (0 : E n)‖ :=
      congrArg norm (truncation_apply E m u n)
    _ ≤ ‖u n‖ := by
      by_cases hn : n ≤ m
      · exact le_of_eq (congrArg norm (ite_eq_left hn))
      · exact (le_of_eq ((congrArg norm (ite_eq_right hn)).trans (_root_.norm_zero : ‖(0 : E n)‖ = 0))).trans
          (norm_nonneg (u n))

theorem truncation_opNorm_le (m : ℕ) : ‖truncation E m‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  simpa only [one_mul] using truncation_norm_le E m u

/-- Finite-coordinate truncations are idempotent. -/
theorem truncation_idempotent (m : ℕ) :
    (truncation E m).comp (truncation E m) = truncation E m := by
  ext u n
  change truncation E m (truncation E m u) n = truncation E m u n
  by_cases hn : n ≤ m <;> simp [truncation_apply, hn]

/-- Finite-coordinate truncations converge to every square-summable vector. -/
theorem truncation_tendsto (u : lp E 2) :
    Filter.Tendsto (fun m => truncation E m u) Filter.atTop (𝓝 u) := by
  have ht := (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) u).tendsto_sum_nat
  simpa only [truncation_sum, Function.comp_def] using
    ht.comp (Filter.tendsto_add_atTop_nat 1)

/-- Vectors supported on finitely many coordinates. -/
def finiteSupport : Submodule ℂ (lp E 2) where
  carrier := {u | ∃ m : ℕ, ∀ n : ℕ, m < n → u n = 0}
  zero_mem' := ⟨0, fun n _ => by simp⟩
  add_mem' := by
    rintro u v ⟨m, hm⟩ ⟨k, hk⟩
    refine ⟨max m k, fun n hn => ?_⟩
    simp only [lp.coeFn_add, Pi.add_apply,
      hm n (lt_of_le_of_lt (le_max_left _ _) hn),
      hk n (lt_of_le_of_lt (le_max_right _ _) hn), add_zero]
  smul_mem' := by
    rintro c u ⟨m, hm⟩
    exact ⟨m, fun n hn => by simp only [lp.coeFn_smul, Pi.smul_apply, hm n hn, smul_zero]⟩

@[simp] theorem mem_finiteSupport (u : lp E 2) :
    u ∈ finiteSupport E ↔ ∃ m : ℕ, ∀ n : ℕ, m < n → u n = 0 := Iff.rfl

theorem truncation_mem_finiteSupport (m : ℕ) (u : lp E 2) :
    truncation E m u ∈ finiteSupport E :=
  ⟨m, fun n hn => by simp only [truncation_apply, not_le.mpr hn, ite_false]⟩

theorem truncation_eq_of_support (m : ℕ) (u : lp E 2)
    (hu : ∀ n, m < n → u n = 0) : truncation E m u = u := by
  apply lp.ext
  funext n
  rw [truncation_apply]
  split_ifs with hn
  · rfl
  · exact (hu n (lt_of_not_ge hn)).symm

/-- Finitely supported vectors are dense in the Hilbert sum. -/
theorem finiteSupport_dense : Dense (finiteSupport E : Set (lp E 2)) := by
  intro u
  apply mem_closure_of_tendsto (truncation_tendsto E u)
  exact Filter.Eventually.of_forall (fun m => truncation_mem_finiteSupport E m u)

end lp
