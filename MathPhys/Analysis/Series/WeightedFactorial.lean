module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Polynomial weights in the exponential series

The factorial denominator dominates every nonnegative real power of
`n+1`. An eventual geometric ratio bound proves summability, including
at radius zero. This supplies all number moments of exponential Fock
vectors without assuming any domain or differentiability property.
-/

@[expose] public section

noncomputable section

open Filter

namespace MathPhys.Series

theorem weightedFactorial_step (r R : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R) (n : ℕ)
    (hn : (2 : ℝ) ^ (r + 1) * R ≤ n) :
    ((n + 1 : ℕ) + 1 : ℝ) ^ r * R ^ (n + 1) / ((n + 1).factorial : ℝ) ≤
      (1 / 2) * (((n : ℝ) + 1) ^ r * R ^ n / (n.factorial : ℝ)) := by
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  have ha : ((n : ℝ) + 2) ^ r ≤ (2 : ℝ) ^ r * ((n : ℝ) + 1) ^ r := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hp.le]
    exact Real.rpow_le_rpow (by positivity) (by nlinarith) hr
  have ht : 2 * (2 : ℝ) ^ r * R ≤ n := by
    rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one] at hn
    nlinarith
  have hb : (2 : ℝ) ^ r * R / ((n : ℝ) + 1) ≤ 1 / 2 := by
    apply (div_le_iff₀ hp).mpr
    nlinarith
  have he :
      ((n + 1 : ℕ) + 1 : ℝ) ^ r * R ^ (n + 1) / ((n + 1).factorial : ℝ) =
        (((n : ℝ) + 2) ^ r * R / ((n : ℝ) + 1)) * (R ^ n / (n.factorial : ℝ)) := by
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
    ring_nf
  rw [he]
  calc
    _ ≤ ((2 : ℝ) ^ r * (((n : ℝ) + 1) ^ r) * R / ((n : ℝ) + 1)) *
        (R ^ n / (n.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha hR) hp.le)
        (by positivity)
    _ = ((2 : ℝ) ^ r * R / ((n : ℝ) + 1)) *
        (((n : ℝ) + 1) ^ r * R ^ n / (n.factorial : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (by positivity)

/-- A factorial denominator makes every nonnegative real polynomial weight summable. -/
theorem weightedFactorial_summable (r R : ℝ) (hr : 0 ≤ r) (hR : 0 ≤ R) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ r * R ^ n / (n.factorial : ℝ)) := by
  apply summable_of_ratio_norm_eventually_le (show (1 / 2 : ℝ) < 1 by norm_num)
  refine eventually_atTop.mpr ⟨⌈(2 : ℝ) ^ (r + 1) * R⌉₊, fun n hn => ?_⟩
  have ht : (2 : ℝ) ^ (r + 1) * R ≤ n := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤
    (((n + 1 : ℕ) : ℝ) + 1) ^ r * R ^ (n + 1) / ((n + 1).factorial : ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ) + 1) ^ r * R ^ n / (n.factorial : ℝ))] using
    weightedFactorial_step r R hr hR n ht

end MathPhys.Series
