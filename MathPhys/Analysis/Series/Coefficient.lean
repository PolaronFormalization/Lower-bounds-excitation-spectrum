module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Uniqueness of norm-summable power-series coefficients

If a complex power series has absolutely summable coefficients and vanishes
for real parameters in the unit interval around zero, all coefficients vanish.
The argument isolates the first nonzero coefficient and controls the tail.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace MathPhys.Series

theorem tail_bound (c : ℕ → ℂ) (hc : Summable (fun n => ‖c n‖))
    (m : ℕ) (t : ℝ) (ht : |t| ≤ 1) :
    ‖∑' n, c (m+n+1)*(t:ℂ)^(n+1)‖ ≤ |t| *(∑' n, ‖c (m+n+1)‖) := by
  have hs : Summable (fun n => ‖c (m+n+1)‖) := by
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using (summable_nat_add_iff (m+1)).mpr hc
  have hb (n : ℕ) : ‖c (m+n+1)*(t:ℂ)^(n+1)‖ ≤ |t| *‖c (m+n+1)‖ := by
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,pow_succ]
    calc
      _ = |t| *(‖c (m+n+1)‖*|t| ^n) := by ring
      _ ≤ |t| *(‖c (m+n+1)‖*1) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg t) ht) (norm_nonneg _)) (abs_nonneg t)
      _ = _ := by rw [mul_one]
  have hnorm : Summable (fun n => ‖c (m+n+1)*(t:ℂ)^(n+1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb (hs.mul_left |t|)
  calc
    _ ≤ ∑' n, ‖c (m+n+1)*(t:ℂ)^(n+1)‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' n, |t| *‖c (m+n+1)‖ := Summable.tsum_le_tsum hb hnorm (hs.mul_left |t|)
    _ = _ := by rw [tsum_mul_left]

theorem tail_tendsto (c : ℕ → ℂ) (hc : Summable (fun n => ‖c n‖)) (m : ℕ) :
    Tendsto (fun t : ℝ => ‖∑' n, c (m+n+1)*(t:ℂ)^(n+1)‖) (𝓝 0) (𝓝 0) := by
  have hb : ∀ᶠ t : ℝ in 𝓝 0, |t| ≤ 1 := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) (by norm_num : (0:ℝ) < 1)] with t ht
    exact (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using ht : |t| < 1).le
  have hz : Tendsto (fun t : ℝ => |t| *(∑' n, ‖c (m+n+1)‖)) (𝓝 0) (𝓝 0) := by
    simpa only [abs_zero,zero_mul] using ((continuous_abs.tendsto (0:ℝ)).mul_const (∑' n, ‖c (m+n+1)‖))
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hz
  filter_upwards [hb] with t ht
  exact tail_bound c hc m t ht

theorem power_summable (c : ℕ → ℂ) (hc : Summable (fun n => ‖c n‖))
    (t : ℝ) (ht : |t| ≤ 1) : Summable (fun n => ‖c n*(t:ℂ)^n‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hc
  intro n
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg t) ht) (norm_nonneg _)).trans_eq (mul_one _)

theorem split (c : ℕ → ℂ) (hc : Summable (fun n => ‖c n‖))
    (m : ℕ) (hp : ∀ j < m, c j = 0) (t : ℝ) (ht : |t| ≤ 1) :
    (∑' n, c n*(t:ℂ)^n) = (t:ℂ)^m*(c m+∑' n, c (m+n+1)*(t:ℂ)^(n+1)) := by
  let f : ℕ → ℂ := fun n => c n*(t:ℂ)^n
  have hs : Summable f := (power_summable c hc t ht).of_norm
  have hsum := hs.sum_add_tsum_nat_add m
  have hprefix : (∑ j ∈ Finset.range m, f j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    dsimp only [f]
    rw [hp j (Finset.mem_range.mp hj),zero_mul]
  rw [hprefix,zero_add] at hsum
  change (∑' n, f n) = _
  rw [← hsum]
  have hf : (fun n => f (n+m)) = fun n => (t:ℂ)^m*(c (m+n)*(t:ℂ)^n) := by
    funext n
    dsimp only [f]
    rw [Nat.add_comm n m,pow_add]
    ring
  rw [hf,tsum_mul_left]
  congr 1
  have hcs : Summable (fun n => ‖c (m+n)‖) := by
    simpa only [Nat.add_comm] using (summable_nat_add_iff m).mpr hc
  have hrest := (power_summable (fun n => c (m+n)) hcs t ht).of_norm.sum_add_tsum_nat_add 1
  simpa only [Finset.sum_range_one,add_zero,pow_zero,mul_one,Nat.add_assoc] using hrest.symm

theorem unique (c : ℕ → ℂ) (hc : Summable (fun n => ‖c n‖))
    (hz : ∀ t : ℝ, |t| ≤ 1 → (∑' n, c n*(t:ℂ)^n) = 0) :
    ∀ m, c m = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    let t : ℕ → ℝ := fun j => 1 / ((j:ℝ)+1)
    have ht (j : ℕ) : |t j| ≤ 1 := by
      dsimp only [t]
      rw [abs_of_pos (by positivity)]
      exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have htn (j : ℕ) : (t j : ℂ) ^ m ≠ 0 := by
      apply pow_ne_zero
      exact_mod_cast (show t j ≠ 0 by dsimp [t]; positivity)
    have he (j : ℕ) : c m + ∑' n, c (m+n+1)*(t j:ℂ)^(n+1) = 0 := by
      have h := split c hc m ih (t j) (ht j)
      rw [hz (t j) (ht j)] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (htn j)
    have hn (j : ℕ) : ‖∑' n, c (m+n+1)*(t j:ℂ)^(n+1)‖ = ‖c m‖ := by
      have h := eq_neg_of_add_eq_zero_left (he j)
      rw [h, norm_neg]
    have hlim : Tendsto (fun j => ‖∑' n, c (m+n+1)*(t j:ℂ)^(n+1)‖) atTop (𝓝 0) :=
      (tail_tendsto c hc m).comp tendsto_one_div_add_atTop_nhds_zero_nat
    simp_rw [hn] at hlim
    exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hlim)


end MathPhys.Series
