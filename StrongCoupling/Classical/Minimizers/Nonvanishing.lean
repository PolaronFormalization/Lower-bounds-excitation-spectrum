module

public import StrongCoupling.Classical.Minimizers.Vanishing
public import StrongCoupling.Classical.Minimizers.Interpolation
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Negative limiting energy prevents vanishing

A bounded H¹ sequence with negative limiting energy retains a fixed amount
of mass on a sequence of unit cubes after extraction of a subsequence.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set
open Classical
open scoped Topology ENNReal NNReal
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

namespace StrongCoupling.Pekar

private lemma tenThirds_coe : ((10 / 3 : ℝ≥0) : ℝ≥0∞) = (10 / 3 : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (3 : ℝ≥0) ≠ 0)]
  norm_num
private lemma tenThirds_ne_zero : (10 / 3 : ℝ≥0∞) ≠ 0 := by
  rw [← tenThirds_coe]
  exact_mod_cast (show (10 / 3 : ℝ≥0) ≠ 0 by norm_num)
private lemma tenThirds_ne_top : (10 / 3 : ℝ≥0∞) ≠ ⊤ := by
  rw [← tenThirds_coe]
  exact ENNReal.coe_ne_top
private lemma tenThirds_toReal : (10 / 3 : ℝ≥0∞).toReal = (10 / 3 : ℝ) := by norm_num

theorem memLp_tenThirds (u : WeakSpace 1) :
    MemLp (u.val (MultiIndex.zero 1)) (10 / 3) volume := by
  apply (integrable_norm_rpow_iff (Lp.aestronglyMeasurable _) tenThirds_ne_zero tenThirds_ne_top).mp
  simpa only [tenThirds_toReal] using integrable_tenThirds u

lemma tenThirds_norm_of_moment_tendsto_zero (u : ℕ → WeakSpace 1)
    (ht : Tendsto (fun k => ∫ x, ‖(u k).val (MultiIndex.zero 1) x‖ ^ (10 / 3 : ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun k => lpNorm ((u k).val (MultiIndex.zero 1)) (10 / 3) volume)
      atTop (𝓝 0) := by
  have he (k : ℕ) : lpNorm ((u k).val (MultiIndex.zero 1)) (10 / 3) volume =
      (∫ x, ‖(u k).val (MultiIndex.zero 1) x‖ ^ (10 / 3 : ℝ)) ^ (3 / 10 : ℝ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal tenThirds_ne_zero tenThirds_ne_top
      (Lp.aestronglyMeasurable _), tenThirds_toReal]
    norm_num
  have h := ht.rpow_const (Or.inr (by norm_num : (0 : ℝ) ≤ 3 / 10))
  simpa only [he, Real.zero_rpow (by norm_num : (3 / 10 : ℝ) ≠ 0)] using h

/-- Uniform vanishing of cube masses implies vanishing of the attraction. -/
theorem vanishing_of_cube_bounds
    (u : ℕ → WeakSpace 1) (B : ℝ) (hb : ∀ k, ‖u k‖ ≤ B)
    (M : ℕ → ℝ) (hM : ∀ k, 0 ≤ M k) (ht : Tendsto M atTop (𝓝 0))
    (hmass : ∀ k a, (∫ x in latticeCube a,
      ‖(u k).val (MultiIndex.zero 1) x‖ ^ 2) ≤ M k) :
    (∀ k, MemLp ((u k).val (MultiIndex.zero 1)) (12 / 5) volume) ∧
      Tendsto (fun k => lpNorm ((u k).val (MultiIndex.zero 1)) (12 / 5) volume)
        atTop (𝓝 0) ∧
      Tendsto (fun k => ‖optimalField (u k)‖ ^ 2) atTop (𝓝 0) := by
  have hB : 0 ≤ B := (norm_nonneg (u 0)).trans (hb 0)
  let L := coordinate 1 (MultiIndex.zero 1)
  have hbound (k : ℕ) : ‖(u k).val (MultiIndex.zero 1)‖ ≤ ‖L‖ * B :=
    (L.le_opNorm (u k)).trans
      (mul_le_mul_of_nonneg_left (hb k) (ContinuousLinearMap.opNorm_nonneg L))
  have h10 := tenThirds_norm_of_moment_tendsto_zero u
    (tenThirds_moment_tendsto_zero u B hb M hM ht hmass)
  refine ⟨fun k => memLp_twelveFifths_of_tenThirds (u k) (memLp_tenThirds (u k)), ?_⟩
  exact vanishing_interpolation u
    (mul_nonneg (ContinuousLinearMap.opNorm_nonneg L) hB) hbound
    (fun k => memLp_tenThirds (u k)) h10

theorem negative_limit_not_vanishing
    (u : ℕ → WeakSpace 1) (B : ℝ) (hb : ∀ k, ‖u k‖ ≤ B)
    {e : ℝ} (he : e < 0)
    (hE : Tendsto (fun k => electronEnergy (u k)) atTop (𝓝 e))
    (M : ℕ → ℝ) (hM : ∀ k, 0 ≤ M k) (ht : Tendsto M atTop (𝓝 0))
    (hmass : ∀ k a, (∫ x in latticeCube a,
      ‖(u k).val (MultiIndex.zero 1) x‖ ^ 2) ≤ M k) : False := by
  have hD := (vanishing_of_cube_bounds u B hb M hM ht hmass).2.2
  have hnon : ∀ᶠ k in atTop, 0 ≤ electronEnergy (u k) + ‖optimalField (u k)‖ ^ 2 :=
    Eventually.of_forall (fun k => by
      unfold electronEnergy
      nlinarith [sq_nonneg (gradientNorm (u k))])
  have hge := ge_of_tendsto (hE.add hD) hnon
  have he0 : 0 ≤ e := by simpa only [add_zero] using hge
  exact (not_lt_of_ge he0) he

/-- Along a subsequence, each state has a cube with mass bounded away from zero. -/
theorem exists_nonvanishing_cubes
    (u : ℕ → WeakSpace 1) (B : ℝ) (hb : ∀ k, ‖u k‖ ≤ B)
    {e : ℝ} (he : e < 0)
    (hE : Tendsto (fun k => electronEnergy (u k)) atTop (𝓝 e)) :
    ∃ η : ℝ, 0 < η ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
      ∃ a : ℕ → (Fin 3 → ℤ), ∀ k,
        η ≤ ∫ x in latticeCube (a k), ‖(u (σ k)).val (MultiIndex.zero 1) x‖ ^ 2 := by
  have hex : ∃ η : ℝ, 0 < η ∧ ∃ᶠ k in atTop, ∃ a : Fin 3 → ℤ,
      η ≤ ∫ x in latticeCube a, ‖(u k).val (MultiIndex.zero 1) x‖ ^ 2 := by
    by_contra hno
    have hsmall (n : ℕ) : ∀ᶠ k in atTop, ∀ a : Fin 3 → ℤ,
        (∫ x in latticeCube a, ‖(u k).val (MultiIndex.zero 1) x‖ ^ 2) <
          1 / ((n : ℝ) + 1) := by
      have hnf : ¬ ∃ᶠ k in atTop, ∃ a : Fin 3 → ℤ,
          1 / ((n : ℝ) + 1) ≤ ∫ x in latticeCube a,
            ‖(u k).val (MultiIndex.zero 1) x‖ ^ 2 :=
        fun h => hno ⟨1 / ((n : ℝ) + 1), by positivity, h⟩
      exact (not_frequently.mp hnf).mono (fun k hk a => lt_of_not_ge (fun ha => hk ⟨a, ha⟩))
    have hchoose (n : ℕ) : ∃ k : ℕ, (∀ a : Fin 3 → ℤ,
        (∫ x in latticeCube a, ‖(u k).val (MultiIndex.zero 1) x‖ ^ 2) <
          1 / ((n : ℝ) + 1)) ∧ n ≤ k :=
      ((hsmall n).and (eventually_ge_atTop n)).exists
    choose τ hτ hge using hchoose
    have htau : Tendsto τ atTop atTop := tendsto_atTop_mono hge tendsto_id
    exact negative_limit_not_vanishing (fun k => u (τ k)) B (fun k => hb (τ k)) he
      (hE.comp htau) (fun n => 1 / ((n : ℝ) + 1)) (fun n => by positivity)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (fun k a => (hτ k a).le)
  obtain ⟨η, hη, hf⟩ := hex
  obtain ⟨σ, hσ, hc⟩ := extraction_of_frequently_atTop hf
  choose a ha using hc
  exact ⟨η, hη, σ, hσ, a, ha⟩

end StrongCoupling.Pekar
