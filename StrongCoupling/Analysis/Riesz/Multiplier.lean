module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Heat cutoffs for the inverse-radius multiplier

The scaled Gamma integral gives the inverse radius. The integrals over
`[1/(n+1), n+1]` are bounded by this multiplier and converge to it off zero.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace StrongCoupling.Analysis.Riesz

/-- The scalar heat multiplier integrand in the physical frequency radius. -/
def multiplierIntegrand (q t : ℝ) : ℝ :=
  t ^ (-(1 : ℝ) / 2) * Real.exp (-t * q ^ 2)

lemma multiplierIntegrand_nonneg (q : ℝ) {t : ℝ} (ht : 0 < t) :
    0 ≤ multiplierIntegrand q t :=
  mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le

lemma integrableOn_multiplierIntegrand {q : ℝ} (hq : 0 < q) :
    IntegrableOn (multiplierIntegrand q) (Ioi 0) volume := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow
    (p := (1 : ℝ)) (s := -(1 : ℝ) / 2) (b := q ^ 2)
    (by norm_num) (by norm_num) (sq_pos_of_pos hq)
  apply hi.congr
  exact Eventually.of_forall (fun t => by
    change t ^ (-(1 : ℝ) / 2) * Real.exp (-(q ^ 2) * t ^ (1 : ℝ)) =
      multiplierIntegrand q t
    unfold multiplierIntegrand
    simp only [Real.rpow_one]
    congr 1
    congr 1
    ring)

/-- The exact scalar Gamma integral has normalization q⁻¹ for positive q. -/
theorem integral_multiplierIntegrand {q : ℝ} (hq : 0 < q) :
    (1 / Real.sqrt Real.pi) * (∫ t in Ioi (0 : ℝ), multiplierIntegrand q t) = q⁻¹ := by
  have he := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (1 / 2 : ℝ)) (r := q ^ 2) (by norm_num) (sq_pos_of_pos hq)
  have hi : (∫ t in Ioi (0 : ℝ), multiplierIntegrand q t) =
      (1 / q ^ 2) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2) := by
    simpa only [show (1 / 2 : ℝ) - 1 = -(1 : ℝ) / 2 by norm_num,
      multiplierIntegrand, neg_mul, mul_comm] using he
  rw [hi, Real.Gamma_one_half_eq]
  have hp : (1 / q ^ 2) ^ (1 / 2 : ℝ) = q⁻¹ := by
    rw [one_div, Real.inv_rpow (sq_nonneg q), ← Real.sqrt_eq_rpow, Real.sqrt_sq hq.le]
  rw [hp]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- The multiplier for a finite time interval. -/
def cutoffMultiplier (ε R q : ℝ) : ℝ :=
  (1 / Real.sqrt Real.pi) * ∫ t in Icc ε R, multiplierIntegrand q t

lemma cutoffMultiplier_nonneg {ε R : ℝ} (hε : 0 < ε) (q : ℝ) :
    0 ≤ cutoffMultiplier ε R q := by
  apply mul_nonneg (by positivity)
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact multiplierIntegrand_nonneg q (hε.trans_le ht.1)

/-- Every finite positive-time cutoff is dominated by the full inverse-radius multiplier. -/
theorem cutoffMultiplier_le {ε R q : ℝ} (hε : 0 < ε) (_hεR : ε ≤ R) (hq : 0 < q) :
    cutoffMultiplier ε R q ≤ q⁻¹ := by
  rw [← integral_multiplierIntegrand hq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply setIntegral_mono_set (integrableOn_multiplierIntegrand hq)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact multiplierIntegrand_nonneg q ht
  · exact Eventually.of_forall (fun t ht => hε.trans_le ht.1)

private def cutoffInterval (n : ℕ) : Set ℝ := Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)

private lemma monotone_cutoffInterval : Monotone cutoffInterval := by
  intro n m hnm t ht
  have hnmR : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hnm 1
  have hinv : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
    simpa only [one_div] using inv_anti₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1) hnmR
  exact ⟨hinv.trans ht.1, ht.2.trans hnmR⟩

private lemma iUnion_cutoffInterval : (⋃ n, cutoffInterval n) = Ioi (0 : ℝ) := by
  ext t
  simp only [mem_iUnion]
  constructor
  · rintro ⟨n, hn⟩
    exact lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) hn.1
  · intro ht
    have hl : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < t :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds ht)
    have hR : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    have hu : ∀ᶠ n : ℕ in atTop, t < (n : ℝ) + 1 := hR.eventually (eventually_gt_atTop t)
    obtain ⟨n, hn⟩ := (hl.and hu).exists
    exact ⟨n, hn.1.le, hn.2.le⟩

/-- The cutoffs εₙ=1/(n+1), Rₙ=n+1 exhaust positive time. -/
theorem tendsto_cutoffMultiplier {q : ℝ} (hq : 0 < q) :
    Tendsto (fun n : ℕ => cutoffMultiplier (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) q)
      atTop (𝓝 q⁻¹) := by
  have hi : IntegrableOn (multiplierIntegrand q) (⋃ n, cutoffInterval n) volume := by
    rw [iUnion_cutoffInterval]
    exact integrableOn_multiplierIntegrand hq
  have ht := tendsto_setIntegral_of_monotone (s := cutoffInterval)
    (fun n => (show MeasurableSet (cutoffInterval n) from measurableSet_Icc))
    monotone_cutoffInterval hi
  have hn := (tendsto_const_nhds (x := 1 / Real.sqrt Real.pi)).mul ht
  change Tendsto (fun n : ℕ => (1 / Real.sqrt Real.pi) *
    ∫ t in cutoffInterval n, multiplierIntegrand q t) atTop
    (𝓝 ((1 / Real.sqrt Real.pi) *
      ∫ t in ⋃ n, cutoffInterval n, multiplierIntegrand q t)) at hn
  rw [iUnion_cutoffInterval, integral_multiplierIntegrand hq] at hn
  simpa only [cutoffMultiplier, cutoffInterval] using hn

/-- Convergence on the same cutoff intervals for an arbitrary integrable function. -/
theorem tendsto_setIntegral_positiveTimeCutoff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℝ → E) (hF : IntegrableOn F (Set.Ioi (0 : ℝ)) volume) :
    Filter.Tendsto (fun n : ℕ =>
      ∫ t in Set.Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1), F t)
      Filter.atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ), F t)) := by
  have hi : IntegrableOn F (⋃ n : ℕ, cutoffInterval n) volume := by
    rw [iUnion_cutoffInterval]
    exact hF
  have ht : Filter.Tendsto
      (fun n : ℕ => ∫ t in cutoffInterval n, F t)
      Filter.atTop (𝓝 (∫ t in ⋃ n : ℕ, cutoffInterval n, F t)) :=
    tendsto_setIntegral_of_monotone
      (s := cutoffInterval) (fun _ => measurableSet_Icc)
      monotone_cutoffInterval hi
  rw [iUnion_cutoffInterval] at ht
  simpa only [cutoffInterval] using ht

end StrongCoupling.Analysis.Riesz
