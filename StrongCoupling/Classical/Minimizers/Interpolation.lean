module

public import StrongCoupling.Classical.Functional.Polarization
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Vanishing of the optimal field

The exponent 12/5 interpolates between 2 and 10/3. Squaring the wave
function then gives the L^(6/5) input for the dual Sobolev estimate.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter
open scoped Topology
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

namespace StrongCoupling.Pekar

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma tenThirds_ofReal : ENNReal.ofReal (10 / 3 : ℝ) = (10 / 3 : ENNReal) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num
private lemma twelveFifths_ofReal : ENNReal.ofReal (12 / 5 : ℝ) = (12 / 5 : ENNReal) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num
private lemma sixFifths_ofReal : ENNReal.ofReal (6 / 5 : ℝ) = (6 / 5 : ENNReal) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

private local instance : Fact (1 ≤ (12 / 5 : ENNReal)) := ⟨by
  rw [← twelveFifths_ofReal]
  simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ 12 / 5 by norm_num)⟩
private local instance : Fact (1 ≤ (6 / 5 : ENNReal)) := ⟨by
  rw [← sixFifths_ofReal]
  simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ 6 / 5 by norm_num)⟩

private local instance : ENNReal.HolderTriple (ENNReal.ofReal (24 / 7 : ℝ))
    (ENNReal.ofReal (8 : ℝ)) (ENNReal.ofReal (12 / 5 : ℝ)) := ⟨by
  rw [← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 24 / 7),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 8),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 12 / 5),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  norm_num⟩

private lemma twelveFifths_enorm_interpolation (u : WeakSpace 1) :
    eLpNorm (u.val (MultiIndex.zero 1)) (12 / 5) volume ≤
      eLpNorm (u.val (MultiIndex.zero 1)) 2 volume ^ (7 / 12 : ℝ) *
        eLpNorm (u.val (MultiIndex.zero 1)) (10 / 3) volume ^ (5 / 12 : ℝ) := by
  let f := u.val (MultiIndex.zero 1)
  have hf := Lp.aestronglyMeasurable f
  have hh := eLpNorm_smul_le_mul_eLpNorm_of_pos
    (μ := (volume : Measure ℝ³)) (p := ENNReal.ofReal (24 / 7 : ℝ))
    (q := ENNReal.ofReal (8 : ℝ)) (r := ENNReal.ofReal (12 / 5 : ℝ))
    (φ := fun x => ‖f x‖ ^ (7 / 12 : ℝ))
    (f := fun x => ‖f x‖ ^ (5 / 12 : ℝ)) (by positivity)
  simp only [Pi.smul_def'] at hh
  have he : (fun x => (‖f x‖ ^ (7 / 12 : ℝ)) • (‖f x‖ ^ (5 / 12 : ℝ))) =
      (fun x => ‖f x‖) := by
    funext x
    change ‖f x‖ ^ (7 / 12 : ℝ) * ‖f x‖ ^ (5 / 12 : ℝ) = ‖f x‖
    rw [← Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by norm_num)]
    norm_num
  rw [he, twelveFifths_ofReal, eLpNorm_norm _ hf,
    eLpNorm_norm_rpow _ hf (by norm_num), eLpNorm_norm_rpow _ hf (by norm_num)] at hh
  have hp : ENNReal.ofReal (24 / 7 : ℝ) * ENNReal.ofReal (7 / 12 : ℝ) = 2 := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hq : ENNReal.ofReal (8 : ℝ) * ENNReal.ofReal (5 / 12 : ℝ) = (10 / 3 : ENNReal) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    convert tenThirds_ofReal using 1 ; norm_num
  simpa only [hp, hq] using hh

theorem memLp_twelveFifths_of_tenThirds (u : WeakSpace 1)
    (h10 : MemLp (u.val (MultiIndex.zero 1)) (10 / 3) volume) :
    MemLp (u.val (MultiIndex.zero 1)) (12 / 5) volume := by
  apply lt_of_le_of_lt (twelveFifths_enorm_interpolation u)
  exact ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (Lp.memLp _).eLpNorm_ne_top)
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) h10.eLpNorm_ne_top)

/-- Interpolation between L² and L^(10/3) at exponent 12/5. -/
theorem twelveFifths_interpolation (u : WeakSpace 1)
    (h10 : MemLp (u.val (MultiIndex.zero 1)) (10 / 3) volume) :
    lpNorm (u.val (MultiIndex.zero 1)) (12 / 5) volume ≤
      ‖u.val (MultiIndex.zero 1)‖ ^ (7 / 12 : ℝ) *
        lpNorm (u.val (MultiIndex.zero 1)) (10 / 3) volume ^ (5 / 12 : ℝ) := by
  have ht : eLpNorm (u.val (MultiIndex.zero 1)) 2 volume ^ (7 / 12 : ℝ) *
      eLpNorm (u.val (MultiIndex.zero 1)) (10 / 3) volume ^ (5 / 12 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (Lp.memLp _).eLpNorm_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) h10.eLpNorm_ne_top)
  have h := ENNReal.toReal_mono ht (twelveFifths_enorm_interpolation u)
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ← Lp.norm_def] at h
  exact h

/-- The squared-modulus density has the square of the L^(12/5) norm. -/
lemma norm_electronDensity_sixFifths (u : WeakSpace 1) :
    lpNorm (electronDensity u) (6 / 5) volume =
      lpNorm (u.val (MultiIndex.zero 1)) (12 / 5) volume ^ 2 := by
  have h := eLpNorm_norm_rpow (p := (6 / 5 : ENNReal))
    (u.val (MultiIndex.zero 1)) (Lp.aestronglyMeasurable _) (by norm_num : (0 : ℝ) < 2)
  have hp : (6 / 5 : ENNReal) * ENNReal.ofReal (2 : ℝ) = (12 / 5 : ENNReal) := by
    rw [← sixFifths_ofReal, ← ENNReal.ofReal_mul (by norm_num)]
    convert twelveFifths_ofReal using 1 ; norm_num
  rw [hp] at h
  simp only [Real.rpow_two] at h
  have hr := congrArg ENNReal.toReal h
  rw [← ENNReal.toReal_rpow, Real.rpow_two] at hr
  exact hr

lemma norm_optimalField_le_twelveFifths (u : WeakSpace 1) :
    ‖optimalField u‖ ≤ (4 / Real.sqrt 3) *
      lpNorm (u.val (MultiIndex.zero 1)) (12 / 5) volume ^ 2 := by
  let ρ := electronDensity u
  have hρ := memLp_electronDensity_sixFifths u
  have he : eLpNorm (fun x => (ρ x : ℂ)) (6 / 5) volume = eLpNorm ρ (6 / 5) volume :=
    eLpNorm_congr_norm_ae hρ.ofReal.aestronglyMeasurable hρ.aestronglyMeasurable
      (Eventually.of_forall fun x => by simp)
  have h := dualSobolevOperator_norm_le
    (hρ.ofReal (K := ℂ) |>.toLp (fun x => (ρ x : ℂ)))
  rw [← optimalField_eq_dualSobolevOperator u] at h
  rw [Lp.norm_toLp, he] at h
  change ‖optimalField u‖ ≤ (4 / Real.sqrt 3) * lpNorm (electronDensity u) (6 / 5) volume at h
  rwa [norm_electronDensity_sixFifths] at h

/-- Vanishing of the L^(10/3) norm implies vanishing of the optimal field. -/
theorem vanishing_interpolation (u : ℕ → WeakSpace 1) {B : ℝ}
    (_hB : 0 ≤ B) (hb : ∀ n, ‖(u n).val (MultiIndex.zero 1)‖ ≤ B)
    (h10 : ∀ n, MemLp ((u n).val (MultiIndex.zero 1)) (10 / 3) volume)
    (ht : Tendsto (fun n => lpNorm ((u n).val (MultiIndex.zero 1)) (10 / 3) volume)
      atTop (𝓝 0)) :
    Tendsto (fun n => lpNorm ((u n).val (MultiIndex.zero 1)) (12 / 5) volume) atTop (𝓝 0) ∧
      Tendsto (fun n => ‖optimalField (u n)‖ ^ 2) atTop (𝓝 0) := by
  have hr : Tendsto (fun n => lpNorm ((u n).val (MultiIndex.zero 1)) (10 / 3) volume ^
      (5 / 12 : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 5 / 12)).tendsto 0).comp ht
  have htwelve : Tendsto (fun n => lpNorm ((u n).val (MultiIndex.zero 1)) (12 / 5) volume)
      atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => lpNorm_nonneg) (fun n =>
      (twelveFifths_interpolation (u n) (h10 n)).trans
        (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (norm_nonneg _) (hb n) (by norm_num))
          (Real.rpow_nonneg lpNorm_nonneg (5 / 12 : ℝ))))
    simpa using (tendsto_const_nhds (x := B ^ (7 / 12 : ℝ))).mul hr
  refine ⟨htwelve, ?_⟩
  have hfield : Tendsto (fun n => ‖optimalField (u n)‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => norm_optimalField_le_twelveFifths (u n))
    simpa using (tendsto_const_nhds (x := 4 / Real.sqrt 3)).mul (htwelve.pow 2)
  simpa using hfield.pow 2

/-- The L^(12/5) conclusion is a norm statement about canonical Lp classes. -/
theorem vanishing_twelveFifths_classes (u : ℕ → WeakSpace 1) {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ n, ‖(u n).val (MultiIndex.zero 1)‖ ≤ B)
    (h10 : ∀ n, MemLp ((u n).val (MultiIndex.zero 1)) (10 / 3) volume)
    (ht : Tendsto (fun n => lpNorm ((u n).val (MultiIndex.zero 1)) (10 / 3) volume)
      atTop (𝓝 0)) :
    Tendsto (fun n => ‖(memLp_twelveFifths_of_tenThirds (u n) (h10 n)).toLp
      ((u n).val (MultiIndex.zero 1))‖) atTop (𝓝 0) := by
  simpa only [Lp.norm_toLp, toReal_eLpNorm] using
    (vanishing_interpolation u hB hb h10 ht).1

end StrongCoupling.Pekar
