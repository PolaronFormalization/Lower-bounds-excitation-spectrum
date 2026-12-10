module

public import StrongCoupling.Classical.Functional.Polarization
public import StrongCoupling.Analysis.Sobolev.Cutoff
public import Mathlib.MeasureTheory.Function.Holder

/-!
# Decay of the mixed field

Multiplication by a fixed L³ function upgrades local L² convergence to
global L^(6/5) convergence for L²-bounded sequences. The dual Sobolev
operator then gives convergence of the mixed field in L².
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

namespace StrongCoupling.Pekar

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

private lemma sixFifths_coe : ((6 / 5 : ℝ≥0) : ℝ≥0∞) = (6 / 5 : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0)]
  norm_num
local instance crossTermBound : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance crossTermExponent : Fact (1 ≤ (6 / 5 : ℝ≥0∞)) := ⟨by
  rw [← sixFifths_coe]
  exact_mod_cast (show (1 : ℝ≥0) ≤ 6 / 5 by
    exact_mod_cast (show (1 : ℝ) ≤ 6 / 5 by norm_num))⟩
local instance crossTermHolder : ENNReal.HolderTriple 3 2 (6 / 5) := by
  constructor
  rw [← sixFifths_coe]
  have h2 : ((2 : ℝ≥0) : ℝ≥0∞) = 2 := by norm_num
  have h3 : ((3 : ℝ≥0) : ℝ≥0∞) = 3 := by norm_num
  rw [← h2, ← h3, ← ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0),
    ← ENNReal.coe_inv (by norm_num : (3 : ℝ≥0) ≠ 0),
    ← ENNReal.coe_inv (by norm_num : (6 / 5 : ℝ≥0) ≠ 0), ← ENNReal.coe_add]
  congr 1
  norm_num

private lemma crossTail_sum_bound (x a b e δ : ℝ)
    (hx : x ≤ a + b) (ha : a ≤ e) (hb : b < δ / 2) (he : e + δ / 2 < δ) :
    x < δ := by linarith

/-- If the fixed L³ coefficient vanishes outside a measurable set, the global
product norm agrees with the norm for the restricted measure. -/
lemma lp_product_norm_eq_restrict_of_support
    (f : Lp ℂ 3 (volume : Measure ℝ³)) (r : L²₃)
    (s : Set ℝ³) (hs : MeasurableSet s)
    (hf : ∀ᵐ x ∂volume, x ∉ s → f x = 0) :
    ‖(f • r : Lp ℂ (6 / 5) volume)‖ =
      ‖(LpToLpRestrictCLM ℝ³ ℂ ℂ volume 3 s f •
          LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 s r :
        Lp ℂ (6 / 5) ((volume : Measure ℝ³).restrict s))‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  apply congrArg ENNReal.toReal
  calc
    _ = eLpNorm (s.indicator (fun x => f x • r x)) (6 / 5) volume := by
      apply eLpNorm_congr_ae
      filter_upwards [Lp.coeFn_lpSMul (r := (6 / 5 : ℝ≥0∞)) f r, hf] with x hp hz
      change (f • r : Lp ℂ (6 / 5) volume) x = f x • r x at hp
      rw [hp]
      by_cases hx : x ∈ s
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, hz hx, zero_smul]
    _ = eLpNorm (fun x => f x • r x) (6 / 5)
        ((volume : Measure ℝ³).restrict s) :=
      eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet
    _ = _ := by
      apply eLpNorm_congr_ae
      filter_upwards [Lp.coeFn_lpSMul (r := (6 / 5 : ℝ≥0∞))
          (LpToLpRestrictCLM ℝ³ ℂ ℂ volume 3 s f)
          (LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 s r),
        LpToLpRestrictCLM_coeFn ℂ s f, LpToLpRestrictCLM_coeFn ℂ s r] with x hp hsf hsr
      exact (hp.trans (congrArg₂ (fun z w : ℂ => z • w) hsf hsr)).symm

/-- A fixed L³ cutoff coefficient converts local strong L² convergence
to global strong L^(6/5) product convergence. -/
theorem cutoffLp_product_tendsto_zero
    (f : Lp ℂ 3 (volume : Measure ℝ³))
    (r : ℕ → L²₃) (R : ℝ) (hR : 0 < R)
    (hr : Tendsto (fun k => LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2
      (Metric.closedBall 0 (2 * R)) (r k)) atTop (𝓝 0)) :
    Tendsto (fun k => (cutoffLp 3 R f • r k : Lp ℂ (6 / 5) volume)) atTop (𝓝 0) := by
  let s := Metric.closedBall (0 : ℝ³) (2 * R)
  have hs : MeasurableSet s := Metric.isClosed_closedBall.measurableSet
  have hsup : ∀ᵐ x ∂volume, x ∉ s → cutoffLp 3 R f x = 0 := by
    filter_upwards [cutoffLp_ae 3 R f] with x hx
    intro hout
    rw [hx]
    exact image_eq_zero_of_notMem_tsupport (fun h => hout (cutoffRepresentative_support hR f h))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun k => (lp_product_norm_eq_restrict_of_support (cutoffLp 3 R f) (r k) s hs hsup).le.trans
      (Lp.norm_smul_le (r := (6 / 5 : ℝ≥0∞)) _ _))
  simpa only [norm_zero, mul_zero] using
    hr.norm.const_mul ‖LpToLpRestrictCLM ℝ³ ℂ ℂ volume 3 s (cutoffLp 3 R f)‖

/-- A fixed L³ coefficient times a globally
L²-bounded, locally L²-null sequence tends strongly to zero in L^(6/5). -/
theorem lp_three_mul_local_l2_tendsto_zero
    (f : Lp ℂ 3 (volume : Measure ℝ³)) (r : ℕ → L²₃)
    (M : ℝ) (hb : ∀ k, ‖r k‖ ≤ M)
    (hr : ∀ B : ℝ, 0 < B → Tendsto (fun k =>
      LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 (Metric.closedBall 0 B) (r k))
        atTop (𝓝 0)) :
    Tendsto (fun k => (f • r k : Lp ℂ (6 / 5) volume)) atTop (𝓝 0) := by
  have hM : 0 ≤ M := (norm_nonneg (r 0)).trans (hb 0)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun k => ha.trans_le (norm_nonneg _))
  · intro δ hδ
    let η := δ / (2 * (M + 1))
    have hη : 0 < η := div_pos hδ (by positivity)
    obtain ⟨N, hN⟩ := ((norm_cutoffLp_sub_tendsto 3 (by norm_num) f).eventually
      (gt_mem_nhds hη)).exists
    let R : ℝ := (N : ℝ) + 1
    have hR : 0 < R := by dsimp [R]; positivity
    let q := cutoffLp 3 R f
    have herror : ‖f - q‖ ≤ η := by
      rw [norm_sub_rev]
      exact hN.le
    have hlocal := cutoffLp_product_tendsto_zero f r R hR (hr (2 * R) (by positivity))
    have hlocal' : ∀ᶠ k in atTop, ‖(q • r k : Lp ℂ (6 / 5) volume)‖ < δ / 2 := by
      simpa only [norm_zero] using hlocal.norm.eventually
        (gt_mem_nhds (by simpa only [norm_zero] using half_pos hδ))
    filter_upwards [hlocal'] with k hk
    have hsplit : (f • r k : Lp ℂ (6 / 5) volume) = (f - q) • r k + q • r k := by
      rw [← Lp.smul_add (r := (6 / 5 : ℝ≥0∞))]
      congr 1
      abel
    have hsmall : η * M + δ / 2 < δ := by
      have he : η * (M + 1) = δ / 2 := by
        dsimp [η]
        field_simp [(show M + 1 ≠ 0 by linarith)]
      nlinarith
    have hmul : ‖((f - q) • r k : Lp ℂ (6 / 5) volume)‖ ≤ ‖f - q‖ * ‖r k‖ :=
      Lp.norm_smul_le (r := (6 / 5 : ℝ≥0∞)) (f - q) (r k)
    have hbound : ‖((f - q) • r k : Lp ℂ (6 / 5) volume)‖ ≤ η * M :=
      hmul.trans (mul_le_mul herror (hb k) (norm_nonneg _) hη.le)
    have htriangle : ‖(f • r k : Lp ℂ (6 / 5) volume)‖ ≤
        ‖((f - q) • r k : Lp ℂ (6 / 5) volume)‖ + ‖(q • r k : Lp ℂ (6 / 5) volume)‖ := by
      rw [hsplit]
      exact norm_add_le _ _
    exact crossTail_sum_bound ‖(f • r k : Lp ℂ (6 / 5) volume)‖
      ‖((f - q) • r k : Lp ℂ (6 / 5) volume)‖ ‖(q • r k : Lp ℂ (6 / 5) volume)‖
      (η * M) δ htriangle hbound hk hsmall

/-- Local L² convergence and a global L² bound force the mixed density to zero. -/
theorem crossDensity_local_l2_tendsto_zero
    (u : WeakSpace 1) (r : ℕ → WeakSpace 1)
    (M : ℝ) (hb : ∀ k, ‖(r k).val (MultiIndex.zero 1)‖ ≤ M)
    (hr : ∀ B : ℝ, 0 < B → Tendsto (fun k =>
      LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 (Metric.closedBall 0 B)
        ((r k).val (MultiIndex.zero 1))) atTop (𝓝 0)) :
    Tendsto (fun k => (crossDensity_memLp_sixFifths u (r k)).toLp
      (crossDensity u (r k))) atTop (𝓝 0) := by
  let f := star ((memLp_three_of_interpolation u).toLp (u.val (MultiIndex.zero 1)))
  have hp := lp_three_mul_local_l2_tendsto_zero f
    (fun k => (r k).val (MultiIndex.zero 1)) M hb hr
  have hlim := ((Complex.reCLM.compLpL (6 / 5) (volume : Measure ℝ³)).continuous.tendsto 0).comp hp
  have he (k : ℕ) : Complex.reCLM.compLpL (6 / 5) volume
      (f • (r k).val (MultiIndex.zero 1) : Lp ℂ (6 / 5) volume) =
      (crossDensity_memLp_sixFifths u (r k)).toLp (crossDensity u (r k)) := by
    apply Lp.ext
    filter_upwards [Complex.reCLM.coeFn_compLpL (p := (6 / 5)) (μ := volume)
        (f • (r k).val (MultiIndex.zero 1) : Lp ℂ (6 / 5) volume),
      Lp.coeFn_lpSMul (r := (6 / 5 : ℝ≥0∞)) f ((r k).val (MultiIndex.zero 1)),
      Lp.coeFn_star ((memLp_three_of_interpolation u).toLp (u.val (MultiIndex.zero 1))),
      (memLp_three_of_interpolation u).coeFn_toLp,
      (crossDensity_memLp_sixFifths u (r k)).coeFn_toLp] with x hre hmul hstar hu hcross
    change _ = (crossDensity u (r k)) x at hcross
    rw [hre, hcross]
    change ((f • (r k).val (MultiIndex.zero 1) : Lp ℂ (6 / 5) volume) x).re =
      (star (u.val (MultiIndex.zero 1) x) * (r k).val (MultiIndex.zero 1) x).re
    change (f • (r k).val (MultiIndex.zero 1) : Lp ℂ (6 / 5) volume) x =
      f x • (r k).val (MultiIndex.zero 1) x at hmul
    change f x = star (((memLp_three_of_interpolation u).toLp (u.val (MultiIndex.zero 1))) x) at hstar
    rw [hmul, hstar, hu, smul_eq_mul]
  simpa only [Function.comp_def, he, map_zero] using hlim

theorem crossDensityField_tendsto_zero_of_local_l2
    (u : WeakSpace 1) (r : ℕ → WeakSpace 1)
    (M : ℝ) (hb : ∀ k, ‖(r k).val (MultiIndex.zero 1)‖ ≤ M)
    (hr : ∀ R : ℝ, 0 < R → Tendsto (fun k =>
      LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 (Metric.closedBall 0 R)
        ((r k).val (MultiIndex.zero 1))) atTop (𝓝 0)) :
    Tendsto (fun k => crossDensityField u (r k)) atTop (𝓝 0) := by
  let d (k : ℕ) := (crossDensity_memLp_sixFifths u (r k)).toLp
    (crossDensity u (r k))
  have hreal := crossDensity_local_l2_tendsto_zero u r M hb hr
  have hcast := ((Complex.ofRealCLM.compLpL (6 / 5)
    (volume : Measure ℝ³)).continuous.tendsto 0).comp hreal
  have hfield := (dualSobolevOperator.continuous.tendsto 0).comp hcast
  have he (k : ℕ) : dualSobolevOperator
      (Complex.ofRealCLM.compLpL (6 / 5) volume (d k)) = crossDensityField u (r k) := by
    change dualSobolevOperator (Complex.ofRealCLM.compLpL (6 / 5) volume (d k)) =
      dualSobolevOperator
        ((crossDensity_memLp_sixFifths u (r k)).ofReal (K := ℂ)
            |>.toLp (fun x => (crossDensity u (r k) x : ℂ)))
    apply congrArg dualSobolevOperator
    apply Lp.ext
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL (p := (6 / 5)) (μ := volume) (d k),
      (crossDensity_memLp_sixFifths u (r k)).coeFn_toLp,
      ((crossDensity_memLp_sixFifths u (r k)).ofReal (K := ℂ)).coeFn_toLp]
        with x hc hr ht
    change Complex.ofRealCLM.compLpL (6 / 5) volume (d k) x = ((d k x : ℝ) : ℂ) at hc
    change d k x = crossDensity u (r k) x at hr
    exact hc.trans ((congrArg (fun t : ℝ => (t : ℂ)) hr).trans ht.symm)
  have ht : Tendsto (fun k => dualSobolevOperator
      (Complex.ofRealCLM.compLpL (6 / 5) volume (d k))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero] using hfield
  exact ht.congr' (Eventually.of_forall he)

end StrongCoupling.Pekar
