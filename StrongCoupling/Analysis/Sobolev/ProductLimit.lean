module

public import MathPhys.Analysis.Fourier.Physical
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.OddCore
public import StrongCoupling.Analysis.Sobolev.ProductEstimate

/-!
# Identifying the limit of products of approximating tests

The multiplication bound gives Cauchy convergence in the graph. A common
subsequence recovering pointwise values identifies the zeroth coordinate.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open Filter
open scoped Topology
namespace StrongCoupling.Analysis.Sobolev

/-- Products of two convergent test sequences are Cauchy in Hᵐ for m ≥ 2. -/
theorem cauchySeq_ofTest_product {m : ℕ} (hm : 2 ≤ m)
    (f g : ℕ → Test) (u v : WeakSpace m)
    (hf : Tendsto (fun n => ofTest m (f n)) atTop (𝓝 u))
    (hg : Tendsto (fun n => ofTest m (g n)) atTop (𝓝 v)) :
    CauchySeq (fun n => ofTest m (Test.mul (f n) (g n))) := by
  let F := fun n => ofTest m (f n)
  let G := fun n => ofTest m (g n)
  let P := fun n => ofTest m (Test.mul (f n) (g n))
  let C := testProductConstant m
  have hb (n k : ℕ) : ‖P n - P k‖ ≤
      C * ‖F n - F k‖ * ‖G n‖ + C * ‖F k‖ * ‖G n - G k‖ := by
    change ‖ofTest m (Test.mul (f n) (g n)) -
      ofTest m (Test.mul (f k) (g k))‖ ≤ _
    rw [ofTest_product_difference]
    have h1 := test_product_norm_le hm
      (Test.add (f n) (Test.smul (-1) (f k))) (g n)
    have h2 := test_product_norm_le hm (f k)
      (Test.add (g n) (Test.smul (-1) (g k)))
    rw [ofTest_difference] at h1 h2
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have ht1 : Tendsto (fun p : ℕ × ℕ => p.1) atTop (atTop : Filter ℕ) := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_fst
  have ht2 : Tendsto (fun p : ℕ × ℕ => p.2) atTop (atTop : Filter ℕ) := by
    rw [← prod_atTop_atTop_eq]
    exact tendsto_snd
  have hf1 : Tendsto (fun p : ℕ × ℕ => F p.1) atTop (𝓝 u) := hf.comp ht1
  have hf2 : Tendsto (fun p : ℕ × ℕ => F p.2) atTop (𝓝 u) := hf.comp ht2
  have hg1 : Tendsto (fun p : ℕ × ℕ => G p.1) atTop (𝓝 v) := hg.comp ht1
  have hg2 : Tendsto (fun p : ℕ × ℕ => G p.2) atTop (𝓝 v) := hg.comp ht2
  have hzero : Tendsto (fun p : ℕ × ℕ =>
      C * ‖F p.1 - F p.2‖ * ‖G p.1‖ + C * ‖F p.2‖ * ‖G p.1 - G p.2‖)
      atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero, zero_mul, zero_add] using
      ((tendsto_const_nhds.mul (hf1.sub hf2).norm).mul hg1.norm).add
        ((tendsto_const_nhds.mul hf2.norm).mul (hg1.sub hg2).norm)
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  simpa only [dist_eq_norm] using
    squeeze_zero (fun p : ℕ × ℕ => norm_nonneg (P p.1 - P p.2))
      (fun p : ℕ × ℕ => hb p.1 p.2) hzero

/-- Completeness gives a graph limit, with the same multiplication
constant as on the compact core. -/
theorem exists_sobolev_compact_product_limit {m : ℕ} (hm : 2 ≤ m)
    (f g : ℕ → Test) (u v : WeakSpace m)
    (hf : Tendsto (fun n => ofTest m (f n)) atTop (𝓝 u))
    (hg : Tendsto (fun n => ofTest m (g n)) atTop (𝓝 v)) :
    ∃ w : WeakSpace m,
      Tendsto (fun n => ofTest m (Test.mul (f n) (g n)))
        atTop (𝓝 w) ∧
      ‖w‖ ≤ testProductConstant m * ‖u‖ * ‖v‖ := by
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_ofTest_product hm f g u v hf hg)
  refine ⟨w, hw, ?_⟩
  exact le_of_tendsto_of_tendsto hw.norm
    ((tendsto_const_nhds.mul hf.norm).mul hg.norm)
    (Eventually.of_forall (fun n => test_product_norm_le hm (f n) (g n)))

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter
open scoped Topology
namespace StrongCoupling.Analysis.Sobolev

theorem sobolev_product_limit_identification {m : ℕ}
    (f g : ℕ → Test) (u v w : WeakSpace m)
    (hf : Tendsto (fun n => ofTest m (f n)) atTop (𝓝 u))
    (hg : Tendsto (fun n => ofTest m (g n)) atTop (𝓝 v))
    (hw : Tendsto (fun n => ofTest m (Test.mul (f n) (g n)))
      atTop (𝓝 w)) :
    w.val (MultiIndex.zero m) =ᵐ[volume]
      (fun x => u.val (MultiIndex.zero m) x * v.val (MultiIndex.zero m) x) := by
  let L := coordinate m (MultiIndex.zero m)
  have hfu : Tendsto (fun n => Test.toLp 2 (f n)) atTop
      (𝓝 (u.val (MultiIndex.zero m))) := by
    have ht := (L.continuous.tendsto u).comp hf
    change Tendsto (fun n => (ofTest m (f n)).val (MultiIndex.zero m))
      atTop (𝓝 (u.val (MultiIndex.zero m))) at ht
    simpa only [ofTest_zeroth] using ht
  have hgv : Tendsto (fun n => Test.toLp 2 (g n)) atTop
      (𝓝 (v.val (MultiIndex.zero m))) := by
    have ht := (L.continuous.tendsto v).comp hg
    change Tendsto (fun n => (ofTest m (g n)).val (MultiIndex.zero m))
      atTop (𝓝 (v.val (MultiIndex.zero m))) at ht
    simpa only [ofTest_zeroth] using ht
  have hpw : Tendsto (fun n => Test.toLp 2 (Test.mul (f n) (g n)))
      atTop (𝓝 (w.val (MultiIndex.zero m))) := by
    have ht := (L.continuous.tendsto w).comp hw
    change Tendsto (fun n => (ofTest m (Test.mul (f n) (g n))).val
      (MultiIndex.zero m)) atTop (𝓝 (w.val (MultiIndex.zero m))) at ht
    simpa only [ofTest_zeroth] using ht
  let U : Fin 3 → ℕ → L²₃ := fun i n => match i.val with
    | 0 => Test.toLp 2 (f n)
    | 1 => Test.toLp 2 (g n)
    | _ => Test.toLp 2 (Test.mul (f n) (g n))
  let V : Fin 3 → L²₃ := fun i => match i.val with
    | 0 => u.val (MultiIndex.zero m)
    | 1 => v.val (MultiIndex.zero m)
    | _ => w.val (MultiIndex.zero m)
  let F : Fin 3 → ℕ → ℝ³ → ℂ := fun i n => match i.val with
    | 0 => (f n).val
    | 1 => (g n).val
    | _ => (Test.mul (f n) (g n)).val
  have hU (i : Fin 3) : Tendsto (U i) atTop (𝓝 (V i)) := by
    fin_cases i
    · exact hfu
    · exact hgv
    · exact hpw
  have hF (i : Fin 3) (n : ℕ) : F i n =ᵐ[volume] (U i n : ℝ³ → ℂ) := by
    fin_cases i
    · exact (Test.toLp_ae 2 (f n)).symm
    · exact (Test.toLp_ae 2 (g n)).symm
    · exact (Test.toLp_ae 2 (Test.mul (f n) (g n))).symm
  obtain ⟨σ, hσ, hae⟩ := exists_strictMono_tendsto_ae_finite_representatives
    (u := U) (v := V) (f := F) (g := fun i => (V i : ℝ³ → ℂ))
    hU hF (fun _ => Filter.EventuallyEq.rfl)
  filter_upwards [hae] with x hx
  have hu := hx (0 : Fin 3)
  have hv := hx (1 : Fin 3)
  have hp := hx (2 : Fin 3)
  change Tendsto (fun n => (f (σ n)).val x) atTop
    (𝓝 (u.val (MultiIndex.zero m) x)) at hu
  change Tendsto (fun n => (g (σ n)).val x) atTop
    (𝓝 (v.val (MultiIndex.zero m) x)) at hv
  change Tendsto (fun n => (Test.mul (f (σ n)) (g (σ n))).val x) atTop
    (𝓝 (w.val (MultiIndex.zero m) x)) at hp
  simp only [Test.mul_apply] at hp
  exact tendsto_nhds_unique hp (hu.mul hv)

end StrongCoupling.Analysis.Sobolev

end
