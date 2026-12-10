module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FunProp
public import StrongCoupling.Analysis.Sobolev.LineEstimate

/-!
# The three-dimensional Loomis–Whitney estimate

Use the three line estimates and Tonelli’s theorem in Euclidean coordinates to bound
the three-halves moment.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

open MeasureTheory
open scoped ENNReal

namespace StrongCoupling.Analysis.Sobolev

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  (μ : Measure X) (ν : Measure Y) (κ : Measure Z)
  [SFinite μ] [SFinite ν] [SFinite κ]

/-- The exact two-Cauchy--Schwarz pair-profile bound, valid also when an integral is infinite. -/
theorem lintegral_loomisWhitney_three
    (A : Y × Z → ℝ≥0∞) (B : X × Z → ℝ≥0∞) (C : X × Y → ℝ≥0∞)
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C) :
    (∫⁻ z, ∫⁻ y, ∫⁻ x, (A (y, z) * B (x, z) * C (x, y)) ^ (1 / 2 : ℝ) ∂μ ∂ν ∂κ) ≤
      (∫⁻ z, ∫⁻ y, A (y, z) ∂ν ∂κ) ^ (1 / 2 : ℝ) *
        (∫⁻ z, ∫⁻ x, B (x, z) ∂μ ∂κ) ^ (1 / 2 : ℝ) *
        (∫⁻ y, ∫⁻ x, C (x, y) ∂μ ∂ν) ^ (1 / 2 : ℝ) := by
  let b (z : Z) := ∫⁻ x, B (x, z) ∂μ
  let c (y : Y) := ∫⁻ x, C (x, y) ∂μ
  have hb : Measurable b := hB.lintegral_prod_left'
  have hc : Measurable c := hC.lintegral_prod_left'
  have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hPow : Measurable (fun r : ℝ≥0∞ => r ^ (1 / 2 : ℝ)) :=
    (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).measurable
  have hfirst (y : Y) (z : Z) :
      (∫⁻ x, (A (y, z) * B (x, z) * C (x, y)) ^ (1 / 2 : ℝ) ∂μ) ≤
        A (y, z) ^ (1 / 2 : ℝ) * (b z * c y) ^ (1 / 2 : ℝ) := by
    have hBx : Measurable (fun x : X => B (x, z)) :=
      hB.comp (measurable_id.prodMk measurable_const)
    have hCx : Measurable (fun x : X => C (x, y)) :=
      hC.comp (measurable_id.prodMk measurable_const)
    have hcs : (∫⁻ x, B (x, z) ^ (1 / 2 : ℝ) * C (x, y) ^ (1 / 2 : ℝ) ∂μ) ≤
        b z ^ (1 / 2 : ℝ) * c y ^ (1 / 2 : ℝ) :=
      ENNReal.lintegral_mul_norm_pow_le hBx.aemeasurable hCx.aemeasurable hh hh (by norm_num)
    calc
      _ = A (y, z) ^ (1 / 2 : ℝ) *
          ∫⁻ x, B (x, z) ^ (1 / 2 : ℝ) * C (x, y) ^ (1 / 2 : ℝ) ∂μ := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hh, mul_assoc]
        exact lintegral_const_mul (A (y, z) ^ (1 / 2 : ℝ))
          ((hPow.comp hBx).mul (hPow.comp hCx))
      _ ≤ A (y, z) ^ (1 / 2 : ℝ) * (b z ^ (1 / 2 : ℝ) * c y ^ (1 / 2 : ℝ)) :=
        mul_le_mul' le_rfl hcs
      _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ hh]
  have hBC : Measurable (fun p : Y × Z => b p.2 * c p.1) :=
    (hb.comp measurable_snd).mul (hc.comp measurable_fst)
  have hF : Measurable (fun p : Y × Z =>
      A p ^ (1 / 2 : ℝ) * (b p.2 * c p.1) ^ (1 / 2 : ℝ)) :=
    (hPow.comp hA).mul (hPow.comp hBC)
  have hfactor : (∫⁻ p : Y × Z, b p.2 * c p.1 ∂ν.prod κ) =
      (∫⁻ z, b z ∂κ) * (∫⁻ y, c y ∂ν) := by
    calc
      _ = ∫⁻ p : Y × Z, c p.1 * b p.2 ∂ν.prod κ := by
        apply lintegral_congr
        intro p
        exact mul_comm _ _
      _ = (∫⁻ y, c y ∂ν) * (∫⁻ z, b z ∂κ) :=
        lintegral_prod_mul hc.aemeasurable hb.aemeasurable
      _ = _ := mul_comm _ _
  calc
    _ ≤ ∫⁻ z, ∫⁻ y,
        A (y, z) ^ (1 / 2 : ℝ) * (b z * c y) ^ (1 / 2 : ℝ) ∂ν ∂κ :=
      lintegral_mono (fun z => lintegral_mono (fun y => hfirst y z))
    _ = ∫⁻ p : Y × Z,
        A p ^ (1 / 2 : ℝ) * (b p.2 * c p.1) ^ (1 / 2 : ℝ) ∂ν.prod κ :=
      (lintegral_prod_symm _ hF.aemeasurable).symm
    _ ≤ (∫⁻ p : Y × Z, A p ∂ν.prod κ) ^ (1 / 2 : ℝ) *
        (∫⁻ p : Y × Z, b p.2 * c p.1 ∂ν.prod κ) ^ (1 / 2 : ℝ) :=
      ENNReal.lintegral_mul_norm_pow_le hA.aemeasurable hBC.aemeasurable hh hh (by norm_num)
    _ = _ := by
      rw [lintegral_prod_symm A hA.aemeasurable, hfactor, ENNReal.mul_rpow_of_nonneg _ _ hh]
      exact (mul_assoc _ _ _).symm

end StrongCoupling.Analysis.Sobolev

open MeasureTheory
open scoped Topology
namespace StrongCoupling.Analysis.Sobolev

/-- Three ordinary scalar coordinates bundled in the Euclidean carrier. -/
def euclideanTripleEquiv : (ℝ × (ℝ × ℝ)) ≃ᵐ ℝ³ where
  toFun t := WithLp.toLp 2 ![t.1, t.2.1, t.2.2]
  invFun p := (p 0, (p 1, p 2))
  left_inv t := by rcases t with ⟨r, u, θ⟩; rfl
  right_inv p := by ext i; fin_cases i <;> rfl
  measurable_toFun := by
    apply Continuous.measurable
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i <;> fun_prop
  measurable_invFun :=
    (EuclideanSpace.proj 0 : ℝ³ →L[ℝ] ℝ).continuous.measurable.prodMk
      ((EuclideanSpace.proj 1 : ℝ³ →L[ℝ] ℝ).continuous.measurable.prodMk
        (EuclideanSpace.proj 2 : ℝ³ →L[ℝ] ℝ).continuous.measurable)

@[simp] lemma euclideanTripleEquiv_apply_zero (t : ℝ × (ℝ × ℝ)) :
    euclideanTripleEquiv t 0 = t.1 := rfl

@[simp] lemma euclideanTripleEquiv_apply_one (t : ℝ × (ℝ × ℝ)) :
    euclideanTripleEquiv t 1 = t.2.1 := rfl

@[simp] lemma euclideanTripleEquiv_apply_two (t : ℝ × (ℝ × ℝ)) :
    euclideanTripleEquiv t 2 = t.2.2 := rfl

lemma measurePreserving_euclideanTripleEquiv :
    MeasurePreserving euclideanTripleEquiv
      (volume : Measure (ℝ × (ℝ × ℝ))) (volume : Measure ℝ³) := by
  have hfirst := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have hsecond := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ))
  have hcoords : MeasurePreserving (fun p : Fin 3 → ℝ => (p 0, (p 1, p 2)))
      (volume : Measure (Fin 3 → ℝ)) (volume : Measure (ℝ × (ℝ × ℝ))) := by
    convert hsecond.comp hfirst using 1
    funext p
    rfl
  have hback : MeasurePreserving euclideanTripleEquiv.symm
      (volume : Measure ℝ³) (volume : Measure (ℝ × (ℝ × ℝ))) := by
    convert hcoords.comp (PiLp.volume_preserving_ofLp (Fin 3)) using 1
    funext p
    rfl
  simpa only [MeasurableEquiv.symm_symm] using
    (MeasurePreserving.symm euclideanTripleEquiv.symm hback)


end StrongCoupling.Analysis.Sobolev

open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace StrongCoupling.Analysis.Sobolev

abbrev triplePoint (x y z : ℝ) : ℝ³ :=
  euclideanTripleEquiv (x, (y, z))

private lemma triple_line_zero (j : Fin 3) (x y z t : ℝ) :
    triplePoint (if j = 0 then 0 else x) (if j = 1 then 0 else y)
      (if j = 2 then 0 else z) + t • axis j =
    triplePoint (if j = 0 then t else x) (if j = 1 then t else y)
      (if j = 2 then t else z) := by
  ext i
  fin_cases j <;> fin_cases i <;>
    simp [triplePoint, axis]

/-- Tonelli through the already proved measure-preserving coordinate identification. -/
lemma lintegral_triplePoint (F : ℝ³ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p, F p) = ∫⁻ x : ℝ, ∫⁻ y : ℝ, ∫⁻ z : ℝ, F (triplePoint x y z) := by
  have ht : Measurable (fun p : ℝ × (ℝ × ℝ) => F (euclideanTripleEquiv p)) :=
    hF.comp euclideanTripleEquiv.measurable
  rw [← measurePreserving_euclideanTripleEquiv.lintegral_comp hF]
  change (∫⁻ p : ℝ × (ℝ × ℝ), F (euclideanTripleEquiv p)
    ∂(volume.prod (volume.prod volume))) = _
  rw [lintegral_prod _ ht.aemeasurable]
  apply lintegral_congr
  intro x
  exact lintegral_prod _ ((ht.comp (measurable_const.prodMk measurable_id)).aemeasurable)

lemma lintegral_triplePoint_xzy (F : ℝ³ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x : ℝ, ∫⁻ z : ℝ, ∫⁻ y : ℝ, F (triplePoint x y z)) = ∫⁻ p, F p := by
  rw [lintegral_triplePoint F hF]
  apply lintegral_congr
  intro x
  apply lintegral_lintegral_swap
  exact (hF.comp (euclideanTripleEquiv.measurable.comp (by fun_prop))).aemeasurable

lemma lintegral_triplePoint_yzx (F : ℝ³ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ y : ℝ, ∫⁻ z : ℝ, ∫⁻ x : ℝ, F (triplePoint x y z)) = ∫⁻ p, F p := by
  have ht : Measurable (fun p : ℝ × (ℝ × ℝ) => F (euclideanTripleEquiv p)) :=
    hF.comp euclideanTripleEquiv.measurable
  have hm : Measurable (fun p : ℝ × ℝ => ∫⁻ x : ℝ, F (euclideanTripleEquiv (x, p))) :=
    ht.lintegral_prod_left'
  calc
    _ = ∫⁻ p : ℝ × ℝ, ∫⁻ x : ℝ, F (euclideanTripleEquiv (x, p)) :=
      (lintegral_prod _ hm.aemeasurable).symm
    _ = ∫⁻ p : ℝ × (ℝ × ℝ), F (euclideanTripleEquiv p) :=
      (lintegral_prod_symm _ ht.aemeasurable).symm
    _ = _ := measurePreserving_euclideanTripleEquiv.lintegral_comp hF

/-- The coordinate derivative's nonnegative measurable norm profile. -/
def testDerivativeNorm (φ : Test) (j : Fin 3)
    (p : ℝ³) : ℝ≥0∞ :=
  ‖(Test.coordinateDerivative j φ).val p‖ₑ

lemma measurable_testDerivativeNorm (φ : Test) (j : Fin 3) :
    Measurable (testDerivativeNorm φ j) :=
  (Test.coordinateDerivative j φ).val.continuous.measurable.eNorm

def testPair0 (φ : Test) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ t : ℝ, testDerivativeNorm φ 0 (triplePoint t p.1 p.2)
def testPair1 (φ : Test) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ t : ℝ, testDerivativeNorm φ 1 (triplePoint p.1 t p.2)
def testPair2 (φ : Test) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ t : ℝ, testDerivativeNorm φ 2 (triplePoint p.1 p.2 t)

lemma measurable_testPair0 (φ : Test) : Measurable (testPair0 φ) :=
  ((measurable_testDerivativeNorm φ 0).comp euclideanTripleEquiv.measurable).lintegral_prod_left'
lemma measurable_testPair1 (φ : Test) : Measurable (testPair1 φ) := by
  change Measurable (fun p : ℝ × ℝ => ∫⁻ t : ℝ,
    testDerivativeNorm φ 1 (euclideanTripleEquiv (p.1, (t, p.2))))
  have h : Measurable (fun q : ℝ × (ℝ × ℝ) =>
      testDerivativeNorm φ 1 (euclideanTripleEquiv (q.2.1, (q.1, q.2.2)))) :=
    (measurable_testDerivativeNorm φ 1).comp
      (euclideanTripleEquiv.measurable.comp (by fun_prop))
  exact h.lintegral_prod_left' 
lemma measurable_testPair2 (φ : Test) : Measurable (testPair2 φ) := by
  change Measurable (fun p : ℝ × ℝ => ∫⁻ t : ℝ,
    testDerivativeNorm φ 2 (euclideanTripleEquiv (p.1, (p.2, t))))
  have h : Measurable (fun q : ℝ × (ℝ × ℝ) =>
      testDerivativeNorm φ 2 (euclideanTripleEquiv (q.2.1, (q.2.2, q.1)))) :=
    (measurable_testDerivativeNorm φ 2).comp
      (euclideanTripleEquiv.measurable.comp (by fun_prop))
  exact h.lintegral_prod_left' 

private lemma compact_line_eNorm_bound (φ : Test) (j : Fin 3)
    (p : ℝ³) (t : ℝ) :
    ‖φ.val (p + t • axis j)‖ₑ ≤
      ∫⁻ s : ℝ, testDerivativeNorm φ j (p + s • axis j) := by
  have h := (compact_coordinate_line_contDiff φ j p).norm_apply_le_integral_norm_deriv_of_compactSupport
    (compact_coordinate_line_hasCompactSupport φ j p) t
  simp_rw [compact_coordinate_line_deriv φ j p] at h
  have he := ENNReal.ofReal_le_ofReal h
  rw [ofReal_integral_norm_eq_lintegral_eNorm (integrable_compact_coordinate_line_derivative φ j p)] at he
  simpa only [ofReal_norm, testDerivativeNorm, Test.coordinateDerivative_apply] using he

lemma test_pair_bounds (φ : Test) (x y z : ℝ) :
    ‖φ.val (triplePoint x y z)‖ₑ ≤ testPair0 φ (y, z) ∧
    ‖φ.val (triplePoint x y z)‖ₑ ≤ testPair1 φ (x, z) ∧
    ‖φ.val (triplePoint x y z)‖ₑ ≤ testPair2 φ (x, y) := by
  constructor
  · have hl (t : ℝ) : triplePoint 0 y z + t • axis 0 = triplePoint t y z := by
      simpa using triple_line_zero 0 0 y z t
    simpa only [hl, testPair0] using
      compact_line_eNorm_bound φ 0 (triplePoint 0 y z) x
  constructor
  · have hl (t : ℝ) : triplePoint x 0 z + t • axis 1 = triplePoint x t z := by
      simpa using triple_line_zero 1 x 0 z t
    simpa only [hl, testPair1] using
      compact_line_eNorm_bound φ 1 (triplePoint x 0 z) y
  · have hl (t : ℝ) : triplePoint x y 0 + t • axis 2 = triplePoint x y t := by
      simpa using triple_line_zero 2 x y 0 t
    simpa only [hl, testPair2] using
      compact_line_eNorm_bound φ 2 (triplePoint x y 0) z

lemma testPair0_total (φ : Test) :
    (∫⁻ y : ℝ, ∫⁻ z : ℝ, testPair0 φ (y, z)) =
      ∫⁻ p, testDerivativeNorm φ 0 p :=
  lintegral_triplePoint_yzx _ (measurable_testDerivativeNorm φ 0)
lemma testPair1_total (φ : Test) :
    (∫⁻ x : ℝ, ∫⁻ z : ℝ, testPair1 φ (x, z)) =
      ∫⁻ p, testDerivativeNorm φ 1 p :=
  lintegral_triplePoint_xzy _ (measurable_testDerivativeNorm φ 1)
lemma testPair2_total (φ : Test) :
    (∫⁻ x : ℝ, ∫⁻ y : ℝ, testPair2 φ (x, y)) =
      ∫⁻ p, testDerivativeNorm φ 2 p :=
  (lintegral_triplePoint _ (measurable_testDerivativeNorm φ 2)).symm

/-- The exact compact-test `3/2` integral inequality, before any real-power conversion to an `Lp` norm. -/
theorem test_three_halves_integral (φ : Test) :
    (∫⁻ p : ℝ³, ‖φ.val p‖ₑ ^ (3 / 2 : ℝ)) ≤
      (∫⁻ p, testDerivativeNorm φ 0 p) ^ (1 / 2 : ℝ) *
        (∫⁻ p, testDerivativeNorm φ 1 p) ^ (1 / 2 : ℝ) *
        (∫⁻ p, testDerivativeNorm φ 2 p) ^ (1 / 2 : ℝ) := by
  have hm : Measurable (fun p : ℝ³ => ‖φ.val p‖ₑ ^ (3 / 2 : ℝ)) :=
    (ENNReal.continuous_rpow_const (y := (3 / 2 : ℝ))).measurable.comp φ.val.continuous.measurable.eNorm
  rw [lintegral_triplePoint _ hm]
  have hpoint (x y z : ℝ) : ‖φ.val (triplePoint x y z)‖ₑ ^ (3 / 2 : ℝ) ≤
      (testPair2 φ (x, y) * testPair1 φ (x, z) *
        testPair0 φ (y, z)) ^ (1 / 2 : ℝ) := by
    obtain ⟨h0, h1, h2⟩ := test_pair_bounds φ x y z
    have hp := ENNReal.rpow_le_rpow (mul_le_mul' (mul_le_mul' h2 h1) h0) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have he (u : ℝ≥0∞) : (u * u * u) ^ (1 / 2 : ℝ) = u ^ (3 / 2 : ℝ) := by
      rw [show u * u * u = u ^ 3 by simp [pow_succ], ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    simpa only [he] using hp
  calc
    _ ≤ ∫⁻ x : ℝ, ∫⁻ y : ℝ, ∫⁻ z : ℝ,
        (testPair2 φ (x, y) * testPair1 φ (x, z) *
          testPair0 φ (y, z)) ^ (1 / 2 : ℝ) :=
      lintegral_mono (fun x => lintegral_mono (fun y => lintegral_mono (fun z => hpoint x y z)))
    _ ≤ (∫⁻ x : ℝ, ∫⁻ y : ℝ, testPair2 φ (x, y)) ^ (1 / 2 : ℝ) *
        (∫⁻ x : ℝ, ∫⁻ z : ℝ, testPair1 φ (x, z)) ^ (1 / 2 : ℝ) *
        (∫⁻ y : ℝ, ∫⁻ z : ℝ, testPair0 φ (y, z)) ^ (1 / 2 : ℝ) :=
      lintegral_loomisWhitney_three volume volume volume
        (fun p => testPair2 φ (p.2, p.1))
        (fun p => testPair1 φ (p.2, p.1))
        (fun p => testPair0 φ (p.2, p.1))
        ((measurable_testPair2 φ).comp measurable_swap)
        ((measurable_testPair1 φ).comp measurable_swap)
        ((measurable_testPair0 φ).comp measurable_swap)
    _ = _ := by
      rw [testPair0_total, testPair1_total, testPair2_total]
      ac_rfl

end StrongCoupling.Analysis.Sobolev
