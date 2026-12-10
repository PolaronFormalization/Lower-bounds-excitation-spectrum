module

public import StrongCoupling.Classical.Functional.Continuity
public import StrongCoupling.Classical.Functional.CrossDensity

/-!
# Polarization of the optimal field

The dual Riesz operator and the spatial convolution agree on compact tests.
An L³ × L² estimate for the cross density gives continuity in H¹ and extends
the identity to the whole graph. The resulting expansion fixes the factor
two in the first variation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter
open scoped Topology NNReal ENNReal
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory
open scoped ENNReal NNReal
namespace StrongCoupling.Pekar

local instance densityFactSix : Fact (1 ≤ (6 : ENNReal)) := ⟨by norm_num⟩
local instance densityFactThree0 : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
local instance densityHolderFourTwelveThree : ENNReal.HolderTriple
    (ENNReal.ofReal 4) (ENNReal.ofReal 12) (ENNReal.ofReal 3) := ⟨by
  rw [← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 12),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 3),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  norm_num⟩

private lemma three_enorm_interpolation (u : WeakSpace 1) :
    eLpNorm (u.val (MultiIndex.zero 1)) 3 volume ≤
      eLpNorm (u.val (MultiIndex.zero 1)) 2 volume ^ (1 / 2 : ℝ) *
      eLpNorm (u.val (MultiIndex.zero 1)) 6 volume ^ (1 / 2 : ℝ) := by
  let f := u.val (MultiIndex.zero 1)
  have hf := Lp.aestronglyMeasurable f
  have hh := eLpNorm_smul_le_mul_eLpNorm_of_pos
    (μ := (volume : Measure ℝ³))
    (p := ENNReal.ofReal 4) (q := ENNReal.ofReal 12) (r := ENNReal.ofReal 3)
    (φ := fun x => ‖f x‖ ^ (1 / 2 : ℝ))
    (f := fun x => ‖f x‖ ^ (1 / 2 : ℝ)) (by positivity)
  have hfun : (fun x => (‖f x‖ ^ (1 / 2 : ℝ)) • (‖f x‖ ^ (1 / 2 : ℝ))) =
      (fun x => ‖f x‖) := by
    funext x
    change ‖f x‖ ^ (1 / 2 : ℝ) * ‖f x‖ ^ (1 / 2 : ℝ) = ‖f x‖
    rw [← Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by norm_num)]
    norm_num
  simp only [Pi.smul_def'] at hh
  rw [hfun, eLpNorm_norm _ hf, eLpNorm_norm_rpow _ hf (by norm_num),
    eLpNorm_norm_rpow _ hf (by norm_num)] at hh
  have h4 : ENNReal.ofReal 4 * ENNReal.ofReal (1 / 2 : ℝ) = 2 := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have h12 : ENNReal.ofReal 12 * ENNReal.ofReal (1 / 2 : ℝ) = 6 := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have h3 : ENNReal.ofReal 3 = (3 : ENNReal) := by norm_num
  rw [h3, h4, h12] at hh
  exact hh

lemma memLp_three_of_interpolation (u : WeakSpace 1) :
    MemLp (u.val (MultiIndex.zero 1)) 3 (volume : Measure ℝ³) := by
  apply lt_of_le_of_lt (three_enorm_interpolation u)
  exact ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (Lp.memLp _).eLpNorm_ne_top)
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (memLp_six u).eLpNorm_ne_top)

def toLpThree (u : WeakSpace 1) : Lp ℂ 3 (volume : Measure ℝ³) :=
  (memLp_three_of_interpolation u).toLp (u.val (MultiIndex.zero 1))

lemma toLpThree_ae (u : WeakSpace 1) :
    toLpThree u =ᵐ[volume] u.val (MultiIndex.zero 1) :=
  (memLp_three_of_interpolation u).coeFn_toLp

lemma toLpThree_norm_sq_le (u : WeakSpace 1) :
    ‖toLpThree u‖ ^ 2 ≤
      ‖u.val (MultiIndex.zero 1)‖ * ‖toLpSix u‖ := by
  have ht : eLpNorm (u.val (MultiIndex.zero 1)) 2 volume ^ (1 / 2 : ℝ) *
      eLpNorm (u.val (MultiIndex.zero 1)) 6 volume ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (Lp.memLp _).eLpNorm_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (memLp_six u).eLpNorm_ne_top)
  have h := ENNReal.toReal_mono ht (three_enorm_interpolation u)
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← Lp.norm_def] at h
  have hthree : (eLpNorm (u.val (MultiIndex.zero 1)) 3 volume).toReal = ‖toLpThree u‖ := by
    rw [toLpThree, Lp.norm_toLp]
  have hsix : (eLpNorm (u.val (MultiIndex.zero 1)) 6 volume).toReal = ‖toLpSix u‖ := by
    rw [toLpSix, Lp.norm_toLp]
  rw [hthree, hsix] at h
  have hsq := pow_le_pow_left₀ (norm_nonneg (toLpThree u)) h 2
  rw [mul_pow, ← Real.rpow_mul_natCast (norm_nonneg (u.val (MultiIndex.zero 1))),
    ← Real.rpow_mul_natCast (norm_nonneg (toLpSix u))] at hsq
  norm_num at hsq
  exact hsq

lemma toLpThree_norm_le (u : WeakSpace 1) :
    ‖toLpThree u‖ ≤ Real.sqrt (4 / Real.sqrt 3) * ‖u‖ := by
  have hnorm := firstOrder_norm_sq u
  have hg : 0 ≤ gradientNorm u := by unfold gradientNorm; positivity
  have hzero : ‖u.val (MultiIndex.zero 1)‖ ≤ ‖u‖ := by
    nlinarith [sq_nonneg (gradientNorm u), norm_nonneg u, norm_nonneg (u.val (MultiIndex.zero 1))]
  have hgrad : gradientNorm u ≤ ‖u‖ := by
    nlinarith [sq_nonneg ‖u.val (MultiIndex.zero 1)‖, norm_nonneg u]
  have hs : ‖toLpThree u‖ ^ 2 ≤ (4 / Real.sqrt 3) * ‖u‖ ^ 2 := by
    calc
      _ ≤ ‖u.val (MultiIndex.zero 1)‖ * ‖toLpSix u‖ := toLpThree_norm_sq_le u
      _ ≤ ‖u.val (MultiIndex.zero 1)‖ * ((4 / Real.sqrt 3) * gradientNorm u) :=
        mul_le_mul_of_nonneg_left (toLpSix_norm_le u) (norm_nonneg _)
      _ ≤ ‖u‖ * ((4 / Real.sqrt 3) * ‖u‖) :=
        mul_le_mul hzero (mul_le_mul_of_nonneg_left hgrad (by positivity))
          (mul_nonneg (by positivity) hg) (norm_nonneg u)
      _ = _ := by ring
  have hCS : 0 ≤ (4 / Real.sqrt 3 : ℝ) := by positivity
  have hroot := Real.sq_sqrt hCS
  have hmul := mul_nonneg (Real.sqrt_nonneg (4 / Real.sqrt 3)) (norm_nonneg u)
  have hrootmul : (Real.sqrt (4 / Real.sqrt 3) * ‖u‖) ^ 2 =
      (4 / Real.sqrt 3) * ‖u‖ ^ 2 := by rw [mul_pow, hroot]
  nlinarith [norm_nonneg (toLpThree u), hrootmul]

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped ENNReal NNReal
namespace StrongCoupling.Pekar

private lemma densitySixFifths_ofReal : ENNReal.ofReal (6 / 5 : ℝ) = (6 / 5 : ENNReal) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num
local instance densityFactSixFifths : Fact (1 ≤ (6 / 5 : ENNReal)) := ⟨by
  rw [← densitySixFifths_ofReal]
  simpa only [ENNReal.ofReal_one] using
    ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ 6 / 5 by norm_num)⟩
local instance densityFactThree1 : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
local instance densityHolderThreeTwoSixFifths : ENNReal.HolderTriple 3 2 (6 / 5) := ⟨by
  have h3 : ENNReal.ofReal 3 = (3 : ENNReal) := by norm_num
  have h2 : ENNReal.ofReal 2 = (2 : ENNReal) := by norm_num
  rw [← h3, ← h2, ← densitySixFifths_ofReal,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 3),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 6 / 5),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  norm_num⟩

/-- The exact mixed norm estimate needed for the source density map. -/
theorem crossDensityField_norm_le_three_two (u h : WeakSpace 1) :
    ‖crossDensityField u h‖ ≤
      (4 / Real.sqrt 3) * ‖toLpThree u‖ * ‖h.val (MultiIndex.zero 1)‖ := by
  let U := u.val (MultiIndex.zero 1)
  let H := h.val (MultiIndex.zero 1)
  have hC := crossDensity_memLp_sixFifths u h
  have hHolder := eLpNorm_smul_le_mul_eLpNorm_of_pos
    (μ := (volume : Measure ℝ³))
    (p := (3 : ENNReal)) (q := (2 : ENNReal)) (r := (6 / 5 : ENNReal))
    (φ := fun x => ‖U x‖) (f := fun x => ‖H x‖) (by norm_num)
  simp only [Pi.smul_def'] at hHolder
  rw [eLpNorm_norm _ (Lp.aestronglyMeasurable U),
    eLpNorm_norm _ (Lp.aestronglyMeasurable H)] at hHolder
  have hproj : eLpNorm (crossDensity u h) (6 / 5) volume ≤
      eLpNorm (fun x => ‖U x‖ * ‖H x‖) (6 / 5) volume := by
    apply eLpNorm_mono_ae_real hC.aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    change |(star (U x) * H x).re| ≤ ‖U x‖ * ‖H x‖
    calc
      _ ≤ ‖star (U x) * H x‖ := Complex.abs_re_le_norm _
      _ = _ := by rw [norm_mul, norm_star]
  have hright : eLpNorm U 3 volume * eLpNorm H 2 volume ≠ ⊤ :=
    ENNReal.mul_ne_top (memLp_three_of_interpolation u).eLpNorm_ne_top (Lp.memLp H).eLpNorm_ne_top
  have hr := ENNReal.toReal_mono hright (hproj.trans hHolder)
  rw [ENNReal.toReal_mul, ← Lp.norm_def H] at hr
  have hthree : (eLpNorm U 3 volume).toReal = ‖toLpThree u‖ := by
    rw [toLpThree, Lp.norm_toLp]
  rw [hthree] at hr
  have hcast : eLpNorm (fun x => (crossDensity u h x : ℂ)) (6 / 5) volume =
      eLpNorm (crossDensity u h) (6 / 5) volume :=
    eLpNorm_congr_norm_ae hC.ofReal.aestronglyMeasurable hC.aestronglyMeasurable
      (Eventually.of_forall (fun x => by simp))
  have hb := dualSobolevOperator_norm_le
    ((hC.ofReal (K := ℂ)).toLp (fun x => (crossDensity u h x : ℂ)))
  change ‖crossDensityField u h‖ ≤ (4 / Real.sqrt 3) *
    ‖(hC.ofReal (K := ℂ)).toLp (fun x => (crossDensity u h x : ℂ))‖ at hb
  rw [Lp.norm_toLp, hcast] at hb
  calc
    _ ≤ (4 / Real.sqrt 3) * (eLpNorm (crossDensity u h) (6 / 5) volume).toReal := hb
    _ ≤ (4 / Real.sqrt 3) * (‖toLpThree u‖ * ‖H‖) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = _ := by ring

end StrongCoupling.Pekar

end

section

namespace StrongCoupling.Pekar

private lemma densityMapSixFifths_ofReal : ENNReal.ofReal (6 / 5 : ℝ) = (6 / 5 : ENNReal) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num
local instance densityFactThreeMap : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩
local instance densityFactSixFifthsMap : Fact (1 ≤ (6 / 5 : ENNReal)) := ⟨by
  rw [← densityMapSixFifths_ofReal]
  simpa only [ENNReal.ofReal_one] using
    ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ 6 / 5 by norm_num)⟩

private def dualField (u : WeakSpace 1) : L²₃ :=
  densityValue (electronDensity u) (memLp_electronDensity_one u) (memLp_electronDensity_three u)

lemma crossDensity_add_sub_ae (u v : WeakSpace 1) :
    crossDensity (u + v) (u - v) =ᵐ[volume]
      (fun x => electronDensity u x - electronDensity v x) := by
  filter_upwards [Lp.coeFn_add (u.val (MultiIndex.zero 1)) (v.val (MultiIndex.zero 1)),
    Lp.coeFn_sub (u.val (MultiIndex.zero 1)) (v.val (MultiIndex.zero 1))]
      with x ha hs
  change (u + v).val (MultiIndex.zero 1) x =
    u.val (MultiIndex.zero 1) x + v.val (MultiIndex.zero 1) x at ha
  change (u - v).val (MultiIndex.zero 1) x =
    u.val (MultiIndex.zero 1) x - v.val (MultiIndex.zero 1) x at hs
  unfold crossDensity electronDensity density
  rw [ha, hs]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.star_def,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im]
  ring

/-- The signed density difference is the genuine cross density of the sum
and difference, with the same canonical Riesz operator. -/
private lemma dualField_sub_eq_cross (u v : WeakSpace 1) :
    dualField u - dualField v = crossDensityField (u + v) (u - v) := by
  let hu := (memLp_electronDensity_sixFifths u).ofReal (K := ℂ)
  let hv := (memLp_electronDensity_sixFifths v).ofReal (K := ℂ)
  let hc := (crossDensity_memLp_sixFifths (u + v) (u - v)).ofReal (K := ℂ)
  let U := hu.toLp (fun x => (electronDensity u x : ℂ))
  let V := hv.toLp (fun x => (electronDensity v x : ℂ))
  let C := hc.toLp (fun x => (crossDensity (u + v) (u - v) x : ℂ))
  have he : C = U - V := by
    apply Lp.ext
    filter_upwards [hc.coeFn_toLp, hu.coeFn_toLp, hv.coeFn_toLp, Lp.coeFn_sub U V,
      crossDensity_add_sub_ae u v] with x hcx hux hvx hsub hx
    change (U - V) x = U x - V x at hsub
    change C x = (crossDensity (u + v) (u - v) x : ℂ) at hcx
    change U x = (electronDensity u x : ℂ) at hux
    change V x = (electronDensity v x : ℂ) at hvx
    change crossDensity (u + v) (u - v) x =
      electronDensity u x - electronDensity v x at hx
    rw [hsub, hcx, hux, hvx, hx, Complex.ofReal_sub]
  change dualSobolevOperator U - dualSobolevOperator V = dualSobolevOperator C
  exact (dualSobolevOperator.map_sub U V).symm.trans (congrArg dualSobolevOperator he.symm)

/-- Density-map estimate, valid in particular on normalized
H¹-bounded sets. The final error is the zeroth L² error. -/
private theorem dualField_sub_norm_le (u v : WeakSpace 1) :
    ‖dualField u - dualField v‖ ≤
      densityMapConstant * (‖u‖ + ‖v‖) *
        ‖u.val (MultiIndex.zero 1) - v.val (MultiIndex.zero 1)‖ := by
  rw [dualField_sub_eq_cross]
  have hzero : (u - v).val (MultiIndex.zero 1) =
      u.val (MultiIndex.zero 1) - v.val (MultiIndex.zero 1) := rfl
  calc
    _ ≤ (4 / Real.sqrt 3) * ‖toLpThree (u + v)‖ * ‖(u - v).val (MultiIndex.zero 1)‖ :=
      crossDensityField_norm_le_three_two (u + v) (u - v)
    _ ≤ (4 / Real.sqrt 3) * (Real.sqrt (4 / Real.sqrt 3) * ‖u + v‖) *
        ‖(u - v).val (MultiIndex.zero 1)‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (toLpThree_norm_le (u + v)) (by positivity)) (norm_nonneg _)
    _ ≤ (4 / Real.sqrt 3) * (Real.sqrt (4 / Real.sqrt 3) * (‖u‖ + ‖v‖)) *
        ‖(u - v).val (MultiIndex.zero 1)‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (norm_add_le u v) (Real.sqrt_nonneg _)) (by positivity)
    _ = _ := by rw [hzero]; unfold densityMapConstant; ring

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped Topology NNReal
namespace StrongCoupling.Pekar

private lemma density_zeroth_difference_norm_le (u v : WeakSpace 1) :
    ‖u.val (MultiIndex.zero 1) - v.val (MultiIndex.zero 1)‖ ≤ ‖u - v‖ := by
  change ‖(u - v).val (MultiIndex.zero 1)‖ ≤ ‖u - v‖
  have he := firstOrder_norm_sq (u - v)
  nlinarith [norm_nonneg (u - v), norm_nonneg ((u - v).val (MultiIndex.zero 1)),
    sq_nonneg (gradientNorm (u - v))]

private theorem dualField_sub_norm_le_h1 (u v : WeakSpace 1) :
    ‖dualField u - dualField v‖ ≤
      densityMapConstant * (‖u‖ + ‖v‖) * ‖u - v‖ :=
  (dualField_sub_norm_le u v).trans (mul_le_mul_of_nonneg_left
    (density_zeroth_difference_norm_le u v)
    (mul_nonneg densityMapConstant_pos.le (add_nonneg (norm_nonneg _) (norm_nonneg _))))

private theorem continuous_dualField : Continuous dualField := by
  apply continuous_iff_seqContinuous.mpr
  intro v u hv
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hc : Tendsto (fun n => densityMapConstant * (‖v n‖ + ‖u‖)) atTop
      (𝓝 (densityMapConstant * (‖u‖ + ‖u‖))) :=
    tendsto_const_nhds.mul (((continuous_norm.tendsto u).comp hv).add tendsto_const_nhds)
  have he := hc.mul (tendsto_iff_norm_sub_tendsto_zero.mp hv)
  apply squeeze_zero (fun n => norm_nonneg _)
    (fun n => dualField_sub_norm_le_h1 (v n) u)
  simpa only [mul_zero] using he

end StrongCoupling.Pekar

end

namespace StrongCoupling.Pekar

local instance : Fact (1 ≤ (6 / 5 : ℝ≥0∞)) := by
  have he : ((6 / 5 : ℝ≥0) : ℝ≥0∞) = (6 / 5 : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0)]
    norm_num
  constructor
  rw [← he]
  exact_mod_cast (show (1 : ℝ≥0) ≤ 6 / 5 by
    exact_mod_cast (show (1 : ℝ) ≤ 6 / 5 by norm_num))

/-- On compact tests the dual Riesz operator has the spatial convolution
as representative. Multiplying a test by its conjugate gives the density test. -/
private theorem optimalField_ofTest_eq (φ : Test) :
    dualField (ofTest 1 φ) =
      optimalField (ofTest 1 φ) := by
  let u := ofTest 1 φ
  let ψ := Test.mul φ (Test.conj φ)
  have hρ : (fun x => (electronDensity u x : ℂ)) =ᵐ[volume] ψ.val := by
    filter_upwards [Test.toLp_ae 2 φ] with x hx
    change ((‖(ofTest 1 φ).val (MultiIndex.zero 1) x‖ ^ 2 : ℝ) : ℂ) =
      φ.val x * star (φ.val x)
    rw [ofTest_zeroth, hx, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  let h6 := (memLp_electronDensity_sixFifths u).ofReal (K := ℂ)
  have hp : h6.toLp (fun x => (electronDensity u x : ℂ)) =
      Test.toLp (6 / 5) ψ :=
    Lp.ext (h6.coeFn_toLp.trans (hρ.trans (Test.toLp_ae (6 / 5) ψ).symm))
  change dualSobolevOperator (h6.toLp (fun x => (electronDensity u x : ℂ))) =
    optimalField u
  rw [hp]
  apply Lp.ext
  filter_upwards [dualSobolevOperator_test_ae ψ, optimalField_ae u] with x ho hn
  rw [ho, hn, testConvolution_apply, ← integral_complex_ofReal]
  have he := ((volume : Measure ℝ³).measurePreserving_sub_left x).integral_comp
    (Homeomorph.subLeft x).measurableEmbedding (fun a => rieszKernel a • ψ.val (x - a))
  refine he.symm.trans ?_
  apply integral_congr_ae
  filter_upwards [hρ] with y hy
  rw [sub_sub_cancel, ← hy, Complex.ofReal_mul, Complex.real_smul]

/-- Equality of the full fields follows from continuity on the common H¹ graph. -/
private theorem dualField_eq (u : WeakSpace 1) :
    dualField u = optimalField u := by
  have he : dualField = fun v => optimalField v :=
    (denseRange_ofTest 1).equalizer
      continuous_dualField continuous_optimalField (funext optimalField_ofTest_eq)
  exact congrFun he u

theorem optimalField_eq_densityValue (u : WeakSpace 1) :
    optimalField u = densityValue (electronDensity u) (memLp_electronDensity_one u)
      (memLp_electronDensity_three u) := (dualField_eq u).symm

theorem optimalField_eq_dualSobolevOperator (u : WeakSpace 1) :
    optimalField u = dualSobolevOperator
      ((memLp_electronDensity_sixFifths u).ofReal (K := ℂ) |>.toLp
        (fun x => (electronDensity u x : ℂ))) := (dualField_eq u).symm

/-- The linear term of the optimal field under a real variation. -/
theorem optimalField_add (u v : WeakSpace 1) :
    optimalField (u + v) = optimalField u + (2 : ℝ) • crossDensityField u v + optimalField v := by
  simp only [optimalField_eq_densityValue]
  exact densityValue_electronDensity_add u v

theorem optimalField_sub_eq_cross (u v : WeakSpace 1) :
    optimalField u - optimalField v = crossDensityField (u + v) (u - v) := by
  rw [← dualField_eq, ← dualField_eq, dualField_sub_eq_cross]

end StrongCoupling.Pekar
