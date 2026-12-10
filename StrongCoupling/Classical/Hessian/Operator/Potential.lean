module

public import StrongCoupling.Analysis.Riesz.RealTest
public import StrongCoupling.Classical.Hessian.Operator.RealFields

/-!
# The Riesz potential of real fields and covariance under translations
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2 StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter
open scoped ENNReal Topology
namespace StrongCoupling.Pekar

local instance instRieszRealField1 : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

def primaryImaginaryLp :
    Lp ℂ 6 (volume : Measure ℝ³) →L[ℝ]
      Lp ℝ 6 (volume : Measure ℝ³) :=
  Complex.imCLM.compLpL 6 volume

private lemma primaryImaginaryLp_test_zero (φ : Test)
    (hreal : ∀ x, (φ.val x).im = 0) :
    primaryImaginaryLp (sobolevOperator (Test.toLp 2 φ)) = 0 := by
  apply Lp.ext
  filter_upwards [Complex.imCLM.coeFn_compLpL (p := 6)
      (μ := (volume : Measure ℝ³))
      (sobolevOperator (Test.toLp 2 φ)),
    sobolevOperator_test_ae φ,
    Lp.coeFn_zero ℝ 6 (volume : Measure ℝ³)] with x hi hr hz

  change primaryImaginaryLp (sobolevOperator (Test.toLp 2 φ)) x =
    (sobolevOperator (Test.toLp 2 φ) x).im at hi
  rw [hi, hr, hz]
  exact testConvolution_im_eq_zero φ hreal x

/-- The exact existing real approximation theorem supplies the input core. -/
lemma exists_real_field_compact_approximation
    (f : Lp ℝ 2 (volume : Measure ℝ³)) :
    ∃ φ : ℕ → Test, (∀ n x, ((φ n).val x).im = 0) ∧
      Tendsto (fun n => Test.toLp 2 (φ n)) atTop (𝓝 (hessianRealFieldInclusion f)) := by
  obtain ⟨φ, hreal, ht⟩ := exists_real_simultaneous_compactSchwartzTest_approximation
    (fun _ : Fin 1 => (2 : ℝ≥0∞)) (fun _ => by norm_num) f (fun _ => Lp.memLp f)
  have hc : ((Lp.memLp f).ofReal (K := ℂ)).toLp (fun x => (f x : ℂ)) =
      hessianRealFieldInclusion f := by
    apply Lp.ext
    exact ((Lp.memLp f).ofReal (K := ℂ)).coeFn_toLp.trans (hessianRealFieldInclusion_ae f).symm
  refine ⟨φ, hreal, ?_⟩
  simpa only [hc] using ht (0 : Fin 1)

/-- The L² → L⁶ potential maps real fields to real functions. -/
theorem sobolevOperator_realField_im_ae
    (f : Lp ℝ 2 (volume : Measure ℝ³)) :
    ∀ᵐ x ∂(volume : Measure ℝ³),
      (sobolevOperator (hessianRealFieldInclusion f) x).im = 0 := by
  obtain ⟨φ, hreal, ht⟩ := exists_real_field_compact_approximation f
  let v := sobolevOperator (hessianRealFieldInclusion f)
  have hlim := (primaryImaginaryLp.continuous.tendsto v).comp
    ((sobolevOperator.continuous.tendsto _).comp ht)
  have heq : (fun n => primaryImaginaryLp (sobolevOperator
      (Test.toLp 2 (φ n)))) =
      (fun _ : ℕ => (0 : Lp ℝ 6 (volume : Measure ℝ³))) :=
    funext (fun n => primaryImaginaryLp_test_zero (φ n) (hreal n))
  simp only [Function.comp_def] at hlim
  rw [heq] at hlim
  have hz : primaryImaginaryLp v = 0 := tendsto_nhds_unique hlim tendsto_const_nhds
  have hi := Complex.imCLM.coeFn_compLpL (p := 6)
    (μ := (volume : Measure ℝ³)) v
  change primaryImaginaryLp v =ᵐ[volume] (fun x => (v x).im) at hi
  rw [hz] at hi
  exact hi.symm.trans (Lp.coeFn_zero ℝ 6 volume)

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped ENNReal NNReal
namespace StrongCoupling.Pekar

local instance instRieszTranslationCovariance1 : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
private lemma covariance_sixFifths_coe : ((6 / 5 : ℝ≥0) : ℝ≥0∞) = (6 / 5 : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0)]
  norm_num
local instance instRieszTranslationCovariance2 : Fact (1 ≤ (6 / 5 : ℝ≥0∞)) := ⟨by
  rw [← covariance_sixFifths_coe]
  exact_mod_cast (show (1 : ℝ≥0) ≤ 6 / 5 by
    exact_mod_cast (show (1 : ℝ) ≤ 6 / 5 by norm_num))⟩

/-- The convolution of a translated test is the translate of its convolution. -/
lemma testConvolution_translate (a x : ℝ³)
    (φ : Test) :
    testConvolution (Test.translate a φ) x =
      testConvolution φ (x - a) := by
  rw [testConvolution_apply, testConvolution_apply]
  apply integral_congr_ae
  exact Eventually.of_forall (fun y => by
    change rieszKernel y • (Test.translate a φ).val (x - y) =
      rieszKernel y • φ.val ((x - a) - y)
    rw [Test.translate_apply]
    have he : (x - y) - a = (x - a) - y := by abel
    rw [he])

private lemma sobolevOperator_translate_test (a : ℝ³)
    (φ : Test) :
    sobolevOperator (lpTranslation 2 a (Test.toLp 2 φ)) =
      lpTranslation 6 a (sobolevOperator (Test.toLp 2 φ)) := by
  rw [← Test.toLp_translate 2 a φ]
  apply Lp.ext
  have hpull := (measurePreserving_sub_right
    (volume : Measure ℝ³) a).quasiMeasurePreserving.ae
      (sobolevOperator_test_ae φ)
  filter_upwards [sobolevOperator_test_ae (Test.translate a φ),
    lpTranslation_ae 6 a (sobolevOperator (Test.toLp 2 φ)), hpull]
      with x hl hr ht
  rw [hl, hr, ht, testConvolution_translate]

/-- Translation covariance of the L² → L⁶ potential. -/
theorem sobolevOperator_translation (a : ℝ³)
    (f : L²₃) :
    sobolevOperator (lpTranslation 2 a f) = lpTranslation 6 a (sobolevOperator f) := by
  have he : (fun f : L²₃ => sobolevOperator (lpTranslation 2 a f)) =
      (fun f : L²₃ => lpTranslation 6 a (sobolevOperator f)) := by
    apply Continuous.ext_on (Test.denseRange_toLp 2 (by norm_num))
      (sobolevOperator.continuous.comp (lpTranslation 2 a).continuous)
      ((lpTranslation 6 a).continuous.comp sobolevOperator.continuous)
    rintro f ⟨φ, rfl⟩
    exact sobolevOperator_translate_test a φ
  exact congrFun he f

private lemma dualSobolevOperator_translate_test (a : ℝ³)
    (φ : Test) :
    dualSobolevOperator (lpTranslation (6 / 5) a (Test.toLp (6 / 5) φ)) =
      lpTranslation 2 a (dualSobolevOperator (Test.toLp (6 / 5) φ)) := by
  rw [← Test.toLp_translate (6 / 5) a φ]
  apply Lp.ext
  have hpull := (measurePreserving_sub_right
    (volume : Measure ℝ³) a).quasiMeasurePreserving.ae
      (dualSobolevOperator_test_ae φ)
  filter_upwards [dualSobolevOperator_test_ae (Test.translate a φ),
    lpTranslation_ae 2 a (dualSobolevOperator (Test.toLp (6 / 5) φ)), hpull]
      with x hl hr ht
  rw [hl, hr, ht, testConvolution_translate]

/-- The dual L^(6/5)→L² extension has the same covariance. -/
theorem dualSobolevOperator_translation (a : ℝ³)
    (f : Lp ℂ (6 / 5) (volume : Measure ℝ³)) :
    dualSobolevOperator (lpTranslation (6 / 5) a f) =
      lpTranslation 2 a (dualSobolevOperator f) := by
  have hp : (6 / 5 : ℝ≥0∞) ≠ ⊤ := by
    rw [← covariance_sixFifths_coe]
    exact ENNReal.coe_ne_top
  have he : (fun f : Lp ℂ (6 / 5) (volume : Measure ℝ³) =>
      dualSobolevOperator (lpTranslation (6 / 5) a f)) =
      (fun f : Lp ℂ (6 / 5) (volume : Measure ℝ³) =>
        lpTranslation 2 a (dualSobolevOperator f)) := by
    apply Continuous.ext_on (Test.denseRange_toLp (6 / 5) hp)
      (dualSobolevOperator.continuous.comp (lpTranslation (6 / 5) a).continuous)
      ((lpTranslation 2 a).continuous.comp dualSobolevOperator.continuous)
    rintro f ⟨φ, rfl⟩
    exact dualSobolevOperator_translate_test a φ
  exact congrFun he f

end StrongCoupling.Pekar

end
