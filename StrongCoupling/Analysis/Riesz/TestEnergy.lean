module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Riesz.Fourier
public import StrongCoupling.Analysis.Riesz.Tests
public import StrongCoupling.Analysis.Sobolev

/-!
# Coulomb energy of real test functions
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Set Filter
open scoped ENNReal
namespace StrongCoupling.Analysis.Riesz

private lemma nonnegative_test_riesz_norm (φ : Test)
    (hpos : ∀ x, 0 ≤ (φ.val x).re) (hreal : ∀ x, (φ.val x).im = 0)
    (x : ℝ³) :
    ‖testConvolution φ x‖ = ∫ a, rieszKernel a * (φ.val (x - a)).re := by
  have hc (y : ℝ³) : φ.val y = ((φ.val y).re : ℂ) := by
    apply Complex.ext <;> simp [hreal]
  have he : testConvolution φ x =
      ((∫ a, rieszKernel a * (φ.val (x - a)).re : ℝ) : ℂ) := by
    rw [testConvolution_apply, ← integral_complex_ofReal]
    apply integral_congr_ae
    exact Eventually.of_forall (fun a => by
      change rieszKernel a • φ.val (x - a) =
        (rieszKernel a * (φ.val (x - a)).re : ℝ)
      rw [hc (x - a), Complex.real_smul, ← Complex.ofReal_mul]
      simp only [Complex.ofReal_re])
  rw [he, Complex.norm_real, Real.norm_of_nonneg]
  exact integral_nonneg (fun a => mul_nonneg (rieszKernel_nonneg a) (hpos _))

private lemma lintegral_riesz_nonnegative_test (φ : Test)
    (hpos : ∀ x, 0 ≤ (φ.val x).re) (hreal : ∀ x, (φ.val x).im = 0)
    (x : ℝ³) :
    (∫⁻ y, ENNReal.ofReal (rieszKernel (x - y)) * ENNReal.ofReal (φ.val y).re) =
      ENNReal.ofReal ‖testConvolution φ x‖ := by
  have hm : Measurable (fun y : ℝ³ =>
      ENNReal.ofReal (rieszKernel (x - y)) * ENNReal.ofReal (φ.val y).re) :=
    (ENNReal.measurable_ofReal.comp (measurable_rieszKernel.comp
      (measurable_const.sub measurable_id))).mul
        (ENNReal.measurable_ofReal.comp (Complex.continuous_re.comp φ.val.continuous).measurable)
  have htr : MeasurePreserving (fun y : ℝ³ => x - y)
      (volume : Measure ℝ³) volume := volume.measurePreserving_sub_left x
  rw [← htr.lintegral_comp hm]
  simp only [sub_sub_cancel]
  simp_rw [← ENNReal.ofReal_mul (rieszKernel_nonneg _)]
  have hi : Integrable (fun a => rieszKernel a * (φ.val (x - a)).re) volume := by
    have hr := Complex.reCLM.integrable_comp (integrable_testConvolution_integrand φ x)
    change Integrable (fun a => (rieszKernel a • φ.val (x - a)).re) volume at hr
    simpa only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using hr
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (fun a => mul_nonneg (rieszKernel_nonneg a) (hpos _))),
    nonnegative_test_riesz_norm φ hpos hreal x]

/-- The source's test-density identity for the literal ordinary convolutions,
with all constants contained in the kernels v and w. -/
theorem testConvolution_square_pairing (φ : Test)
    (hpos : ∀ x, 0 ≤ (φ.val x).re) (hreal : ∀ x, (φ.val x).im = 0) :
    Integrable (fun q : ℝ³ × ℝ³ =>
      (φ.val q.1).re * (φ.val q.2).re * coulombKernel (q.1 - q.2)) volume ∧
    (∫ x, ‖testConvolution φ x‖ ^ 2) =
      ∫ q : ℝ³ × ℝ³,
        (φ.val q.1).re * (φ.val q.2).re * coulombKernel (q.1 - q.2) := by
  let H : ℝ³ × ℝ³ → ℝ≥0∞ := fun q =>
    (ENNReal.ofReal (φ.val q.1).re * ENNReal.ofReal (φ.val q.2).re) *
      ENNReal.ofReal (coulombKernel (q.1 - q.2))
  have hρ : Measurable (fun x => ENNReal.ofReal (φ.val x).re) :=
    ENNReal.measurable_ofReal.comp (Complex.continuous_re.comp φ.val.continuous).measurable
  have hH : Measurable H :=
    ((hρ.comp measurable_fst).mul (hρ.comp measurable_snd)).mul
      (ENNReal.measurable_ofReal.comp (measurable_coulombKernel.comp
        (measurable_fst.sub measurable_snd)))
  have hs := lintegral_potential_sq_eq_coulombEnergy hρ
  simp_rw [lintegral_riesz_nonnegative_test φ hpos hreal] at hs
  have hi : Integrable (fun x => ‖testConvolution φ x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm
      (memLp_testConvolution φ).aestronglyMeasurable).mp (memLp_testConvolution φ)
  have hleft : ENNReal.ofReal (∫ x, ‖testConvolution φ x‖ ^ 2) = ∫⁻ q, H q := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun x => sq_nonneg _))]
    simpa only [ENNReal.ofReal_pow (norm_nonneg _) 2] using hs
  have hfin : (∫⁻ q, H q) ≠ ⊤ := hleft ▸ ENNReal.ofReal_ne_top
  have hae : ∀ᵐ q ∂(volume : Measure (ℝ³ × ℝ³)),
      H q < ⊤ := Eventually.of_forall (fun q => by
    dsimp [H]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top)
  have he := integral_toReal hH.aemeasurable hae
  have hpoint (q : ℝ³ × ℝ³) :
      (H q).toReal = (φ.val q.1).re * (φ.val q.2).re * coulombKernel (q.1 - q.2) := by
    simp only [H, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hpos _),
      ENNReal.toReal_ofReal (coulombKernel_nonneg _)]
  constructor
  · simpa only [hpoint] using integrable_toReal_of_lintegral_ne_top hH.aemeasurable hfin
  · rw [← hleft, ENNReal.toReal_ofReal (integral_nonneg (fun _ => sq_nonneg _))] at he
    simpa only [hpoint] using he.symm

theorem integral_testConvolution_norm_sq (φ : Test)
    (hpos : ∀ x, 0 ≤ (φ.val x).re) (hreal : ∀ x, (φ.val x).im = 0) :
    (∫ x, ‖testConvolution φ x‖ ^ 2) =
      ∫ q : ℝ³ × ℝ³,
        (φ.val q.1).re * (φ.val q.2).re * coulombKernel (q.1 - q.2) :=
  (testConvolution_square_pairing φ hpos hreal).2

theorem norm_testConvolutionLp_sq (φ : Test)
    (hpos : ∀ x, 0 ≤ (φ.val x).re) (hreal : ∀ x, (φ.val x).im = 0) :
    ‖testConvolutionLp φ‖ ^ 2 =
      ∫ q : ℝ³ × ℝ³,
        (φ.val q.1).re * (φ.val q.2).re * coulombKernel (q.1 - q.2) := by
  rw [MathPhys.L2.norm_sq (𝕜 := ℂ)]
  calc
    (∫ x, ‖testConvolutionLp φ x‖ ^ 2) = ∫ x, ‖testConvolution φ x‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [testConvolutionLp_ae φ] with x hx
      rw [hx]
    _ = _ := integral_testConvolution_norm_sq φ hpos hreal

end StrongCoupling.Analysis.Riesz

end

section

open MeasureTheory Set Filter
open scoped InnerProductSpace
namespace StrongCoupling.Analysis.Riesz

theorem exists_nonnegative_compactTest_majorant (φ : Test) :
    ∃ Φ : Test, (∀ x, 0 ≤ (Φ.val x).re) ∧
      (∀ x, (Φ.val x).im = 0) ∧ ∀ x, ‖φ.val x‖ ≤ (Φ.val x).re := by
  obtain ⟨M, hM⟩ := φ.property.exists_bound_of_continuous φ.val.continuous
  have hMpos : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨R, hR, hs⟩ := φ.property.isBounded.subset_ball_lt 0 (0 : ℝ³)
  let Φ := Test.smul (M : ℂ) (compactScaledCutoff R hR)
  have he (x : ℝ³) : Φ.val x = (M * spatialCutoff R x : ℝ) := by
    simp only [Φ, Test.smul_apply, compactScaledCutoff_apply, Complex.ofReal_mul]
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro x
    rw [he, Complex.ofReal_re]
    exact mul_nonneg hMpos (spatialCutoff_nonneg R x)
  · intro x
    rw [he, Complex.ofReal_im]
  · intro x
    rw [he, Complex.ofReal_re]
    by_cases hx : φ.val x = 0
    · rw [hx, norm_zero]
      exact mul_nonneg hMpos (spatialCutoff_nonneg R x)
    · have hm : x ∈ tsupport (φ.val : ℝ³ → ℂ) :=
        subset_closure (Function.mem_support.mpr hx)
      have hxR : ‖x‖ ≤ R := by
        exact (show ‖x‖ < R by simpa only [Metric.mem_ball, dist_zero_right] using hs hm).le
      rw [spatialCutoff_eq_one hR hxR, mul_one]
      exact hM x

lemma testConvolutionLp_add (φ ψ : Test) :
    testConvolutionLp (Test.add φ ψ) =
      testConvolutionLp φ + testConvolutionLp ψ := by
  have he (x : ℝ³) :
      testConvolution (Test.add φ ψ) x =
        testConvolution φ x + testConvolution ψ x := by
    simp only [testConvolution_apply, Test.add_apply, smul_add]
    exact integral_add (integrable_testConvolution_integrand φ x)
      (integrable_testConvolution_integrand ψ x)
  apply Lp.ext
  filter_upwards [testConvolutionLp_ae (Test.add φ ψ),
    testConvolutionLp_ae φ, testConvolutionLp_ae ψ,
    Lp.coeFn_add (testConvolutionLp φ) (testConvolutionLp ψ)] with x ha hφ hψ hs
  simp only [Pi.add_apply] at hs
  rw [ha, hs, hφ, hψ, he]

lemma testConvolutionLp_smul (c : ℂ) (φ : Test) :
    testConvolutionLp (Test.smul c φ) = c • testConvolutionLp φ := by
  have he (x : ℝ³) :
      testConvolution (Test.smul c φ) x = c * testConvolution φ x := by
    simp only [testConvolution_apply, Test.smul_apply]
    calc
      _ = ∫ a, c * (rieszKernel a • φ.val (x - a)) := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun a => by simp only [Complex.real_smul]; ring)
      _ = _ := integral_const_mul c _
  apply Lp.ext
  filter_upwards [testConvolutionLp_ae (Test.smul c φ),
    testConvolutionLp_ae φ, Lp.coeFn_smul c (testConvolutionLp φ)] with x hc hφ hs
  simp only [Pi.smul_apply, smul_eq_mul] at hs
  rw [hc, hs, hφ, he]

/-- Signed real tests satisfy the finite ordinary Coulomb square formula. -/
theorem realTest_square_pairing (φ : Test)
    (hreal : ∀ x, (φ.val x).im = 0) :
    Integrable (fun q : ℝ³ × ℝ³ =>
      (φ.val q.1).re * (φ.val q.2).re * coulombKernel (q.1 - q.2)) volume ∧
    ‖testConvolutionLp φ‖ ^ 2 =
      ∫ q : ℝ³ × ℝ³,
        (φ.val q.1).re * (φ.val q.2).re * coulombKernel (q.1 - q.2) := by
  obtain ⟨Φ, hΦpos, hΦreal, hΦbound⟩ := exists_nonnegative_compactTest_majorant φ
  let U := Test.add Φ φ
  let V := Test.add Φ (Test.smul (-1) φ)
  have hU (x : ℝ³) : (U.val x).re = (Φ.val x).re + (φ.val x).re := by
    simp only [U, Test.add_apply, Complex.add_re]
  have hV (x : ℝ³) : (V.val x).re = (Φ.val x).re - (φ.val x).re := by
    simp [V, Test.add_apply, Test.smul_apply, sub_eq_add_neg]
  have hUp : ∀ x, 0 ≤ (U.val x).re := by
    intro x
    rw [hU]
    have hh := (Complex.abs_re_le_norm (φ.val x)).trans (hΦbound x)
    linarith [neg_abs_le (φ.val x).re]
  have hVp : ∀ x, 0 ≤ (V.val x).re := by
    intro x
    rw [hV]
    exact sub_nonneg.mpr ((le_abs_self _).trans
      ((Complex.abs_re_le_norm (φ.val x)).trans (hΦbound x)))
  have hUr : ∀ x, (U.val x).im = 0 := by
    intro x
    simp [U, Test.add_apply, hΦreal, hreal]
  have hVr : ∀ x, (V.val x).im = 0 := by
    intro x
    simp [V, Test.add_apply, Test.smul_apply, hΦreal, hreal]
  let Q := fun (t : Test) (q : ℝ³ × ℝ³) =>
    (t.val q.1).re * (t.val q.2).re * coulombKernel (q.1 - q.2)
  have hiΦ : Integrable (Q Φ) volume := (testConvolution_square_pairing Φ hΦpos hΦreal).1
  have hiU : Integrable (Q U) volume := (testConvolution_square_pairing U hUp hUr).1
  have hiV : Integrable (Q V) volume := (testConvolution_square_pairing V hVp hVr).1
  have hmeas : Measurable (Q φ) := by
    have hr := (Complex.continuous_re.comp φ.val.continuous).measurable
    exact ((hr.comp measurable_fst).mul (hr.comp measurable_snd)).mul
      (measurable_coulombKernel.comp (measurable_fst.sub measurable_snd))
  have hiφ : Integrable (Q φ) volume := by
    apply hiΦ.mono' hmeas.aestronglyMeasurable
    apply Eventually.of_forall
    intro q
    change ‖(φ.val q.1).re * (φ.val q.2).re * coulombKernel (q.1 - q.2)‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (coulombKernel_nonneg _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      ((Complex.abs_re_le_norm (φ.val q.1)).trans (hΦbound q.1))
      ((Complex.abs_re_le_norm (φ.val q.2)).trans (hΦbound q.2))
      (abs_nonneg _) (hΦpos _)) (coulombKernel_nonneg _)
  refine ⟨hiφ, ?_⟩
  have he : (∫ q, Q U q + Q V q) = ∫ q, 2 * (Q Φ q + Q φ q) := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro q
    dsimp only [Q]
    rw [hU, hU, hV, hV]
    ring
  rw [integral_add hiU hiV, integral_const_mul,
    integral_add hiΦ hiφ] at he
  rw [← norm_testConvolutionLp_sq U hUp hUr,
    ← norm_testConvolutionLp_sq V hVp hVr,
    ← norm_testConvolutionLp_sq Φ hΦpos hΦreal] at he
  simp only [U, V, testConvolutionLp_add, testConvolutionLp_smul,
    neg_one_smul, ← sub_eq_add_neg] at he
  have hp := parallelogram_law_with_norm ℂ (testConvolutionLp Φ) (testConvolutionLp φ)
  nlinarith [hp]

end StrongCoupling.Analysis.Riesz

end
