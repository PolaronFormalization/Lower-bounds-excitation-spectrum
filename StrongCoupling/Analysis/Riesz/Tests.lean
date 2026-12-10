module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import StrongCoupling.Analysis.Riesz.ConvolutionOperator
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Riesz.Fourier
public import StrongCoupling.Analysis.Riesz.MultiplierLimit
public import StrongCoupling.Analysis.Sobolev

/-!
# Convolution and symmetry on test functions
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter
open scoped ENNReal Convolution FourierTransform
namespace StrongCoupling.Analysis.Riesz

/-- The L¹ class of the finite-time heat kernel, with no alternative carrier. -/
def cutoffKernelLp (ε R : ℝ) (hε : 0 < ε) :
    Lp ℂ 1 (volume : Measure ℝ³) :=
  (memLp_one_iff_integrable.mpr (integrable_cutoffKernel (R := R) hε).ofReal).toLp
    (fun x => (cutoffKernel ε R x : ℂ))

lemma cutoffKernelLp_ae (ε R : ℝ) (hε : 0 < ε) :
    cutoffKernelLp ε R hε =ᵐ[volume]
      (fun x => (cutoffKernel ε R x : ℂ)) :=
  MemLp.coeFn_toLp _

private lemma physicalAmplitude_ne_zero : (dilationAmplitude ℝ³ (2 * Real.pi) : ℂ) ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  exact (Real.rpow_pos_of_pos fourierScale_pos _).ne'

/-- The exact symbol of the L¹ cutoff kernel, with the physical amplitude canceled. -/
lemma convolutionFourierSymbol_cutoffKernelLp {ε R : ℝ}
    (hε : 0 < ε) (hεR : ε ≤ R) (p : ℝ³) :
    convolutionFourierSymbol (cutoffKernelLp ε R hε) p =
      (cutoffMultiplier ε R ‖p‖ : ℂ) := by
  change 𝓕 (cutoffKernelLp ε R hε : ℝ³ → ℂ)
    ((2 * Real.pi)⁻¹ • p) = _
  rw [Real.fourier_congr_ae (cutoffKernelLp_ae ε R hε)]
  apply mul_left_cancel₀ physicalAmplitude_ne_zero
  rw [← fourierIntegral_eq_amplitude_mul_fourier,
    fourierIntegral_cutoffKernel hε hεR]
  simp only [cutoffMultiplier, multiplierIntegrand, Complex.ofReal_mul]
  push_cast
  ring

/-- The finite convolution is an global L² class. -/
def truncatedRieszTestConvolutionLp (ε R : ℝ) (hε : 0 < ε) (φ : Test) :
    L²₃ :=
  translationConvolution 2 (cutoffKernelLp ε R hε) (Test.toLp 2 φ)

lemma integrable_truncatedRieszTestConvolution_integrand (ε R : ℝ) (hε : 0 < ε)
    (φ : Test) (x : ℝ³) :
    Integrable (fun a => (cutoffKernel ε R a : ℂ) * φ.val (x - a)) volume := by
  have hi : Integrable (fun a : ℝ³ => (cutoffKernel ε R a : ℂ)) volume :=
    (integrable_cutoffKernel (R := R) hε).ofReal
  exact hi.mul_bdd (φ.val.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Eventually.of_forall (fun a => SchwartzMap.norm_le_seminorm ℝ φ.val (x - a)))

/-- Its spatial representative is the literal ordinary convolution of the cutoff kernel. -/
lemma truncatedRieszTestConvolutionLp_ae (ε R : ℝ) (hε : 0 < ε) (φ : Test) :
    truncatedRieszTestConvolutionLp ε R hε φ =ᵐ[volume]
      (fun x => ∫ a, (cutoffKernel ε R a : ℂ) * φ.val (x - a)) := by
  have he := ordinaryConvolution_eq_of_ae_eq 2 (cutoffKernelLp ε R hε)
    (Test.toLp 2 φ) (cutoffKernelLp_ae ε R hε)
    (Test.toLp_ae 2 φ)
  exact (translationConvolution_ae 2 (by norm_num) _ _).trans
    (Eventually.of_forall (fun x => congrFun he x))

/-- The finite L² convolution has exactly the finite scalar multiplier
on the Fourier integral of the given test. -/
theorem physicalFourier_truncatedRieszTestConvolutionLp_ae {ε R : ℝ}
    (hε : 0 < ε) (hεR : ε ≤ R) (φ : Test) :
    (physicalFourier ℝ³ ℂ) (truncatedRieszTestConvolutionLp ε R hε φ) =ᵐ[volume]
      (fun p => cutoffMultiplier ε R ‖p‖ • fourierIntegral φ.val p) := by
  unfold truncatedRieszTestConvolutionLp
  rw [physicalFourier_translationConvolution]
  let k := cutoffKernelLp ε R hε
  have hm := boundedMultiplier_ae (convolutionFourierSymbol k)
    (continuous_convolutionFourierSymbol k).measurable
    (Eventually.of_forall (norm_convolutionFourierSymbol_le k))
    ((physicalFourier ℝ³ ℂ) (Test.toLp 2 φ))
  filter_upwards [hm, physicalFourier_schwartz_ae φ.val] with p hm hp
  change convolutionFourierMultiplier k ((physicalFourier ℝ³ ℂ) (Test.toLp 2 φ)) p = _
  unfold convolutionFourierMultiplier
  rw [← hm]
  change convolutionFourierSymbol (cutoffKernelLp ε R hε) p •
    (physicalFourier ℝ³ ℂ) (Test.toLp 2 φ) p = _
  rw [convolutionFourierSymbol_cutoffKernelLp hε hεR]
  have hp' : (physicalFourier ℝ³ ℂ) (Test.toLp 2 φ) p = fourierIntegral φ.val p := hp
  rw [hp']
  simp only [smul_eq_mul, Complex.real_smul]

/-- The singular convolution uses Mathlib's existing bilinear convolution. -/
def testConvolution (φ : Test) : ℝ³ → ℂ :=
  rieszKernel ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (φ.val : ℝ³ → ℂ)

/-- Compact support and the proved local integrability of v give absolute
existence at every spatial point, including the point at the singularity. -/
theorem integrable_testConvolution_integrand (φ : Test)
    (x : ℝ³) :
    Integrable (fun a => rieszKernel a • φ.val (x - a)) volume := by
  exact φ.property.convolutionExists_right (L := ContinuousLinearMap.lsmul ℝ ℝ)
    locallyIntegrable_rieszKernel φ.val.continuous x

lemma testConvolution_apply (φ : Test) (x : ℝ³) :
    testConvolution φ x = ∫ a, rieszKernel a • φ.val (x - a) := rfl

/-- The singular convolution is already an continuous ordinary function;
its Fourier/L² limit identification is a further step. -/
theorem continuous_testConvolution (φ : Test) :
    Continuous (testConvolution φ) :=
  φ.property.continuous_convolution_right (L := ContinuousLinearMap.lsmul ℝ ℝ)
    locallyIntegrable_rieszKernel φ.val.continuous

end StrongCoupling.Analysis.Riesz

end

section

open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace StrongCoupling.Analysis.Riesz

lemma cutoffKernel_nonneg {ε R : ℝ} (hε : 0 < ε)
    (x : ℝ³) : 0 ≤ cutoffKernel ε R x := by
  unfold cutoffKernel
  apply mul_nonneg (by positivity)
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact mul_nonneg (Real.rpow_nonneg (hε.trans_le ht.1).le _)
    (heatKernel_nonneg (hε.trans_le ht.1) x)

/-- Domination is asserted away from the totalized singular point only. -/
lemma cutoffKernel_le_kernel {ε R : ℝ} (hε : 0 < ε)
    {x : ℝ³} (hx : x ≠ 0) :
    cutoffKernel ε R x ≤ rieszKernel x := by
  rw [rieszKernel_eq_heat hx]
  change (1 / Real.sqrt Real.pi) *
    (∫ t in Icc ε R, t ^ (-(1 : ℝ) / 2) * heatKernel t x) ≤ _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply setIntegral_mono_set (integrableOn_heatKernel_weighted_time hx)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (heatKernel_nonneg ht x)
  · exact Eventually.of_forall (fun t ht => hε.trans_le ht.1)

/-- The literal spatial cutoff convolutions for the same explicit time sequence. -/
def testCutoffFunction (n : ℕ) (φ : Test)
    (x : ℝ³) : ℂ :=
  ∫ a, (cutoffKernel (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) a : ℂ) * φ.val (x - a)

/-- The L² cutoff classes on that sequence. -/
def testCutoffClass (n : ℕ) (φ : Test) : L²₃ :=
  truncatedRieszTestConvolutionLp (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) (by positivity) φ

lemma testCutoffClass_ae (n : ℕ) (φ : Test) :
    testCutoffClass n φ =ᵐ[volume] testCutoffFunction n φ :=
  truncatedRieszTestConvolutionLp_ae _ _ (by positivity) φ

private lemma integrable_testConvolution_norm (φ : Test)
    (x : ℝ³) :
    Integrable (fun a => rieszKernel a * ‖φ.val (x - a)‖) volume := by
  have hi := (integrable_testConvolution_integrand φ x).norm
  have he : (fun a => ‖rieszKernel a • φ.val (x - a)‖) =
      (fun a => rieszKernel a * ‖φ.val (x - a)‖) := by
    funext a
    rw [norm_smul, Real.norm_of_nonneg (rieszKernel_nonneg a)]
  rw [he] at hi
  exact hi

/-- The spatial integral converges at every point by absolute singular-kernel domination. -/
theorem tendsto_testCutoffFunction (φ : Test)
    (x : ℝ³) :
    Tendsto (fun n : ℕ => testCutoffFunction n φ x) atTop (𝓝 (testConvolution φ x)) := by
  rw [testConvolution_apply]
  change Tendsto (fun n : ℕ => ∫ a,
    (cutoffKernel (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) a : ℂ) * φ.val (x - a))
    atTop (𝓝 (∫ a, rieszKernel a • φ.val (x - a)))
  apply tendsto_integral_of_dominated_convergence (fun a => rieszKernel a * ‖φ.val (x - a)‖)
  · intro n
    exact (integrable_truncatedRieszTestConvolution_integrand _ _ (by positivity) φ x).aestronglyMeasurable
  · exact integrable_testConvolution_norm φ x
  · intro n
    have hn : ∀ᵐ a : ℝ³ ∂volume, a ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hn] with a ha
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (cutoffKernel_nonneg (by positivity) a)]
    exact mul_le_mul_of_nonneg_right (cutoffKernel_le_kernel (by positivity) ha)
      (norm_nonneg _)
  · have hn : ∀ᵐ a : ℝ³ ∂volume, a ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hn] with a ha
    have ht := (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_cutoffKernel ha)).mul (tendsto_const_nhds (x := φ.val (x - a)))
    simpa only [Function.comp_def, Complex.real_smul] using ht

private lemma spatialTime_order (n : ℕ) :
    1 / ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]

lemma physicalFourier_testCutoffClass (n : ℕ) (φ : Test) :
    (physicalFourier ℝ³ ℂ) (testCutoffClass n φ) =
      (memLp_cutoffFourierTest n φ).toLp (cutoffFourierTest n φ) := by
  have he : (physicalFourier ℝ³ ℂ) (testCutoffClass n φ) =ᵐ[volume]
      cutoffFourierTest n φ :=
    physicalFourier_truncatedRieszTestConvolutionLp_ae (by positivity) (spatialTime_order n) φ
  apply Lp.ext
  exact he.trans (memLp_cutoffFourierTest n φ).coeFn_toLp.symm

/-- The inverse unitary image of the proved square-integrable test multiplier. -/
def testConvolutionLp (φ : Test) : L²₃ :=
  (physicalFourier ℝ³ ℂ).symm
    ((memLp_inverse_radius_physicalFourier_test φ).toLp (inverseRadiusFourierTest φ))

lemma tendsto_testCutoffClass (φ : Test) :
    Tendsto (fun n : ℕ => testCutoffClass n φ) atTop (𝓝 (testConvolutionLp φ)) := by
  have he (n : ℕ) : (physicalFourier ℝ³ ℂ).symm
      ((memLp_cutoffFourierTest n φ).toLp (cutoffFourierTest n φ)) =
      testCutoffClass n φ := by
    rw [← physicalFourier_testCutoffClass, (physicalFourier ℝ³ ℂ).symm_apply_apply]
  have ht := ((physicalFourier ℝ³ ℂ).symm.continuous.tendsto
    ((memLp_inverse_radius_physicalFourier_test φ).toLp (inverseRadiusFourierTest φ))).comp
      (tendsto_cutoffFourierTest_toLp φ)
  simpa only [Function.comp_def, he, testConvolutionLp] using ht

/-- An AE subsequence identifies the L² limit with the already continuous
ordinary singular convolution. -/
theorem testConvolutionLp_ae (φ : Test) :
    testConvolutionLp φ =ᵐ[volume] testConvolution φ := by
  obtain ⟨σ, hσ, hsub⟩ := exists_strictMono_tendsto_ae_representatives
    (tendsto_testCutoffClass φ) (fun n => (testCutoffClass_ae n φ).symm)
    (Eventually.of_forall (fun _ => rfl))
  filter_upwards [hsub] with x hx
  exact tendsto_nhds_unique hx ((tendsto_testCutoffFunction φ x).comp hσ.tendsto_atTop)

theorem memLp_testConvolution (φ : Test) :
    MemLp (testConvolution φ) 2 volume :=
  (Lp.memLp (testConvolutionLp φ)).ae_eq (testConvolutionLp_ae φ)

/-- The L² class of v*φ has exactly the inverse-radius physical Fourier image. -/
theorem physicalFourier_testConvolution (φ : Test) :
    (physicalFourier ℝ³ ℂ) ((memLp_testConvolution φ).toLp (testConvolution φ)) =
      (memLp_inverse_radius_physicalFourier_test φ).toLp (inverseRadiusFourierTest φ) := by
  have he : (memLp_testConvolution φ).toLp (testConvolution φ) = testConvolutionLp φ := by
    apply Lp.ext
    exact (memLp_testConvolution φ).coeFn_toLp.trans (testConvolutionLp_ae φ).symm
  rw [he, testConvolutionLp, (physicalFourier ℝ³ ℂ).apply_symm_apply]

end StrongCoupling.Analysis.Riesz

end

section

open MeasureTheory Filter
open scoped InnerProductSpace
namespace StrongCoupling.Analysis.Riesz

private lemma physicalFourier_testValue_ae (φ : Test) :
    (physicalFourier ℝ³ ℂ) (testConvolutionLp φ) =ᵐ[volume] inverseRadiusFourierTest φ := by
  unfold testConvolutionLp
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (memLp_inverse_radius_physicalFourier_test φ).coeFn_toLp

/-- The test L² values have a symmetric conjugate-first Hilbert pairing. -/
theorem inner_testConvolution_symmetric (φ ψ : Test) :
    ⟪Test.toLp 2 φ, testConvolutionLp ψ⟫_ℂ =
      ⟪testConvolutionLp φ, Test.toLp 2 ψ⟫_ℂ := by
  calc
    _ = ⟪(physicalFourier ℝ³ ℂ) (Test.toLp 2 φ),
        (physicalFourier ℝ³ ℂ) (testConvolutionLp ψ)⟫_ℂ :=
      ((physicalFourier ℝ³ ℂ).inner_map_map
        (Test.toLp 2 φ) (testConvolutionLp ψ)).symm
    _ = ⟪(physicalFourier ℝ³ ℂ) (testConvolutionLp φ),
        (physicalFourier ℝ³ ℂ) (Test.toLp 2 ψ)⟫_ℂ := by
      rw [L2.inner_def, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [physicalFourier_schwartz_ae φ.val, physicalFourier_schwartz_ae ψ.val,
        physicalFourier_testValue_ae φ, physicalFourier_testValue_ae ψ]
        with k hφ hψ hrφ hrψ
      have hφ' : (physicalFourier ℝ³ ℂ) (Test.toLp 2 φ) k =
          fourierIntegral φ.val k := hφ
      have hψ' : (physicalFourier ℝ³ ℂ) (Test.toLp 2 ψ) k =
          fourierIntegral ψ.val k := hψ
      rw [hφ', hψ', hrφ, hrψ]
      change ⟪fourierIntegral φ.val k,
        (‖k‖⁻¹ : ℝ) • fourierIntegral ψ.val k⟫_ℂ =
        ⟪(‖k‖⁻¹ : ℝ) • fourierIntegral φ.val k, fourierIntegral ψ.val k⟫_ℂ
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ),
        inner_smul_real_right, inner_smul_real_left]
    _ = _ := (physicalFourier ℝ³ ℂ).inner_map_map
      (testConvolutionLp φ) (Test.toLp 2 ψ)

private lemma test_pairing_left_ae (φ ψ : Test) :
    (fun x => ⟪(Test.toLp 2 φ) x, testConvolutionLp ψ x⟫_ℂ) =ᵐ[volume]
      (fun x => star (φ.val x) * testConvolution ψ x) := by
  filter_upwards [Test.toLp_ae 2 φ, testConvolutionLp_ae ψ] with x hφ hψ
  rw [hφ, hψ]
  simp only [RCLike.inner_apply', starRingEnd_apply]

private lemma test_pairing_right_ae (φ ψ : Test) :
    (fun x => ⟪testConvolutionLp φ x, (Test.toLp 2 ψ) x⟫_ℂ) =ᵐ[volume]
      (fun x => star (testConvolution φ x) * ψ.val x) := by
  filter_upwards [testConvolutionLp_ae φ, Test.toLp_ae 2 ψ] with x hφ hψ
  rw [hφ, hψ]
  simp only [RCLike.inner_apply', starRingEnd_apply]

/-- Absolute integrability is obtained from the square-integrable spatial values. -/
lemma integrable_star_test_mul_testConvolution (φ ψ : Test) :
    Integrable (fun x => star (φ.val x) * testConvolution ψ x) volume :=
  (L2.integrable_inner (𝕜 := ℂ) (Test.toLp 2 φ) (testConvolutionLp ψ)).congr
    (test_pairing_left_ae φ ψ)

lemma integrable_star_testConvolution_mul_test (φ ψ : Test) :
    Integrable (fun x => star (testConvolution φ x) * ψ.val x) volume :=
  (L2.integrable_inner (𝕜 := ℂ) (testConvolutionLp φ) (Test.toLp 2 ψ)).congr
    (test_pairing_right_ae φ ψ)

lemma integral_star_test_mul_testConvolution (φ ψ : Test) :
    (∫ x, star (φ.val x) * testConvolution ψ x) =
      ⟪Test.toLp 2 φ, testConvolutionLp ψ⟫_ℂ := by
  rw [L2.inner_def]
  exact integral_congr_ae (test_pairing_left_ae φ ψ).symm

lemma integral_star_testConvolution_mul_test (φ ψ : Test) :
    (∫ x, star (testConvolution φ x) * ψ.val x) =
      ⟪testConvolutionLp φ, Test.toLp 2 ψ⟫_ℂ := by
  rw [L2.inner_def]
  exact integral_congr_ae (test_pairing_right_ae φ ψ).symm

/-- The ordinary convolution is conjugate-first symmetric on complex tests. -/
theorem testConvolution_pairing_symmetric (φ ψ : Test) :
    (∫ x, star (φ.val x) * testConvolution ψ x) =
      ∫ x, star (testConvolution φ x) * ψ.val x := by
  rw [integral_star_test_mul_testConvolution, integral_star_testConvolution_mul_test]
  exact inner_testConvolution_symmetric φ ψ

end StrongCoupling.Analysis.Riesz

end
