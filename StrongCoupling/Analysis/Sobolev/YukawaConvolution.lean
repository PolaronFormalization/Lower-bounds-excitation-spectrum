module

public import MathPhys.Analysis.Fourier.Physical
public import StrongCoupling.Analysis.Riesz.Compatibility
public import StrongCoupling.Analysis.Riesz.ConvolutionOperator
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.YukawaFourier

/-!
# Yukawa convolution in momentum and position space
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter
open scoped FourierTransform Convolution
namespace StrongCoupling.Analysis.Sobolev

theorem fourierIntegral_yukawaKernel {μ : ℝ} (hμ : 0 < μ)
    (k : ℝ³) :
    fourierIntegral (fun x => (yukawaKernel μ x : ℂ)) k =
      (dilationAmplitude ℝ³ (2 * Real.pi) : ℂ) * (((‖k‖ ^ 2 + μ)⁻¹ : ℝ) : ℂ) := by
  by_cases hk : k = 0
  · subst k
    unfold fourierIntegral
    have hp (x : ℝ³) : fourierPhase 0 x = 1 := by
      simp [fourierPhase]
    simp_rw [hp, one_smul]
    rw [integral_complex_ofReal, integral_yukawaKernel hμ]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add, smul_eq_mul]
  · rw [fourierIntegral_yukawa_eq_axis]
    unfold fourierIntegral
    simp only [smul_eq_mul]
    rw [integral_yukawa_phase_axis hμ (norm_pos_iff.mpr hk)]

private lemma yukawaFourierAmplitude_ne_zero :
    (dilationAmplitude ℝ³ (2 * Real.pi) : ℂ) ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  exact (Real.rpow_pos_of_pos fourierScale_pos _).ne'

lemma fourier_yukawaKernel_scaled {μ : ℝ} (hμ : 0 < μ)
    (k : ℝ³) :
    𝓕 (fun x => (yukawaKernel μ x : ℂ)) ((2 * Real.pi)⁻¹ • k) =
      (((‖k‖ ^ 2 + μ)⁻¹ : ℝ) : ℂ) := by
  apply mul_left_cancel₀ yukawaFourierAmplitude_ne_zero
  rw [← fourierIntegral_eq_amplitude_mul_fourier]
  exact fourierIntegral_yukawaKernel hμ k

lemma yukawaKernel_complex_memLp_two {μ : ℝ} (hμ : 0 < μ) :
    MemLp (fun x => (yukawaKernel μ x : ℂ)) 2
      (volume : Measure ℝ³) :=
  (yukawaKernel_memLp_two hμ).ofReal

theorem physicalFourier_yukawaKernel_ae {μ : ℝ} (hμ : 0 < μ) :
    (physicalFourier ℝ³ ℂ) ((yukawaKernel_complex_memLp_two hμ).toLp
      (fun x => (yukawaKernel μ x : ℂ))) =ᵐ[volume]
      (fun k => (dilationAmplitude ℝ³ (2 * Real.pi) : ℂ) *
        (((‖k‖ ^ 2 + μ)⁻¹ : ℝ) : ℂ)) := by
  have hc := fourierIntegral_compat
    (fun x => (yukawaKernel μ x : ℂ)) (yukawaKernel_integrable hμ).ofReal
    (yukawaKernel_complex_memLp_two hμ)
  filter_upwards [hc] with k hk
  exact hk.symm.trans (fourierIntegral_yukawaKernel hμ k)

theorem fourierIntegral_yukawa_convolution {μ : ℝ} (hμ : 0 < μ)
    {f : ℝ³ → ℂ} (hf : Integrable f volume)
    (k : ℝ³) :
    fourierIntegral
      ((fun x => (yukawaKernel μ x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) k =
      (((‖k‖ ^ 2 + μ)⁻¹ : ℝ) : ℂ) * fourierIntegral f k := by
  have hh : Integrable (fun x => (yukawaKernel μ x : ℂ)) volume :=
    (yukawaKernel_integrable hμ).ofReal
  rw [fourierIntegral_eq_amplitude_mul_fourier, Real.fourier_mul_convolution_eq hh hf,
    fourier_yukawaKernel_scaled hμ k, fourierIntegral_eq_amplitude_mul_fourier]
  ring

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter
open scoped InnerProductSpace
namespace StrongCoupling.Analysis.Sobolev

def yukawaConvolution (μ : ℝ) (f : ℝ³ → ℂ)
    (x : ℝ³) : ℂ :=
  ∫ y, (yukawaKernel μ (x - y) : ℂ) * f y

private lemma translated_yukawaClass_ae {μ : ℝ} (hμ : 0 < μ)
    (x : ℝ³) :
    lpTranslation 2 x ((yukawaKernel_complex_memLp_two hμ).toLp
      (fun y => (yukawaKernel μ y : ℂ))) =ᵐ[volume]
        (fun y => (yukawaKernel μ (x - y) : ℂ)) := by
  have hmp := measurePreserving_sub_right (volume : Measure ℝ³) x
  have hy := hmp.quasiMeasurePreserving.ae (yukawaKernel_complex_memLp_two hμ).coeFn_toLp
  filter_upwards [lpTranslation_ae 2 x
    ((yukawaKernel_complex_memLp_two hμ).toLp (fun y => (yukawaKernel μ y : ℂ))), hy]
      with y ht hy
  rw [ht, hy]
  simp only [yukawaKernel, norm_sub_rev]

private lemma yukawaPairing_ae {μ : ℝ} (hμ : 0 < μ)
    {f : ℝ³ → ℂ} (hf : MemLp f 2 volume)
    (x : ℝ³) :
    (fun y => ⟪lpTranslation 2 x ((yukawaKernel_complex_memLp_two hμ).toLp
        (fun z => (yukawaKernel μ z : ℂ))) y, hf.toLp f y⟫_ℂ) =ᵐ[volume]
      (fun y => (yukawaKernel μ (x - y) : ℂ) * f y) := by
  filter_upwards [translated_yukawaClass_ae hμ x, hf.coeFn_toLp] with y hy hfy
  rw [hy, hfy]
  simp only [RCLike.inner_apply', starRingEnd_apply]
  rw [show star (yukawaKernel μ (x - y) : ℂ) = (yukawaKernel μ (x - y) : ℂ) from
    RCLike.conj_ofReal _]

theorem integrable_yukawaConvolution {μ : ℝ} (hμ : 0 < μ)
    {f : ℝ³ → ℂ} (hf : MemLp f 2 volume)
    (x : ℝ³) :
    Integrable (fun y => (yukawaKernel μ (x - y) : ℂ) * f y) volume :=
  (L2.integrable_inner
    (lpTranslation 2 x ((yukawaKernel_complex_memLp_two hμ).toLp
      (fun z => (yukawaKernel μ z : ℂ)))) (hf.toLp f)).congr (yukawaPairing_ae hμ hf x)

lemma yukawaConvolution_eq_inner {μ : ℝ} (hμ : 0 < μ)
    {f : ℝ³ → ℂ} (hf : MemLp f 2 volume)
    (x : ℝ³) :
    yukawaConvolution μ f x =
      ⟪lpTranslation 2 x ((yukawaKernel_complex_memLp_two hμ).toLp
        (fun z => (yukawaKernel μ z : ℂ))), hf.toLp f⟫_ℂ := by
  rw [L2.inner_def]
  exact (integral_congr_ae (yukawaPairing_ae hμ hf x)).symm

theorem continuous_yukawaConvolution {μ : ℝ} (hμ : 0 < μ)
    {f : ℝ³ → ℂ} (hf : MemLp f 2 volume) :
    Continuous (yukawaConvolution μ f) := by
  have he : yukawaConvolution μ f = fun x =>
      ⟪lpTranslation 2 x ((yukawaKernel_complex_memLp_two hμ).toLp
        (fun z => (yukawaKernel μ z : ℂ))), hf.toLp f⟫_ℂ :=
    funext (yukawaConvolution_eq_inner hμ hf)
  rw [he]
  exact (((continuous_lpTranslation 2 (by norm_num)).comp
    (continuous_id.prodMk continuous_const)).inner continuous_const)

theorem norm_yukawaConvolution_le {μ : ℝ} (hμ : 0 < μ)
    {f : ℝ³ → ℂ} (hf : MemLp f 2 volume)
    (x : ℝ³) :
    ‖yukawaConvolution μ f x‖ ≤
      ‖(yukawaKernel_complex_memLp_two hμ).toLp (fun z => (yukawaKernel μ z : ℂ))‖ *
        ‖hf.toLp f‖ := by
  rw [yukawaConvolution_eq_inner hμ hf]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometry.norm_map])

end StrongCoupling.Analysis.Sobolev

end
