module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.Analysis.Fourier.Convolution
public import StrongCoupling.Analysis.Riesz.Compatibility
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Riesz.Fourier
public import StrongCoupling.Analysis.Riesz.Transform
public import StrongCoupling.Analysis.Sobolev

/-!
# The Fourier multiplier of an integrable convolution kernel
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory
open scoped ENNReal
namespace StrongCoupling.Analysis.Riesz

def translationConvolutionLinearMap (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (k : Lp ℂ 1 (volume : Measure ℝ³)) :
    Lp ℂ p (volume : Measure ℝ³) →ₗ[ℂ]
      Lp ℂ p (volume : Measure ℝ³) where
  toFun := translationConvolution p k
  map_add' u v := by
    unfold translationConvolution
    simp_rw [map_add, smul_add]
    exact integral_add (integrable_translationConvolution p hp k u)
      (integrable_translationConvolution p hp k v)
  map_smul' c u := by
    change translationConvolution p k (c • u) = c • translationConvolution p k u
    unfold translationConvolution
    simp_rw [map_smul, smul_comm (k _) c]
    exact integral_smul c _

/-- Actual convolution by an L¹ kernel, as a bounded linear map on the original Lᵖ. -/
def translationConvolutionCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (k : Lp ℂ 1 (volume : Measure ℝ³)) :
    Lp ℂ p (volume : Measure ℝ³) →L[ℂ]
      Lp ℂ p (volume : Measure ℝ³) :=
  (translationConvolutionLinearMap p hp k).mkContinuous ‖k‖
    (norm_translationConvolution_le p k)

@[simp] lemma translationConvolutionCLM_apply (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (k : Lp ℂ 1 (volume : Measure ℝ³))
    (u : Lp ℂ p (volume : Measure ℝ³)) :
    translationConvolutionCLM p hp k u = translationConvolution p k u := rfl

lemma norm_translationConvolutionCLM_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (k : Lp ℂ 1 (volume : Measure ℝ³)) :
    ‖translationConvolutionCLM p hp k‖ ≤ ‖k‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  exact norm_translationConvolution_le p k

end StrongCoupling.Analysis.Riesz

end

section

open MeasureTheory
open scoped FourierTransform Convolution InnerProductSpace
namespace StrongCoupling.Analysis.Riesz

/-- Multiplicative notation for the already verified physical Fourier scaling. -/
lemma fourierIntegral_eq_amplitude_mul_fourier (f : ℝ³ → ℂ)
    (p : ℝ³) :
    fourierIntegral f p = (dilationAmplitude ℝ³ (2 * Real.pi) : ℂ) *
      𝓕 f ((2 * Real.pi)⁻¹ • p) := by
  simpa only [smul_eq_mul] using fourierIntegral_eq_scaled_fourier f p

private lemma physicalAmplitude_ne_zero : (dilationAmplitude ℝ³ (2 * Real.pi) : ℂ) ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  exact (Real.rpow_pos_of_pos fourierScale_pos _).ne'

/-- The normalized Gaussian identity at the frequency used by the physical transform. -/
lemma fourier_heatKernel_scaled {t : ℝ} (ht : 0 < t)
    (p : ℝ³) :
    𝓕 (fun x : ℝ³ => (heatKernel t x : ℂ))
      ((2 * Real.pi)⁻¹ • p) = (Real.exp (-t * ‖p‖ ^ 2) : ℂ) := by
  apply mul_left_cancel₀ physicalAmplitude_ne_zero
  rw [← fourierIntegral_eq_amplitude_mul_fourier]
  exact fourierIntegral_heatKernel ht p

/-- Actual positive-time heat convolution multiplies the ordinary physical Fourier
integral by exactly `exp(-t|p|²)`: its Gaussian amplitude cancels the convolution factor. -/
theorem fourierIntegral_heat_convolution {t : ℝ} (ht : 0 < t)
    {f : ℝ³ → ℂ} (hf : Integrable f volume)
    (p : ℝ³) :
    fourierIntegral
      ((fun x : ℝ³ => (heatKernel t x : ℂ))
        ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) p =
      (Real.exp (-t * ‖p‖ ^ 2) : ℂ) * fourierIntegral f p := by
  have hh : Integrable (fun x : ℝ³ => (heatKernel t x : ℂ)) volume :=
    (integrable_heatKernel ht).ofReal
  rw [fourierIntegral_eq_amplitude_mul_fourier, Real.fourier_mul_convolution_eq hh hf,
    fourier_heatKernel_scaled ht p, fourierIntegral_eq_amplitude_mul_fourier]
  ring

/-- The ordinary convolution appearing in the multiplier identity is genuinely integrable. -/
lemma integrable_heat_convolution {t : ℝ} (ht : 0 < t)
    {f : ℝ³ → ℂ} (hf : Integrable f volume) :
    Integrable ((fun x : ℝ³ => (heatKernel t x : ℂ))
      ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) volume := by
  have hh : Integrable (fun x : ℝ³ => (heatKernel t x : ℂ))
      (volume : Measure ℝ³) := (integrable_heatKernel ht).ofReal
  exact Integrable.integrable_convolution (L := ContinuousLinearMap.mul ℂ ℂ) hh hf

end StrongCoupling.Analysis.Riesz

end

section

open MeasureTheory Filter
open scoped FourierTransform Convolution ENNReal
namespace StrongCoupling.Analysis.Riesz

def convolutionFourierSymbol
    (k : Lp ℂ 1 (volume : Measure ℝ³))
    (p : ℝ³) : ℂ :=
  𝓕 (k : ℝ³ → ℂ) ((2 * Real.pi)⁻¹ • p)

lemma continuous_convolutionFourierSymbol
    (k : Lp ℂ 1 (volume : Measure ℝ³)) :
    Continuous (convolutionFourierSymbol k) := by
  have hs : Continuous (fun p : ℝ³ =>
      ((2 * Real.pi)⁻¹ : ℝ) • p) :=
    (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ³) ((2 * Real.pi)⁻¹ : ℝ)).continuous
  change Continuous (fun p : ℝ³ =>
    Real.Lp.fourierTransform k (((2 * Real.pi)⁻¹ : ℝ) • p))
  exact (Real.Lp.fourierTransform k).continuous.comp hs

lemma norm_convolutionFourierSymbol_le
    (k : Lp ℂ 1 (volume : Measure ℝ³)) (p : ℝ³) :
    ‖convolutionFourierSymbol k p‖ ≤ ‖k‖ := by
  exact (Real.norm_fourier_le_integral_norm _ _).trans
    (L1.norm_eq_integral_norm k).symm.le

def convolutionFourierMultiplier
    (k : Lp ℂ 1 (volume : Measure ℝ³)) :
    L²₃ →L[ℂ] L²₃ :=
  boundedMultiplier (convolutionFourierSymbol k)
    (continuous_convolutionFourierSymbol k).measurable
    (Eventually.of_forall (norm_convolutionFourierSymbol_le k))

lemma fourierIntegral_convolution {f g : ℝ³ → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) (p : ℝ³) :
    fourierIntegral (f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) p =
      𝓕 f ((2 * Real.pi)⁻¹ • p) * fourierIntegral g p := by
  rw [fourierIntegral_eq_amplitude_mul_fourier, Real.fourier_mul_convolution_eq hf hg,
    fourierIntegral_eq_amplitude_mul_fourier]
  ring

/-- No pointwise Fourier transform of an arbitrary L² representative is asserted. -/
theorem physicalFourier_translationConvolution
    (k : Lp ℂ 1 (volume : Measure ℝ³)) (u : L²₃) :
    (physicalFourier ℝ³ ℂ) (translationConvolution 2 k u) =
      convolutionFourierMultiplier k ((physicalFourier ℝ³ ℂ) u) := by
  have hd := Test.denseRange_toLp 2 (by norm_num)
  refine hd.induction_on u (isClosed_eq
    ((physicalFourier ℝ³ ℂ).continuous.comp
      (translationConvolutionCLM 2 (by norm_num) k).continuous)
    ((convolutionFourierMultiplier k).continuous.comp (physicalFourier ℝ³ ℂ).continuous)) ?_
  intro φ
  let v := Test.toLp 2 φ
  let c := (k : ℝ³ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
    (φ.val : ℝ³ → ℂ)
  have he := ordinaryConvolution_eq_of_ae_eq 2 k v
    (EventuallyEq.rfl : (k : ℝ³ → ℂ) =ᵐ[volume] k)
    (Test.toLp_ae 2 φ)
  have hae : translationConvolution 2 k v =ᵐ[volume] c :=
    (translationConvolution_ae 2 (by norm_num) k v).trans
      (Eventually.of_forall (fun x => congrFun he x))
  have hc₂ : MemLp c 2 (volume : Measure ℝ³) :=
    (Lp.memLp (translationConvolution 2 k v)).ae_eq hae
  have hclass : hc₂.toLp c = translationConvolution 2 k v := by
    apply Lp.ext
    exact hc₂.coeFn_toLp.trans (EventuallyEq.symm hae)
  have hc₁ : Integrable c volume :=
    Integrable.integrable_convolution (L := ContinuousLinearMap.mul ℂ ℂ)
      (L1.integrable_coeFn k) φ.val.integrable
  have hfourier := fourierIntegral_compat c hc₁ hc₂
  rw [hclass] at hfourier
  have hm := boundedMultiplier_ae (convolutionFourierSymbol k)
    (continuous_convolutionFourierSymbol k).measurable
    (Eventually.of_forall (norm_convolutionFourierSymbol_le k))
    ((physicalFourier ℝ³ ℂ) v)
  have hφ := physicalFourier_schwartz_ae φ.val
  apply Lp.ext
  filter_upwards [hfourier, hm, hφ] with p hp hm hφ
  change (physicalFourier ℝ³ ℂ) (translationConvolution 2 k v) p =
    convolutionFourierMultiplier k ((physicalFourier ℝ³ ℂ) v) p
  rw [← hp]
  rw [fourierIntegral_convolution (L1.integrable_coeFn k) φ.val.integrable]
  change convolutionFourierSymbol k p * fourierIntegral φ.val p = _
  rw [← hφ]
  exact hm

end StrongCoupling.Analysis.Riesz

end
