module

public import MathPhys.Analysis.Fourier.Physical
public import StrongCoupling.Analysis.Riesz.ConvolutionOperator
public import StrongCoupling.Analysis.Riesz.Representation
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.EllipticRegularity
public import StrongCoupling.Analysis.Sobolev.YukawaConvolution

/-!
# Yukawa convolution solves the shifted Laplace equation

The Fourier multiplier for convolution with the Yukawa kernel is 1 / (|k|² + μ).
The resulting L² map gives the unique weak solution for μ > 0.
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

def yukawaKernelL1 (μ : ℝ) (hμ : 0 < μ) :
    Lp ℂ 1 (volume : Measure ℝ³) :=
  (memLp_one_iff_integrable.mpr (yukawaKernel_integrable hμ).ofReal).toLp
    (fun x => (yukawaKernel μ x : ℂ))

lemma yukawaKernelL1_ae (μ : ℝ) (hμ : 0 < μ) :
    yukawaKernelL1 μ hμ =ᵐ[volume] fun x => (yukawaKernel μ x : ℂ) :=
  MemLp.coeFn_toLp _

/-- Convolution with the Yukawa kernel on L²(ℝ³). -/
def yukawaInverse (μ : ℝ) (hμ : 0 < μ) : L²₃ →L[ℂ] L²₃ :=
  translationConvolutionCLM 2 (by norm_num) (yukawaKernelL1 μ hμ)

lemma convolutionFourierSymbol_yukawa (μ : ℝ) (hμ : 0 < μ)
    (k : ℝ³) :
    convolutionFourierSymbol (yukawaKernelL1 μ hμ) k =
      (((‖k‖ ^ 2 + μ)⁻¹ : ℝ) : ℂ) := by
  unfold convolutionFourierSymbol
  rw [Real.fourier_congr_ae (yukawaKernelL1_ae μ hμ)]
  exact fourier_yukawaKernel_scaled hμ k

theorem yukawaInverse_fourier_ae (μ : ℝ) (hμ : 0 < μ) (f : L²₃) :
    (physicalFourier ℝ³ ℂ) (yukawaInverse μ hμ f) =ᵐ[volume]
      fun k => (((‖k‖ ^ 2 + μ)⁻¹ : ℝ) : ℂ) * (physicalFourier ℝ³ ℂ) f k := by
  change (physicalFourier ℝ³ ℂ) (translationConvolution 2 (yukawaKernelL1 μ hμ) f) =ᵐ[volume] _
  rw [physicalFourier_translationConvolution]
  have hm := boundedMultiplier_ae (convolutionFourierSymbol (yukawaKernelL1 μ hμ))
    (continuous_convolutionFourierSymbol _).measurable
    (Eventually.of_forall (norm_convolutionFourierSymbol_le _)) ((physicalFourier ℝ³ ℂ) f)
  filter_upwards [hm] with k hk
  change convolutionFourierSymbol (yukawaKernelL1 μ hμ) k • (physicalFourier ℝ³ ℂ) f k =
    convolutionFourierMultiplier (yukawaKernelL1 μ hμ) ((physicalFourier ℝ³ ℂ) f) k at hk
  rw [← hk]
  simp only [smul_eq_mul, convolutionFourierSymbol_yukawa]

lemma yukawaInverse_fourier_equation (μ : ℝ) (hμ : 0 < μ) (f : L²₃) :
    (fun k => ((‖k‖ ^ 2 + μ : ℝ) : ℂ) *
      (physicalFourier ℝ³ ℂ) (yukawaInverse μ hμ f) k) =ᵐ[volume] (physicalFourier ℝ³ ℂ) f := by
  filter_upwards [yukawaInverse_fourier_ae μ hμ f] with k hk
  rw [hk, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hμ)),
    Complex.ofReal_one, one_mul]

theorem yukawaInverse_weakLaplacianEquation (μ : ℝ) (hμ : 0 < μ) (f : L²₃) :
    WeakLaplacianEquation μ (yukawaInverse μ hμ f) f :=
  weakLaplacianEquation_of_fourier_ae μ _ _ (yukawaInverse_fourier_equation μ hμ f)

theorem yukawaInverse_unique (μ : ℝ) (hμ : 0 < μ) (f u : L²₃)
    (hu : WeakLaplacianEquation μ u f) : u = yukawaInverse μ hμ f :=
  weakLaplacianEquation_unique hμ hu (yukawaInverse_weakLaplacianEquation μ hμ f)

theorem yukawaInverse_mem_sobolev (μ : ℝ) (hμ : 0 < μ) (f : L²₃) :
    ∃ g : WeakSpace 2, g.val (MultiIndex.zero 2) = yukawaInverse μ hμ f := by
  have hf₀ : ∃ g : WeakSpace 0, g.val (MultiIndex.zero 0) = f := by
    apply (exists_weakSpace_iff_weightedFourier 0 f).mpr
    simpa only [Nat.cast_zero, zero_div, Real.rpow_zero, Complex.ofReal_one, one_mul]
      using Lp.memLp ((physicalFourier ℝ³ ℂ) f)
  obtain ⟨f₀, hf₀⟩ := hf₀
  have he : (fun k => ((‖k‖ ^ 2 + μ : ℝ) : ℂ) *
      (physicalFourier ℝ³ ℂ) (yukawaInverse μ hμ f) k) =ᵐ[volume]
        (physicalFourier ℝ³ ℂ) (f₀.val (MultiIndex.zero 0)) := by
    rw [hf₀]
    exact yukawaInverse_fourier_equation μ hμ f
  obtain ⟨g, hg, _⟩ := exists_weakSpace_of_fourier_resolvent μ hμ
    (yukawaInverse μ hμ f) f₀ he
  exact ⟨g, hg⟩

theorem yukawaInverse_ae_integral (μ : ℝ) (hμ : 0 < μ) (f : L²₃) :
    yukawaInverse μ hμ f =ᵐ[volume] yukawaConvolution μ f := by
  have he := ordinaryConvolution_eq_of_ae_eq 2 (yukawaKernelL1 μ hμ) f
    (yukawaKernelL1_ae μ hμ) (EventuallyEq.rfl : (f : ℝ³ → ℂ) =ᵐ[volume] f)
  change translationConvolution 2 (yukawaKernelL1 μ hμ) f =ᵐ[volume] _
  refine (translationConvolution_ae 2 (by norm_num) (yukawaKernelL1 μ hμ) f).trans ?_
  apply Eventually.of_forall
  intro x
  rw [he]
  change ((fun y => (yukawaKernel μ y : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
    (f : ℝ³ → ℂ)) x = yukawaConvolution μ f x
  exact convolution_eq_swap (L := ContinuousLinearMap.mul ℂ ℂ)
    (μ := (volume : Measure ℝ³))
    (f := fun y => (yukawaKernel μ y : ℂ))
    (g := (f : ℝ³ → ℂ)) (x := x)

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter
namespace StrongCoupling.Analysis.Sobolev

theorem inverseFourierIntegral_yukawa (μ : ℝ) (hμ : 0 < μ)
    (ρ : ℝ³ → ℂ) (h1 : Integrable ρ volume)
    (h2 : MemLp ρ 2 volume)
    (hw1 : Integrable (fun k => (‖k‖ ^ 2 + μ)⁻¹ • fourierIntegral ρ k) volume) :
    inverseFourierIntegral (fun k => (‖k‖ ^ 2 + μ)⁻¹ • fourierIntegral ρ k) =
      yukawaConvolution μ ρ := by
  let f := h2.toLp ρ
  let y := yukawaInverse μ hμ f
  let w := fun k : ℝ³ => (‖k‖ ^ 2 + μ)⁻¹ • fourierIntegral ρ k
  have hf : (physicalFourier ℝ³ ℂ) y =ᵐ[volume] w := by
    filter_upwards [yukawaInverse_fourier_ae μ hμ f,
      fourierIntegral_compat ρ h1 h2] with k hy hρ
    rw [hy]
    change (((‖k‖ ^ 2 + μ)⁻¹ : ℝ) : ℂ) * (physicalFourier ℝ³ ℂ) f k =
      (‖k‖ ^ 2 + μ)⁻¹ • fourierIntegral ρ k
    rw [hρ]
    exact Complex.real_smul.symm
  have hw2 : MemLp w 2 volume := (memLp_congr_ae hf).mp (Lp.memLp ((physicalFourier ℝ³ ℂ) y))
  have hclass : hw2.toLp w = (physicalFourier ℝ³ ℂ) y :=
    Lp.ext (hw2.coeFn_toLp.trans hf.symm)
  have hi : inverseFourierIntegral w =ᵐ[volume] y := by
    have h := inverseFourierIntegral_compat w hw1 hw2
    simpa only [hclass, LinearIsometryEquiv.symm_apply_apply] using h
  have hyraw (x : ℝ³) : yukawaConvolution μ f x = yukawaConvolution μ ρ x := by
    apply integral_congr_ae
    filter_upwards [h2.coeFn_toLp] with z hz
    exact congrArg (fun a : ℂ => (yukawaKernel μ (x-z) : ℂ) * a) hz
  have hiy : inverseFourierIntegral w =ᵐ[volume] yukawaConvolution μ ρ := by
    exact hi.trans ((yukawaInverse_ae_integral μ hμ f).trans
      (Eventually.of_forall hyraw))
  exact (Continuous.ae_eq_iff_eq volume (inverseFourierIntegral_continuous w hw1)
    (continuous_yukawaConvolution hμ h2)).mp hiy

end StrongCoupling.Analysis.Sobolev

end
