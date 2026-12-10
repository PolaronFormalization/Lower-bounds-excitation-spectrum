import ExcitationLowerBound.Center.Geometry.CoordinateWordLocalCongruence
import ExcitationLowerBound.Center.Geometry.PekarNearDensityTransfer
import ExcitationLowerBound.Center.Geometry.PolynomialExponentialBound
import ExcitationLowerBound.Center.Geometry.SmoothRieszDensityIdentification
import StrongCoupling.Analysis.Riesz.Coulomb
import StrongCoupling.Analysis.Riesz.Kernels
import StrongCoupling.Analysis.Riesz.RealDensities
import StrongCoupling.Analysis.Sobolev.Derivatives
import StrongCoupling.Analysis.Sobolev.Motions
import StrongCoupling.Analysis.Sobolev.Orthogonal
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Classical.Hessian.Columns
import StrongCoupling.Classical.Hessian.Covariance
import StrongCoupling.Classical.Hessian.Operator.RealFields
import StrongCoupling.Classical.Hessian.Operator.Variations
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Basic

/-!
# Riesz Kernel Positive Lower
-/

section

noncomputable section
namespace Spatial.Analysis

theorem graded_tail_of_global_and_large_bound
    (f : Spatial.EuclideanSpace3 → ℝ) (d : ℕ)
    (G P Q a : ℝ) (hG : 0 ≤ G) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (ha : 0 < a)
    (hglobal : ∀ y, |f y| ≤ G)
    (hlarge : ∀ y, 4 ≤ ‖y‖ → |f y| ≤ P/‖y‖^d+Q*Real.exp (-a*‖y‖)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |f y| ≤ C/(1+‖y‖)^d := by
  obtain ⟨M,hM,hMb⟩ := polynomial_exp_neg_uniform_bound d a ha
  let C : ℝ := 5^d*G+2^d*(P+Q*M)
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro y
  apply (le_div_iff₀ (pow_pos (by positivity : 0 < 1+‖y‖) d)).mpr
  by_cases hy : ‖y‖ ≤ 4
  · have hp : (1+‖y‖)^d ≤ (5:ℝ)^d := pow_le_pow_left₀ (by positivity) (by linarith only [hy]) d
    have hb := mul_le_mul (hglobal y) hp (by positivity : 0 ≤ (1+‖y‖)^d) hG
    dsimp only [C]
    nlinarith only [hb,show 0 ≤ (2:ℝ)^d*(P+Q*M) by positivity]
  · have hyr : 4 ≤ ‖y‖ := (lt_of_not_ge hy).le
    have hr : 0 < ‖y‖ := by linarith only [hyr]
    have hpow : 0 < ‖y‖^d := pow_pos hr d
    have hscaled := mul_le_mul_of_nonneg_right (hlarge y hyr) hpow.le
    rw [add_mul,div_mul_cancel₀ P (ne_of_gt hpow)] at hscaled
    have hexp := mul_le_mul_of_nonneg_left (hMb ‖y‖ (by linarith only [hyr])) hQ
    have hmain : |f y| * ‖y‖^d ≤ P+Q*M := by nlinarith only [hscaled,hexp]
    have hp : (1+‖y‖)^d ≤ (2*‖y‖)^d :=
      pow_le_pow_left₀ (by positivity) (by linarith only [hyr]) d
    rw [mul_pow] at hp
    have hb := (mul_le_mul_of_nonneg_left hp (abs_nonneg (f y))).trans
      (show |f y| * ((2:ℝ)^d*‖y‖^d) ≤ (2:ℝ)^d*(P+Q*M) by
        nlinarith only [mul_le_mul_of_nonneg_left hmain (show 0 ≤ (2:ℝ)^d by positivity)])
    dsimp only [C]
    nlinarith only [hb,show 0 ≤ (5:ℝ)^d*G by positivity]

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

theorem pekarFieldConvolutionRepresentative_word_decay (w : List (Fin 3)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Spatial.EuclideanSpace3,
      |StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w pekarFieldConvolutionRepresentative y| ≤
        C/(1+‖y‖)^(2+w.length) := by
  obtain ⟨a,ha,hall⟩ := pekarField_word_large_radius
  obtain ⟨P,Q,hP,hQ,hlarge⟩ := hall w
  obtain ⟨G,hG,hglobal⟩ := pekarFieldConvolutionRepresentative_word_bounded w
  exact graded_tail_of_global_and_large_bound
    (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w pekarFieldConvolutionRepresentative) (2+w.length)
    G P Q a hG hP hQ ha hglobal hlarge

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

theorem memLp_two_of_graded_tail (f : Spatial.EuclideanSpace3 → ℝ)
    (hf : AEStronglyMeasurable f volume) (d : ℕ) (hd : 2 ≤ d)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C/(1+‖x‖)^d) :
    MemLp f 2 volume := by
  have hdim : (Module.finrank ℝ Spatial.EuclideanSpace3 : ℝ) < ((2*d:ℕ):ℝ) := by
    simp only [Spatial.EuclideanSpace3,finrank_euclideanSpace, Fintype.card_fin]
    exact_mod_cast (by omega : 3 < 2*d)
  have hi : Integrable (fun x : Spatial.EuclideanSpace3 => C^2/(1+‖x‖)^(2*d)) volume := by
    have h := (integrable_one_add_norm (μ := (volume : Measure Spatial.EuclideanSpace3)) hdim).const_mul (C^2)
    convert h using 1
    funext x
    rw [Real.rpow_neg (by positivity),Real.rpow_natCast,div_eq_mul_inv]
  apply (memLp_two_iff_integrable_sq hf).mpr
  apply hi.mono' (hf.pow 2)
  filter_upwards [] with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  change (f x)^2 ≤ C^2/(1+‖x‖)^(2*d)
  have hs := pow_le_pow_left₀ (abs_nonneg (f x)) (hb x) 2
  rw [sq_abs,div_pow,←pow_mul] at hs
  simpa only [Nat.mul_comm] using hs

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem memLp_pekarFieldConvolutionRepresentative_word (w : List (Fin 3)) :
    MemLp (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w pekarFieldConvolutionRepresentative) 2 volume := by
  obtain ⟨C,hC,hb⟩ := pekarFieldConvolutionRepresentative_word_decay w
  exact memLp_two_of_graded_tail _
    (coordinateWordDerivative_contDiff_infty _ pekarFieldConvolutionRepresentative_contDiff w).continuous.aestronglyMeasurable
    (2+w.length) (by omega) C hC hb

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

def pekarFieldOrdinaryWordL2 (w : List (Fin 3)) :
    Lp ℝ 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (memLp_pekarFieldConvolutionRepresentative_word w).toLp
    (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w pekarFieldConvolutionRepresentative)

theorem pekarFieldOrdinaryWordL2_ae (w : List (Fin 3)) :
    pekarFieldOrdinaryWordL2 w =ᵐ[volume] StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w pekarFieldConvolutionRepresentative :=
  (memLp_pekarFieldConvolutionRepresentative_word w).coeFn_toLp

theorem pekarField_complex_coordinate_derivative (j : Fin 3) :
    (fun x => fderiv ℝ (fun y => (pekarFieldConvolutionRepresentative y:ℂ)) x (momentumAxis j)) =
      fun x => ((StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] pekarFieldConvolutionRepresentative x:ℝ):ℂ) := by
  convert coordinateWordDerivative_clm Complex.ofRealCLM pekarFieldConvolutionRepresentative
    pekarFieldConvolutionRepresentative_contDiff [j] using 1 <;> rfl

theorem memLp_pekarField_complex_coordinate_derivative (j : Fin 3) :
    MemLp (fun x => fderiv ℝ (fun y => (pekarFieldConvolutionRepresentative y:ℂ)) x (momentumAxis j)) 2 volume := by
  rw [pekarField_complex_coordinate_derivative]
  exact (memLp_pekarFieldConvolutionRepresentative_word [j]).ofReal

theorem pekarFieldOrdinaryWordL2_inclusion (w : List (Fin 3)) :
    StrongCoupling.Pekar.hessianRealFieldInclusion (pekarFieldOrdinaryWordL2 w) =
      ((memLp_pekarFieldConvolutionRepresentative_word w).ofReal (K := ℂ)).toLp
        (fun x => ((StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w pekarFieldConvolutionRepresentative x:ℝ):ℂ)) := by
  apply Lp.ext
  filter_upwards [StrongCoupling.Pekar.hessianRealFieldInclusion_ae (pekarFieldOrdinaryWordL2 w),
    pekarFieldOrdinaryWordL2_ae w,
    ((memLp_pekarFieldConvolutionRepresentative_word w).ofReal (K := ℂ)).coeFn_toLp] with x hi hr hc
  rw [hi,hr]
  convert hc.symm using 1

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Spatial.Analysis

theorem compact_coordinate_ibp_complex (f g : Spatial.EuclideanSpace3 → ℂ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hcf : HasCompactSupport f) (j : Fin 3) :
    (∫ x, g x*fderiv ℝ f x (momentumAxis j))= -(∫ x, fderiv ℝ g x (momentumAxis j)*f x) := by
  have hDf : Continuous (fun x => fderiv ℝ f x (momentumAxis j)) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDg : Continuous (fun x => fderiv ℝ g x (momentumAxis j)) :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have h1 : Integrable (fun x => fderiv ℝ g x (momentumAxis j)*f x) volume :=
    (hDg.mul hf.continuous).integrable_of_hasCompactSupport hcf.mul_left
  have h2 : Integrable (fun x => g x*fderiv ℝ f x (momentumAxis j)) volume :=
    (hg.continuous.mul hDf).integrable_of_hasCompactSupport (hcf.fderiv_apply ℝ (momentumAxis j)).mul_left
  have h0 : Integrable (fun x => g x*f x) volume :=
    (hg.continuous.mul hf.continuous).integrable_of_hasCompactSupport hcf.mul_left
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h0
    (fun x _ => (hg.differentiable (by simp)) x) (fun x _ => (hf.differentiable (by simp)) x)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace Spatial.Analysis

theorem smoothL2_weak_coordinate_derivative (u : Spatial.EuclideanSpace3 → ℂ)
    (hu : ContDiff ℝ ∞ u) (huL2 : MemLp u 2 volume) (j : Fin 3)
    (hdL2 : MemLp (fun x => fderiv ℝ u x (momentumAxis j)) 2 volume)
    (φ : StrongCoupling.Analysis.Sobolev.Test) :
    ⟪StrongCoupling.Analysis.Sobolev.Test.toLp 2 φ,hdL2.toLp (fun x => fderiv ℝ u x (momentumAxis j))⟫_ℂ =
      -⟪StrongCoupling.Analysis.Sobolev.Test.toLp 2 (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j φ),huL2.toLp u⟫_ℂ := by
  have h := compact_coordinate_ibp_complex (fun x => star (φ.val x)) u
    (Complex.conjCLE.contDiff.comp (φ.val.smooth (⊤ : ℕ∞))) hu
    (φ.property.comp_left (g := fun z : ℂ => star z) (by simp)) j
  have hfirst :
      ⟪StrongCoupling.Analysis.Sobolev.Test.toLp 2 φ,hdL2.toLp (fun x => fderiv ℝ u x (momentumAxis j))⟫_ℂ =
      ∫ x, fderiv ℝ u x (momentumAxis j)*star (φ.val x) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [StrongCoupling.Analysis.Sobolev.Test.toLp_ae 2 φ,hdL2.coeFn_toLp] with x hφ hd
    rw [hφ,hd,RCLike.inner_apply']
    change star (φ.val x) * fderiv ℝ u x (momentumAxis j) = fderiv ℝ u x (momentumAxis j) * star (φ.val x)
    exact mul_comm _ _
  have hsecond :
      ⟪StrongCoupling.Analysis.Sobolev.Test.toLp 2 (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j φ),huL2.toLp u⟫_ℂ =
      ∫ x, fderiv ℝ (fun z => star (φ.val z)) x (momentumAxis j)*u x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [StrongCoupling.Analysis.Sobolev.Test.toLp_ae 2 (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j φ),huL2.coeFn_toLp] with x hφ hx
    rw [hφ,hx,StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative_apply,RCLike.inner_apply',fderiv_star]
    rfl
  have hswap : (∫ x, u x*fderiv ℝ (fun z => star (φ.val z)) x (momentumAxis j)) =
      ∫ x, fderiv ℝ (fun z => star (φ.val z)) x (momentumAxis j)*u x := by
    apply integral_congr_ae
    filter_upwards [] with x
    exact mul_comm _ _
  rw [hswap] at h
  rw [hfirst,hsecond]
  simpa only [neg_neg] using congrArg Neg.neg h.symm

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace Spatial.Analysis

theorem pekarFieldOrdinaryDerivative_weak (j : Fin 3) (φ : StrongCoupling.Analysis.Sobolev.Test) :
    ⟪StrongCoupling.Analysis.Sobolev.Test.toLp 2 φ,StrongCoupling.Pekar.hessianRealFieldInclusion (pekarFieldOrdinaryWordL2 [j])⟫_ℂ =
      -⟪StrongCoupling.Analysis.Sobolev.Test.toLp 2 (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j φ),StrongCoupling.Pekar.centeredField⟫_ℂ := by
  let u : Spatial.EuclideanSpace3 → ℂ := fun y => (pekarFieldConvolutionRepresentative y:ℂ)
  have hu : ContDiff ℝ ∞ u := by
    convert Complex.ofRealCLM.contDiff.comp pekarFieldConvolutionRepresentative_contDiff using 1; rfl
  have h := smoothL2_weak_coordinate_derivative u hu
    memLp_pekarFieldConvolutionRepresentative_complex j (memLp_pekarField_complex_coordinate_derivative j) φ
  have huc : memLp_pekarFieldConvolutionRepresentative_complex.toLp u=StrongCoupling.Pekar.centeredField := by
    apply Lp.ext
    exact memLp_pekarFieldConvolutionRepresentative_complex.coeFn_toLp.trans pekarChosenField_ae_convolution.symm
  have hdc : (memLp_pekarField_complex_coordinate_derivative j).toLp
      (fun x => fderiv ℝ u x (momentumAxis j)) =
      StrongCoupling.Pekar.hessianRealFieldInclusion (pekarFieldOrdinaryWordL2 [j]) := by
    apply Lp.ext
    filter_upwards [(memLp_pekarField_complex_coordinate_derivative j).coeFn_toLp,
      StrongCoupling.Pekar.hessianRealFieldInclusion_ae (pekarFieldOrdinaryWordL2 [j]),
      pekarFieldOrdinaryWordL2_ae [j]] with x hd hi hr
    rw [hd,hi,hr]
    exact congrFun (pekarField_complex_coordinate_derivative j) x
  rw [huc,hdc] at h
  exact h

theorem pekarFieldOrdinaryDerivative_inclusion (j : Fin 3) :
    StrongCoupling.Pekar.hessianRealFieldInclusion (pekarFieldOrdinaryWordL2 [j]) = -StrongCoupling.Pekar.centeredFieldTranslationDerivative j := by
  let v := StrongCoupling.Pekar.hessianRealFieldInclusion (pekarFieldOrdinaryWordL2 [j])-(-StrongCoupling.Pekar.centeredFieldTranslationDerivative j)
  have htest (φ : StrongCoupling.Analysis.Sobolev.Test) : ⟪StrongCoupling.Analysis.Sobolev.Test.toLp 2 φ,v⟫_ℂ=0 := by
    dsimp only [v]
    rw [inner_sub_right,pekarFieldOrdinaryDerivative_weak,StrongCoupling.Pekar.centeredField_weakDerivative,sub_self]
  have he := (StrongCoupling.Analysis.Sobolev.Test.denseRange_toLp 2 (by norm_num)).equalizer
    (continuous_id.inner (continuous_const : Continuous (fun _ : Spatial.OnePhonon => v)))
    (continuous_const : Continuous (fun _ : Spatial.OnePhonon => (0:ℂ))) (funext htest)
  have hz : v=0 := (inner_self_eq_zero (𝕜 := ℂ)).mp (congrFun he v)
  exact sub_eq_zero.mp hz

theorem pekarFieldOrdinaryDerivative_eq_negative_generator (j : Fin 3) :
    pekarFieldOrdinaryWordL2 [j] = -StrongCoupling.Pekar.centeredFieldRealTranslationDerivative j := by
  apply StrongCoupling.Pekar.hessianRealFieldIsometry.injective
  change StrongCoupling.Pekar.hessianRealFieldInclusion (pekarFieldOrdinaryWordL2 [j]) = StrongCoupling.Pekar.hessianRealFieldInclusion (-StrongCoupling.Pekar.centeredFieldRealTranslationDerivative j)
  rw [map_neg,StrongCoupling.Pekar.centeredFieldRealTranslationDerivative_inclusion,pekarFieldOrdinaryDerivative_inclusion]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

theorem pekarFieldOrdinaryDerivative_gram (j k : Fin 3) :
    ⟪pekarFieldOrdinaryWordL2 [j],pekarFieldOrdinaryWordL2 [k]⟫_ℝ =
      if j=k then StrongCoupling.Pekar.fieldTranslationGramConstant else 0 := by
  rw [pekarFieldOrdinaryDerivative_eq_negative_generator,
    pekarFieldOrdinaryDerivative_eq_negative_generator,inner_neg_left,inner_neg_right,neg_neg]
  exact StrongCoupling.Pekar.centeredFieldRealSpatialGenerator_gram j k

theorem pekarFieldOrdinaryDerivative_first_norm_sq :
    ‖pekarFieldOrdinaryWordL2 [0]‖^2=StrongCoupling.Pekar.fieldTranslationGramConstant := by
  rw [←real_inner_self_eq_norm_sq,pekarFieldOrdinaryDerivative_gram,ite_eq_left rfl]

theorem pekarFieldOrdinaryDerivative_first_norm_sq_pos : 0 < ‖pekarFieldOrdinaryWordL2 [0]‖^2 := by
  rw [pekarFieldOrdinaryDerivative_first_norm_sq]
  exact StrongCoupling.Pekar.fieldTranslationGramConstant_pos

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis

theorem integrable_pekarField_word_mul (v w : List (Fin 3)) :
    Integrable (fun y => StrongCoupling.Analysis.Sobolev.coordinateWordDerivative v pekarFieldConvolutionRepresentative y*
      StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w pekarFieldConvolutionRepresentative y) volume := by
  have h := L2.integrable_inner (𝕜 := ℝ) (pekarFieldOrdinaryWordL2 v) (pekarFieldOrdinaryWordL2 w)
  apply h.congr
  filter_upwards [pekarFieldOrdinaryWordL2_ae v,pekarFieldOrdinaryWordL2_ae w] with y hv hw
  rw [hv,hw,Real.inner_apply]

theorem integral_pekarField_word_mul (v w : List (Fin 3)) :
    (∫ y, StrongCoupling.Analysis.Sobolev.coordinateWordDerivative v pekarFieldConvolutionRepresentative y*
      StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w pekarFieldConvolutionRepresentative y) =
        ⟪pekarFieldOrdinaryWordL2 v,pekarFieldOrdinaryWordL2 w⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [pekarFieldOrdinaryWordL2_ae v,pekarFieldOrdinaryWordL2_ae w] with y hv hw
  rw [hv,hw,Real.inner_apply]

theorem integral_pekarField_first_product (i j : Fin 3) :
    (∫ y, StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [i] pekarFieldConvolutionRepresentative y*
      StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] pekarFieldConvolutionRepresentative y) =
        if i=j then StrongCoupling.Pekar.fieldTranslationGramConstant else 0 := by
  rw [integral_pekarField_word_mul,pekarFieldOrdinaryDerivative_gram]

theorem integral_pekarField_times_first_zero (i : Fin 3) :
    (∫ y, pekarFieldConvolutionRepresentative y*
      StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [i] pekarFieldConvolutionRepresentative y)=0 := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (integrable_pekarField_word_mul [i] []) (integrable_pekarField_word_mul [] [i])
    (integrable_pekarField_word_mul [] [])
    (fun y _ => (pekarFieldConvolutionRepresentative_contDiff.differentiable (by simp)) y)
    (fun y _ => (pekarFieldConvolutionRepresentative_contDiff.differentiable (by simp)) y)
  have he : (∫ y, pekarFieldConvolutionRepresentative y*
      StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [i] pekarFieldConvolutionRepresentative y) =
      -(∫ y, StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [i] pekarFieldConvolutionRepresentative y*
        pekarFieldConvolutionRepresentative y) := by
    convert h using 1 <;> rfl
  have hc : (∫ y, pekarFieldConvolutionRepresentative y*
      StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [i] pekarFieldConvolutionRepresentative y) =
      (∫ y, StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [i] pekarFieldConvolutionRepresentative y*
        pekarFieldConvolutionRepresentative y) := by
    apply integral_congr_ae
    filter_upwards [] with y
    exact mul_comm _ _
  rw [←hc] at he
  linarith only [he]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter Set
open scoped InnerProductSpace
namespace Spatial.Analysis

theorem pekarFieldConvolutionRepresentative_pos (y : Spatial.EuclideanSpace3) :
    0 < pekarFieldConvolutionRepresentative y := by
  apply StrongCoupling.Analysis.Riesz.integral_pos_of_ae_pos_mul (hi := integrable_pekarFieldConvolution_integrand y)
  · filter_upwards [show ∀ᵐ z : Spatial.EuclideanSpace3 ∂volume, z ≠ 0 from by rw [ae_iff]; simp] with z hz
    exact StrongCoupling.Analysis.Riesz.rieszKernel_pos hz
  · exact Eventually.of_forall (fun z => (pekarSmoothDensity_pos (y-z)).le)
  · intro hz
    obtain ⟨z,hz⟩ := Filter.Eventually.exists hz
    have hp := pekarSmoothDensity_pos (y-z)
    change pekarSmoothDensity (y-z)=0 at hz
    linarith only [hp,hz]

theorem pekarFieldConvolutionRepresentative_orthogonal
    (U : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3) (y : Spatial.EuclideanSpace3) :
    pekarFieldConvolutionRepresentative (U y)=pekarFieldConvolutionRepresentative y := by
  have hp := (StrongCoupling.Analysis.Sobolev.measurePreserving_spatialOrthogonal U).quasiMeasurePreserving.ae pekarChosenField_ae_convolution
  have ho := StrongCoupling.Analysis.Sobolev.orthogonalPullback_ae U StrongCoupling.Pekar.centeredField
  rw [StrongCoupling.Pekar.centeredField_orthogonal U] at ho
  have hAE : (fun x => pekarFieldConvolutionRepresentative (U x)) =ᵐ[volume] pekarFieldConvolutionRepresentative := by
    filter_upwards [hp,ho,pekarChosenField_ae_convolution] with x hx ho hx0
    have he := hx.symm.trans (ho.symm.trans hx0)
    simpa only [Complex.ofReal_re] using congrArg Complex.re he
  have he := StrongCoupling.Analysis.Sobolev.continuous_eq_of_ae_eq_volume
    (continuous_pekarFieldConvolutionRepresentative.comp U.continuous)
    continuous_pekarFieldConvolutionRepresentative hAE
  exact congrFun he y

theorem pekarFieldConvolutionRepresentative_radial (x y : Spatial.EuclideanSpace3) (hxy : ‖x‖=‖y‖) :
    pekarFieldConvolutionRepresentative x=pekarFieldConvolutionRepresentative y := by
  have h := pekarFieldConvolutionRepresentative_orthogonal (Submodule.reflection (ℝ ∙ (x-y))ᗮ) x
  rw [Submodule.reflection_sub hxy] at h
  exact h.symm

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

theorem rieszKernelOne_lower_of_norm_bound (z : Spatial.EuclideanSpace3) (hz : z ≠ 0)
    (D : ℝ) (hD : 0 < D) (hbound : ‖z‖ ≤ D) :
    1/(2*Real.pi^2*D^2) ≤ StrongCoupling.Analysis.Riesz.rieszKernel z := by
  have hn := norm_pos_iff.mpr hz
  have hp : 0 < 2*Real.pi^2 := by positivity
  have hs : ‖z‖^2 ≤ D^2 := pow_le_pow_left₀ (norm_nonneg _) hbound 2
  apply one_div_le_one_div_of_le (mul_pos hp (sq_pos_of_pos hn))
  exact mul_le_mul_of_nonneg_left hs hp.le

end Spatial.Analysis

end
end
