import ExcitationLowerBound.Center.Geometry.CoordinateWordLocalCongruence
import ExcitationLowerBound.Center.Geometry.PekarDensityWordDifferentiation
import ExcitationLowerBound.Center.Geometry.RieszKernelPositiveLower
import ExcitationLowerBound.Center.Geometry.SmoothRieszDensityIdentification
import StrongCoupling.Analysis.Riesz.Kernels
import StrongCoupling.Analysis.Sobolev.Derivatives
import StrongCoupling.Classical.Hessian.Covariance
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Basic

/-!
# Logarithmic Derivative Ratio Form
-/

section

noncomputable section
open MeasureTheory Filter Set
namespace Spatial.Analysis

theorem integral_pekarSmoothDensity_unitBall_pos :
    0 < ∫ x in Metric.ball (0 : Spatial.EuclideanSpace3) 1, pekarSmoothDensity x := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall (fun x => (pekarSmoothDensity_pos x).le))
    integrable_pekarSmoothDensity.integrableOn).mpr
  have hs : Function.support pekarSmoothDensity=univ := by
    ext x
    simp only [Function.mem_support,mem_univ,iff_true]
    exact (pekarSmoothDensity_pos x).ne'
  rw [hs,univ_inter]
  exact Metric.measure_ball_pos (μ := volume) 0 zero_lt_one

/-- The source lower tail for the same ordinary representative of the original
chosen field. The single singular point is excluded only on a volume-null set. -/
theorem pekarFieldConvolutionRepresentative_positive_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ y : Spatial.EuclideanSpace3,
      c/(1+‖y‖)^2 ≤ pekarFieldConvolutionRepresentative y := by
  let m : ℝ := ∫ x in Metric.ball (0 : Spatial.EuclideanSpace3) 1, pekarSmoothDensity x
  have hm : 0 < m := integral_pekarSmoothDensity_unitBall_pos
  let c : ℝ := m/(2*Real.pi^2)
  refine ⟨c,by dsimp only [c]; positivity,?_⟩
  intro y
  let C : ℝ := 1/(2*Real.pi^2*(1+‖y‖)^2)
  obtain ⟨A,_,hA⟩ := pekarSmoothDensity_bounded
  have hi := integrable_rieszBoundedDensity_electronIntegrand pekarSmoothDensity integrable_pekarSmoothDensity A hA y
  have hminor : Integrable ((Metric.ball (0 : Spatial.EuclideanSpace3) 1).indicator
      (fun x => C*pekarSmoothDensity x)) volume :=
    (integrable_pekarSmoothDensity.const_mul C).indicator measurableSet_ball
  have hpoint : ∀ᵐ x : Spatial.EuclideanSpace3 ∂volume,
      (Metric.ball (0 : Spatial.EuclideanSpace3) 1).indicator (fun x => C*pekarSmoothDensity x) x ≤
        StrongCoupling.Analysis.Riesz.rieszKernel (y-x)*pekarSmoothDensity x := by
    filter_upwards [show ∀ᵐ x : Spatial.EuclideanSpace3 ∂volume, x ≠ y from by rw [ae_iff]; simp] with x hxy
    by_cases hx : x ∈ Metric.ball (0 : Spatial.EuclideanSpace3) 1
    · rw [indicator_of_mem hx]
      apply mul_le_mul_of_nonneg_right _ (pekarSmoothDensity_pos x).le
      apply rieszKernelOne_lower_of_norm_bound (y-x) (sub_ne_zero.mpr hxy.symm) (1+‖y‖) (by positivity)
      have hxn : ‖x‖ < 1 := by simpa only [Metric.mem_ball,dist_zero_right] using hx
      exact (norm_sub_le y x).trans (by linarith)
    · rw [indicator_of_notMem hx]
      exact mul_nonneg (StrongCoupling.Analysis.Riesz.rieszKernel_nonneg _) (pekarSmoothDensity_pos x).le
  have h := integral_mono_ae hminor hi hpoint
  rw [integral_indicator measurableSet_ball,integral_const_mul] at h
  rw [←rieszBoundedDensityConvolution_electronIntegral] at h
  calc
    c/(1+‖y‖)^2 = C*m := by dsimp only [c,C]; rw [div_div]; ring
    _ ≤ pekarFieldConvolutionRepresentative y := h

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace ContDiff
namespace Spatial.Analysis

/-- Full field-decay contract for the smooth representative of the original
chosen L² field. Every derivative is ordinary; derivative L² classes are the
actual classes of those functions, identified with the original weak derivatives. -/
theorem pekarFieldDecay :
    (StrongCoupling.Pekar.centeredField =ᵐ[volume] (fun y => (pekarFieldConvolutionRepresentative y:ℂ))) ∧
    ContDiff ℝ ∞ pekarFieldConvolutionRepresentative ∧
    (∀ y, 0 < pekarFieldConvolutionRepresentative y) ∧
    (∀ x y : Spatial.EuclideanSpace3, ‖x‖=‖y‖ →
      pekarFieldConvolutionRepresentative x=pekarFieldConvolutionRepresentative y) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ y, c/(1+‖y‖)^2 ≤ pekarFieldConvolutionRepresentative y) ∧
    (∀ w : List (Fin 3), ∃ C : ℝ, 0 ≤ C ∧ ∀ y,
      |StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w pekarFieldConvolutionRepresentative y| ≤ C/(1+‖y‖)^(2+w.length)) ∧
    (∀ w : List (Fin 3), MemLp (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w pekarFieldConvolutionRepresentative) 2 volume) ∧
    0 < ‖pekarFieldOrdinaryWordL2 [0]‖^2 ∧
    (∀ j k : Fin 3, ⟪pekarFieldOrdinaryWordL2 [j],pekarFieldOrdinaryWordL2 [k]⟫_ℝ =
      if j=k then ‖pekarFieldOrdinaryWordL2 [0]‖^2 else 0) := by
  refine ⟨pekarChosenField_ae_convolution,pekarFieldConvolutionRepresentative_contDiff,
    pekarFieldConvolutionRepresentative_pos,pekarFieldConvolutionRepresentative_radial,
    pekarFieldConvolutionRepresentative_positive_lower,pekarFieldConvolutionRepresentative_word_decay,
    memLp_pekarFieldConvolutionRepresentative_word,pekarFieldOrdinaryDerivative_first_norm_sq_pos,?_⟩
  intro j k
  rw [pekarFieldOrdinaryDerivative_first_norm_sq]
  exact pekarFieldOrdinaryDerivative_gram j k

end Spatial.Analysis

end
end

section

noncomputable section
open scoped ContDiff
namespace Spatial.Analysis

theorem coordinateWordDerivative_single_mul (f g : Spatial.EuclideanSpace3 → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] (fun y => f y*g y) x =
      StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] f x*g x+f x*StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] g x := by
  change fderiv ℝ (fun y => f y*g y) x (momentumAxis j)=_
  rw [fderiv_fun_mul ((hf.differentiable (by simp)) x) ((hg.differentiable (by simp)) x)]
  simp only [add_apply,smul_apply,smul_eq_mul]
  change f x * fderiv ℝ g x (momentumAxis j)+g x*fderiv ℝ f x (momentumAxis j)=
    fderiv ℝ f x (momentumAxis j)*g x+f x*fderiv ℝ g x (momentumAxis j)
  ring

theorem coordinateWordDerivative_single_inv {x : Spatial.EuclideanSpace3} (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : ContDiff ℝ ∞ g) (hx : g x ≠ 0) (j : Fin 3) :
    StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] (fun y => (g y)⁻¹) x =
      -StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] g x/(g x)^2 := by
  have hd := (hasFDerivAt_inv' (𝕜 := ℝ) hx).comp x
    (((hg.differentiable (by simp)) x).hasFDerivAt)
  have he := congrArg (fun L : Spatial.EuclideanSpace3 →L[ℝ] ℝ => L (momentumAxis j)) hd.fderiv
  simp only [ContinuousLinearMap.comp_apply,neg_apply,
    ContinuousLinearMap.mulLeftRight_apply,Function.comp_def] at he
  change fderiv ℝ (fun y => (g y)⁻¹) x (momentumAxis j)=_
  rw [he]
  change -((g x)⁻¹ * fderiv ℝ g x (momentumAxis j) * (g x)⁻¹) =
    -fderiv ℝ g x (momentumAxis j)/(g x)^2
  field_simp [hx]


theorem coordinateWordDerivative_single_div (f g : Spatial.EuclideanSpace3 → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hgz : ∀ x, g x ≠ 0)
    (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] (fun y => f y/g y) x =
      StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] f x/g x-f x*StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] g x/(g x)^2 := by
  have hgi : ContDiff ℝ ∞ (fun y => (g y)⁻¹) := hg.inv hgz
  simp_rw [div_eq_mul_inv]
  rw [coordinateWordDerivative_single_mul f (fun y => (g y)⁻¹) hf hgi j x,
    coordinateWordDerivative_single_inv g hg (hgz x) j]
  ring

end Spatial.Analysis

end
end

section

noncomputable section
open scoped ContDiff
namespace Spatial.Analysis

/-- The literal source score, with the original derivative Gram constant. -/
def pekarTranslationScore (j : Fin 3) (y : Spatial.EuclideanSpace3) : ℝ :=
  -StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] pekarFieldConvolutionRepresentative y /
    (2*StrongCoupling.Pekar.fieldTranslationGramConstant*pekarFieldConvolutionRepresentative y)

theorem pekarTranslationScore_contDiff (j : Fin 3) : ContDiff ℝ ∞ (pekarTranslationScore j) := by
  apply (coordinateWordDerivative_contDiff_infty _ pekarFieldConvolutionRepresentative_contDiff [j]).neg.div
    (contDiff_const.mul pekarFieldConvolutionRepresentative_contDiff)
  intro y
  exact mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt StrongCoupling.Pekar.fieldTranslationGramConstant_pos))
    (ne_of_gt (pekarFieldConvolutionRepresentative_pos y))

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

theorem pekarTranslationScore_density (i : Fin 3) (y : Spatial.EuclideanSpace3) :
    pekarTranslationScore i y*(pekarFieldConvolutionRepresentative y)^2 =
      -(StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [i] pekarFieldConvolutionRepresentative y*
        pekarFieldConvolutionRepresentative y)/(2*StrongCoupling.Pekar.fieldTranslationGramConstant) := by
  dsimp only [pekarTranslationScore]
  field_simp [ne_of_gt StrongCoupling.Pekar.fieldTranslationGramConstant_pos,ne_of_gt (pekarFieldConvolutionRepresentative_pos y)]


theorem pekarTranslationScore_field_first (i j : Fin 3) (y : Spatial.EuclideanSpace3) :
    pekarTranslationScore i y*pekarFieldConvolutionRepresentative y*
      StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] pekarFieldConvolutionRepresentative y =
      -(StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [i] pekarFieldConvolutionRepresentative y*
        StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] pekarFieldConvolutionRepresentative y)/(2*StrongCoupling.Pekar.fieldTranslationGramConstant) := by
  dsimp only [pekarTranslationScore]
  field_simp [ne_of_gt StrongCoupling.Pekar.fieldTranslationGramConstant_pos,ne_of_gt (pekarFieldConvolutionRepresentative_pos y)]


theorem pekarTranslationScore_sq_density (i : Fin 3) (y : Spatial.EuclideanSpace3) :
    (pekarTranslationScore i y)^2*(pekarFieldConvolutionRepresentative y)^2 =
      (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [i] pekarFieldConvolutionRepresentative y)^2/
        (4*StrongCoupling.Pekar.fieldTranslationGramConstant^2) := by
  dsimp only [pekarTranslationScore]
  field_simp [ne_of_gt StrongCoupling.Pekar.fieldTranslationGramConstant_pos,ne_of_gt (pekarFieldConvolutionRepresentative_pos y)]
  ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

theorem integrable_pekarTranslationScore_density (i : Fin 3) :
    Integrable (fun y => pekarTranslationScore i y*(pekarFieldConvolutionRepresentative y)^2) volume := by
  have h := (integrable_pekarField_word_mul [i] []).neg.div_const (2*StrongCoupling.Pekar.fieldTranslationGramConstant)
  apply h.congr
  filter_upwards [] with y
  exact (pekarTranslationScore_density i y).symm

theorem integral_pekarTranslationScore_density_zero (i : Fin 3) :
    (∫ y, pekarTranslationScore i y*(pekarFieldConvolutionRepresentative y)^2)=0 := by
  have hzero : (∫ y, StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [i] pekarFieldConvolutionRepresentative y*
      pekarFieldConvolutionRepresentative y)=0 := by
    calc
      _ = ∫ y, pekarFieldConvolutionRepresentative y*StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [i] pekarFieldConvolutionRepresentative y := by
        apply integral_congr_ae
        filter_upwards [] with y
        exact mul_comm _ _
      _ = 0 := integral_pekarField_times_first_zero i
  calc
    _ = ∫ y, -(StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [i] pekarFieldConvolutionRepresentative y*
        pekarFieldConvolutionRepresentative y)/(2*StrongCoupling.Pekar.fieldTranslationGramConstant) := by
      apply integral_congr_ae
      exact Eventually.of_forall (pekarTranslationScore_density i)
    _ = -(∫ y, StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [i] pekarFieldConvolutionRepresentative y*
        pekarFieldConvolutionRepresentative y)/(2*StrongCoupling.Pekar.fieldTranslationGramConstant) := by
      rw [integral_div,integral_neg]
    _ = 0 := by rw [hzero,neg_zero,zero_div]

theorem integrable_pekarTranslationScore_field_first (i j : Fin 3) :
    Integrable (fun y => pekarTranslationScore i y*pekarFieldConvolutionRepresentative y*
      StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] pekarFieldConvolutionRepresentative y) volume := by
  have h := (integrable_pekarField_word_mul [i] [j]).neg.div_const (2*StrongCoupling.Pekar.fieldTranslationGramConstant)
  apply h.congr
  filter_upwards [] with y
  exact (pekarTranslationScore_field_first i j y).symm

theorem integral_pekarTranslationScore_field_first (i j : Fin 3) :
    (∫ y, pekarTranslationScore i y*pekarFieldConvolutionRepresentative y*
      StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] pekarFieldConvolutionRepresentative y) =
      -(if i=j then StrongCoupling.Pekar.fieldTranslationGramConstant else 0)/(2*StrongCoupling.Pekar.fieldTranslationGramConstant) := by
  calc
    _ = ∫ y, -(StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [i] pekarFieldConvolutionRepresentative y*
        StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] pekarFieldConvolutionRepresentative y)/(2*StrongCoupling.Pekar.fieldTranslationGramConstant) := by
      apply integral_congr_ae
      exact Eventually.of_forall (pekarTranslationScore_field_first i j)
    _ = _ := by rw [integral_div,integral_neg,integral_pekarField_first_product]

theorem integrable_pekarTranslationScore_sq_density (i : Fin 3) :
    Integrable (fun y => (pekarTranslationScore i y)^2*(pekarFieldConvolutionRepresentative y)^2) volume := by
  have hi : Integrable (fun y => (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [i] pekarFieldConvolutionRepresentative y)^2) volume := by
    simpa only [pow_two] using integrable_pekarField_word_mul [i] [i]
  apply (hi.div_const (4*StrongCoupling.Pekar.fieldTranslationGramConstant^2)).congr
  filter_upwards [] with y
  exact (pekarTranslationScore_sq_density i y).symm

theorem integral_pekarTranslationScore_sq_density (i : Fin 3) :
    (∫ y, (pekarTranslationScore i y)^2*(pekarFieldConvolutionRepresentative y)^2) =
      1/(4*StrongCoupling.Pekar.fieldTranslationGramConstant) := by
  calc
    _ = ∫ y, (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [i] pekarFieldConvolutionRepresentative y)^2/
        (4*StrongCoupling.Pekar.fieldTranslationGramConstant^2) := by
      apply integral_congr_ae
      exact Eventually.of_forall (pekarTranslationScore_sq_density i)
    _ = (∫ y, StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [i] pekarFieldConvolutionRepresentative y*
        StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [i] pekarFieldConvolutionRepresentative y)/(4*StrongCoupling.Pekar.fieldTranslationGramConstant^2) := by
      rw [integral_div]
      simp only [pow_two]
    _ = _ := by
      rw [integral_pekarField_first_product,ite_eq_left rfl]
      field_simp [ne_of_gt StrongCoupling.Pekar.fieldTranslationGramConstant_pos]

end Spatial.Analysis

end
end

section

noncomputable section
open scoped ContDiff
namespace Spatial.Analysis

def coordinateLogarithmicDerivative (f : Spatial.EuclideanSpace3 → ℝ) (i : Fin 3)
    (x : Spatial.EuclideanSpace3) : ℝ := StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [i] f x/f x

theorem coordinateLogarithmicDerivative_contDiff (f : Spatial.EuclideanSpace3 → ℝ)
    (hf : ContDiff ℝ ∞ f) (hz : ∀ x, f x ≠ 0) (i : Fin 3) :
    ContDiff ℝ ∞ (coordinateLogarithmicDerivative f i) :=
  (coordinateWordDerivative_contDiff_infty f hf [i]).div hf hz

theorem coordinateLogarithmicDerivative_first (f : Spatial.EuclideanSpace3 → ℝ)
    (hf : ContDiff ℝ ∞ f) (hz : ∀ x, f x ≠ 0) (i j : Fin 3) (x : Spatial.EuclideanSpace3) :
    StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] (coordinateLogarithmicDerivative f i) x =
      StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j,i] f x/f x-
        StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [i] f x*StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] f x/(f x)^2 := by
  exact coordinateWordDerivative_single_div (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [i] f) f
    (coordinateWordDerivative_contDiff_infty f hf [i]) hf hz j x

end Spatial.Analysis

end
end

section

noncomputable section
open scoped ContDiff
namespace Spatial.Analysis

theorem coordinateWordDerivative_single_square (f : Spatial.EuclideanSpace3 → ℝ)
    (hf : ContDiff ℝ ∞ f) (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] (fun y => (f y)^2) x =
      2*f x*StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] f x := by
  simp only [pow_two]
  rw [coordinateWordDerivative_single_mul f f hf hf j x]
  ring

end Spatial.Analysis

end
end

section

noncomputable section
open scoped ContDiff
namespace Spatial.Analysis

theorem coordinateLogarithmicDerivative_second (f : Spatial.EuclideanSpace3 → ℝ)
    (hf : ContDiff ℝ ∞ f) (hz : ∀ x, f x ≠ 0) (i j k : Fin 3) (x : Spatial.EuclideanSpace3) :
    StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [k,j] (coordinateLogarithmicDerivative f i) x =
      StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [k,j,i] f x/f x-
        (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j,i] f x*StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [k] f x+
          StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [k,i] f x*StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] f x+
          StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [i] f x*StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [k,j] f x)/(f x)^2+
        2*StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [i] f x*StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] f x*
          StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [k] f x/(f x)^3 := by
  let A := fun y => StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j,i] f y/f y
  let B := fun y => (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [i] f y*StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] f y)/(f y)^2
  have hA : ContDiff ℝ ∞ A := (coordinateWordDerivative_contDiff_infty f hf [j,i]).div hf hz
  have hB : ContDiff ℝ ∞ B :=
    ((coordinateWordDerivative_contDiff_infty f hf [i]).mul
      (coordinateWordDerivative_contDiff_infty f hf [j])).div (hf.pow 2) (fun y => pow_ne_zero 2 (hz y))
  have he : StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] (coordinateLogarithmicDerivative f i) = fun y => A y-B y :=
    funext (coordinateLogarithmicDerivative_first f hf hz i j)
  change StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [k] (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] (coordinateLogarithmicDerivative f i)) x = _
  rw [he,coordinateWordDerivative_sub A B hA hB [k]]
  dsimp only [A,B]
  rw [coordinateWordDerivative_single_div _ f (coordinateWordDerivative_contDiff_infty f hf [j,i]) hf hz k x,
    coordinateWordDerivative_single_div _ (fun y => (f y)^2)
      ((coordinateWordDerivative_contDiff_infty f hf [i]).mul (coordinateWordDerivative_contDiff_infty f hf [j]))
      (hf.pow 2) (fun y => pow_ne_zero 2 (hz y)) k x,
    coordinateWordDerivative_single_mul _ _ (coordinateWordDerivative_contDiff_infty f hf [i])
      (coordinateWordDerivative_contDiff_infty f hf [j]) k x,
    coordinateWordDerivative_single_square f hf k x]
  have hd1 : StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [k] (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j,i] f) = StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [k,j,i] f := rfl
  have hd2 : StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [k] (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [i] f) = StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [k,i] f := rfl
  have hd3 : StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [k] (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] f) = StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [k,j] f := rfl
  rw [hd1,hd2,hd3]
  field_simp [hz x]
  ring

end Spatial.Analysis

end
end

section

noncomputable section
open scoped ContDiff
namespace Spatial.Analysis

theorem pekarTranslationScore_eq_scaled_log (i : Fin 3) :
    pekarTranslationScore i = fun y => -(2*StrongCoupling.Pekar.fieldTranslationGramConstant)⁻¹ *
      coordinateLogarithmicDerivative pekarFieldConvolutionRepresentative i y := by
  funext y
  dsimp only [pekarTranslationScore,coordinateLogarithmicDerivative]
  field_simp [ne_of_gt StrongCoupling.Pekar.fieldTranslationGramConstant_pos,ne_of_gt (pekarFieldConvolutionRepresentative_pos y)]


theorem pekarTranslationScore_word (i : Fin 3) (w : List (Fin 3)) :
    StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (pekarTranslationScore i) = fun y =>
      -(2*StrongCoupling.Pekar.fieldTranslationGramConstant)⁻¹ *
        StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (coordinateLogarithmicDerivative pekarFieldConvolutionRepresentative i) y := by
  let L : ℝ →L[ℝ] ℝ := -(2*StrongCoupling.Pekar.fieldTranslationGramConstant)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hlog : ContDiff ℝ ∞ (coordinateLogarithmicDerivative pekarFieldConvolutionRepresentative i) :=
    coordinateLogarithmicDerivative_contDiff _ pekarFieldConvolutionRepresentative_contDiff
      (fun y => ne_of_gt (pekarFieldConvolutionRepresentative_pos y)) i
  have he : pekarTranslationScore i=fun y => L (coordinateLogarithmicDerivative pekarFieldConvolutionRepresentative i y) := by
    rw [pekarTranslationScore_eq_scaled_log]
    rfl
  rw [he,coordinateWordDerivative_clm L _ hlog w]
  rfl

end Spatial.Analysis

end
end

section

noncomputable section
open scoped ContDiff
namespace Spatial.Analysis

theorem coordinateLogarithmicDerivative_first_ratio (f : Spatial.EuclideanSpace3 → ℝ)
    (hf : ContDiff ℝ ∞ f) (hz : ∀ x, f x ≠ 0) (i j : Fin 3) (x : Spatial.EuclideanSpace3) :
    StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] (coordinateLogarithmicDerivative f i) x =
      StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j,i] f x/f x-
        (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [i] f x/f x)*(StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] f x/f x) := by
  rw [coordinateLogarithmicDerivative_first f hf hz i j x]
  field_simp [hz x]


theorem coordinateLogarithmicDerivative_second_ratio (f : Spatial.EuclideanSpace3 → ℝ)
    (hf : ContDiff ℝ ∞ f) (hz : ∀ x, f x ≠ 0) (i j k : Fin 3) (x : Spatial.EuclideanSpace3) :
    StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [k,j] (coordinateLogarithmicDerivative f i) x =
      StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [k,j,i] f x/f x-
        (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j,i] f x/f x)*(StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [k] f x/f x)-
        (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [k,i] f x/f x)*(StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] f x/f x)-
        (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [i] f x/f x)*(StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [k,j] f x/f x)+
        2*(StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [i] f x/f x)*(StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] f x/f x)*
          (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [k] f x/f x) := by
  rw [coordinateLogarithmicDerivative_second f hf hz i j k x]
  field_simp [hz x]
  ring

end Spatial.Analysis

end
end
