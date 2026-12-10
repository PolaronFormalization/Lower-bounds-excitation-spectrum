import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import ExcitationLowerBound.Center.Geometry.CoordinateWordLocalCongruence
import ExcitationLowerBound.Center.Geometry.LogarithmicDerivativeRatioForm
import StrongCoupling.Analysis.Sobolev.Derivatives
import StrongCoupling.Classical.Hessian.Covariance
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Basic

/-!
# Center Score Map
-/

section

noncomputable section
namespace Spatial.Analysis

/-- Every fixed ordinary derivative is bounded relative to the same original
positive field, by the native upper and lower polynomial tails. -/
theorem pekarField_word_relative_bound (w : List (Fin 3)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y,
      |StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w pekarFieldConvolutionRepresentative y| ≤
        K*pekarFieldConvolutionRepresentative y := by
  obtain ⟨c,hc,hlower⟩ := pekarFieldConvolutionRepresentative_positive_lower
  obtain ⟨C,hC,hupper⟩ := pekarFieldConvolutionRepresentative_word_decay w
  refine ⟨C/c,div_nonneg hC hc.le,?_⟩
  intro y
  have ht : 1 ≤ 1+‖y‖ := by linarith only [norm_nonneg y]
  have htpos : 0 < 1+‖y‖ := lt_of_lt_of_le zero_lt_one ht
  have hp : (1+‖y‖)^2 ≤ (1+‖y‖)^(2+w.length) := by
    rw [pow_add]
    exact le_mul_of_one_le_right (pow_nonneg htpos.le 2) (one_le_pow₀ ht)
  have hs : C/(1+‖y‖)^(2+w.length) ≤ C/(1+‖y‖)^2 :=
    div_le_div_of_nonneg_left hC (pow_pos htpos 2) hp
  calc
    _ ≤ C/(1+‖y‖)^2 := (hupper y).trans hs
    _ = (C/c)*(c/(1+‖y‖)^2) := by field_simp [ne_of_gt hc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (hlower y) (div_nonneg hC hc.le)

theorem pekarField_word_quotient_bounded (w : List (Fin 3)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y,
      |StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w pekarFieldConvolutionRepresentative y /
        pekarFieldConvolutionRepresentative y| ≤ K := by
  obtain ⟨K,hK,hb⟩ := pekarField_word_relative_bound w
  refine ⟨K,hK,?_⟩
  intro y
  rw [abs_div,abs_of_pos (pekarFieldConvolutionRepresentative_pos y)]
  exact (div_le_iff₀ (pekarFieldConvolutionRepresentative_pos y)).mpr (hb y)

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
variable {α : Type*}

theorem exists_uniform_abs_bound_sub (f g : α → ℝ)
    (hf : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C)
    (hg : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |g x| ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x-g x| ≤ C := by
  obtain ⟨A,hA,hAb⟩ := hf
  obtain ⟨B,hB,hBb⟩ := hg
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro x
  have hs : |f x-g x| ≤ |f x|+|g x| := by
    simpa only [Real.norm_eq_abs] using norm_sub_le (f x) (g x)
  exact hs.trans (add_le_add (hAb x) (hBb x))

theorem exists_uniform_abs_bound_add (f g : α → ℝ)
    (hf : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C)
    (hg : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |g x| ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x+g x| ≤ C := by
  obtain ⟨A,hA,hAb⟩ := hf
  obtain ⟨B,hB,hBb⟩ := hg
  exact ⟨A+B,add_nonneg hA hB,fun x => (abs_add_le _ _).trans (add_le_add (hAb x) (hBb x))⟩

theorem exists_uniform_abs_bound_mul (f g : α → ℝ)
    (hf : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C)
    (hg : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |g x| ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x*g x| ≤ C := by
  obtain ⟨A,hA,hAb⟩ := hf
  obtain ⟨B,hB,hBb⟩ := hg
  refine ⟨A*B,mul_nonneg hA hB,?_⟩
  intro x
  rw [abs_mul]
  exact mul_le_mul (hAb x) (hBb x) (abs_nonneg _) hA

theorem exists_uniform_abs_bound_const (c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : α, |c| ≤ C := ⟨|c|,abs_nonneg c,fun _ => le_rfl⟩

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

theorem pekarLogarithmicDerivative_bounded (i : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |coordinateLogarithmicDerivative pekarFieldConvolutionRepresentative i y| ≤ C :=
  pekarField_word_quotient_bounded [i]

theorem pekarLogarithmicDerivative_first_bounded (i j : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y,
      |StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] (coordinateLogarithmicDerivative pekarFieldConvolutionRepresentative i) y| ≤ C := by
  let r (w : List (Fin 3)) (y : Spatial.EuclideanSpace3) :=
    StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w pekarFieldConvolutionRepresentative y/pekarFieldConvolutionRepresentative y
  have hr (w : List (Fin 3)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |r w y| ≤ C :=
    pekarField_word_quotient_bounded w
  obtain ⟨C,hC,hb⟩ := exists_uniform_abs_bound_sub (r [j,i]) (fun y => r [i] y*r [j] y)
    (hr [j,i]) (exists_uniform_abs_bound_mul _ _ (hr [i]) (hr [j]))
  refine ⟨C,hC,?_⟩
  intro y
  rw [coordinateLogarithmicDerivative_first_ratio _ pekarFieldConvolutionRepresentative_contDiff
    (fun x => ne_of_gt (pekarFieldConvolutionRepresentative_pos x)) i j y]
  convert hb y using 1

theorem pekarLogarithmicDerivative_second_bounded (i j k : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y,
      |StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [k,j] (coordinateLogarithmicDerivative pekarFieldConvolutionRepresentative i) y| ≤ C := by
  let r (w : List (Fin 3)) (y : Spatial.EuclideanSpace3) :=
    StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w pekarFieldConvolutionRepresentative y/pekarFieldConvolutionRepresentative y
  have hr (w : List (Fin 3)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |r w y| ≤ C :=
    pekarField_word_quotient_bounded w
  have hm (v w : List (Fin 3)) := exists_uniform_abs_bound_mul (r v) (r w) (hr v) (hr w)
  let p1 := fun y => r [k,j,i] y-r [j,i] y*r [k] y
  let p2 := fun y => p1 y-r [k,i] y*r [j] y
  let p3 := fun y => p2 y-r [i] y*r [k,j] y
  have h1 : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |p1 y| ≤ C :=
    exists_uniform_abs_bound_sub _ _ (hr [k,j,i]) (hm [j,i] [k])
  have h2 : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |p2 y| ≤ C :=
    exists_uniform_abs_bound_sub _ _ h1 (hm [k,i] [j])
  have h3 : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |p3 y| ≤ C :=
    exists_uniform_abs_bound_sub _ _ h2 (hm [i] [k,j])
  have h4 : ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |2*r [i] y*r [j] y*r [k] y| ≤ C :=
    exists_uniform_abs_bound_mul _ _
      (exists_uniform_abs_bound_mul _ _
        (exists_uniform_abs_bound_mul _ _ (exists_uniform_abs_bound_const 2) (hr [i])) (hr [j])) (hr [k])
  obtain ⟨C,hC,hb⟩ := exists_uniform_abs_bound_add _ _ h3 h4
  refine ⟨C,hC,?_⟩
  intro y
  rw [coordinateLogarithmicDerivative_second_ratio _ pekarFieldConvolutionRepresentative_contDiff
    (fun x => ne_of_gt (pekarFieldConvolutionRepresentative_pos x)) i j k y]
  convert hb y using 1

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

theorem pekarLogarithmicDerivative_short_word_bounded (i : Fin 3) (w : List (Fin 3)) (hw : w.length ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y,
      |StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (coordinateLogarithmicDerivative pekarFieldConvolutionRepresentative i) y| ≤ C := by
  cases w with
  | nil => exact pekarLogarithmicDerivative_bounded i
  | cons j w =>
    cases w with
    | nil => exact pekarLogarithmicDerivative_first_bounded i j
    | cons k w =>
      cases w with
      | nil => exact pekarLogarithmicDerivative_second_bounded i k j
      | cons l w => simp only [List.length_cons] at hw; omega

theorem pekarTranslationScore_word_bounded (i : Fin 3) (w : List (Fin 3)) (hw : w.length ≤ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, |StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (pekarTranslationScore i) y| ≤ C := by
  obtain ⟨B,hB,hb⟩ := pekarLogarithmicDerivative_short_word_bounded i w hw
  let c : ℝ := -(2*StrongCoupling.Pekar.fieldTranslationGramConstant)⁻¹
  refine ⟨|c| *B,mul_nonneg (abs_nonneg c) hB,?_⟩
  intro y
  rw [pekarTranslationScore_word]
  change |c * StrongCoupling.Analysis.Sobolev.coordinateWordDerivative w (coordinateLogarithmicDerivative pekarFieldConvolutionRepresentative i) y| ≤ |c| *B
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hb y) (abs_nonneg c)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

theorem integrable_pekarField_square :
    Integrable (fun y => (pekarFieldConvolutionRepresentative y)^2) volume := by
  have h := integrable_pekarField_word_mul [] []
  change Integrable (fun y => pekarFieldConvolutionRepresentative y*pekarFieldConvolutionRepresentative y) volume at h
  simpa only [pow_two] using h

theorem integrable_pekarTranslationScore_first_density (i j : Fin 3) :
    Integrable (fun y => StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] (pekarTranslationScore i) y*
      (pekarFieldConvolutionRepresentative y)^2) volume := by
  obtain ⟨B,_,hb⟩ := pekarTranslationScore_word_bounded i [j] (by simp)
  have hi := integrable_pekarField_square.const_mul B
  apply hi.mono'
    (((coordinateWordDerivative_contDiff_infty _ (pekarTranslationScore_contDiff i) [j]).continuous).mul
      (pekarFieldConvolutionRepresentative_contDiff.continuous.pow 2)).aestronglyMeasurable
  filter_upwards [] with y
  change ‖StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] (pekarTranslationScore i) y*(pekarFieldConvolutionRepresentative y)^2‖ ≤ B*(pekarFieldConvolutionRepresentative y)^2
  rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_right (hb y) (sq_nonneg _)

theorem integrable_pekarTranslationScore_density_first (i j : Fin 3) :
    Integrable (fun y => pekarTranslationScore i y*
      StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] (fun x => (pekarFieldConvolutionRepresentative x)^2) y) volume := by
  apply ((integrable_pekarTranslationScore_field_first i j).const_mul 2).congr
  filter_upwards [] with y
  rw [coordinateWordDerivative_single_square _ pekarFieldConvolutionRepresentative_contDiff j y]
  ring

/-- All three L1 premises of native global IBP are proved above; no boundary
limit or calibration equation is assumed. -/
theorem pekarTranslationScore_density_ibp (i j : Fin 3) :
    (∫ y, StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] (pekarTranslationScore i) y*
      (pekarFieldConvolutionRepresentative y)^2) =
      -2*(∫ y, pekarTranslationScore i y*pekarFieldConvolutionRepresentative y*
        StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] pekarFieldConvolutionRepresentative y) := by
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (integrable_pekarTranslationScore_first_density i j)
    (integrable_pekarTranslationScore_density_first i j)
    (integrable_pekarTranslationScore_density i)
    (fun y _ => ((pekarTranslationScore_contDiff i).differentiable (by simp)) y)
    (fun y _ => ((pekarFieldConvolutionRepresentative_contDiff.pow 2).differentiable (by simp)) y)
  have he : (∫ y, pekarTranslationScore i y*
      StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] (fun x => (pekarFieldConvolutionRepresentative x)^2) y) =
      -(∫ y, StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] (pekarTranslationScore i) y*
        (pekarFieldConvolutionRepresentative y)^2) := by
    convert h using 1 <;> rfl
  have hs : (∫ y, pekarTranslationScore i y*
      StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] (fun x => (pekarFieldConvolutionRepresentative x)^2) y) =
      2*(∫ y, pekarTranslationScore i y*pekarFieldConvolutionRepresentative y*
        StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] pekarFieldConvolutionRepresentative y) := by
    calc
      _ = ∫ y, 2*(pekarTranslationScore i y*pekarFieldConvolutionRepresentative y*
          StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] pekarFieldConvolutionRepresentative y) := by
        apply integral_congr_ae
        filter_upwards [] with y
        rw [coordinateWordDerivative_single_square _ pekarFieldConvolutionRepresentative_contDiff j y]
        ring
      _ = _ := integral_const_mul _ _
  rw [hs] at he
  linarith only [he]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis

theorem pekarTranslationScore_derivative_calibration (i j : Fin 3) :
    (∫ y, StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] (pekarTranslationScore i) y*
      (pekarFieldConvolutionRepresentative y)^2) = if i=j then 1 else 0 := by
  rw [pekarTranslationScore_density_ibp,integral_pekarTranslationScore_field_first]
  by_cases hij : i=j
  · simp only [ite_eq_left hij]
    field_simp [ne_of_gt StrongCoupling.Pekar.fieldTranslationGramConstant_pos]

  · simp only [ite_eq_right hij]
    norm_num

theorem pekarTranslationScore_sum_sq_calibration :
    (∫ y, (∑ i : Fin 3, (pekarTranslationScore i y)^2)*(pekarFieldConvolutionRepresentative y)^2) =
      3/(4*StrongCoupling.Pekar.fieldTranslationGramConstant) := by
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => integrable_pekarTranslationScore_sq_density i)]
  simp only [integral_pekarTranslationScore_sq_density,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

private theorem pekarReferenceWeight_measurable :
    Measurable (fun y => ENNReal.ofReal ((pekarFieldConvolutionRepresentative y)^2)) :=
  ENNReal.measurable_ofReal.comp (pekarFieldConvolutionRepresentative_contDiff.continuous.measurable.pow_const 2)

theorem integrable_pekarReferenceMeasure_iff (g : Spatial.EuclideanSpace3 → ℝ) :
    Integrable g (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ↔
      Integrable (fun y => g y*(pekarFieldConvolutionRepresentative y)^2) volume := by
  rw [pekarReferenceMeasure_eq_withDensity,
    integrable_withDensity_iff_integrable_smul' pekarReferenceWeight_measurable
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have he : (fun y => (ENNReal.ofReal ((pekarFieldConvolutionRepresentative y)^2)).toReal • g y) =
      fun y => g y*(pekarFieldConvolutionRepresentative y)^2 := by
    funext y
    rw [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,mul_comm]
  rw [he]

theorem integral_pekarReferenceMeasure (g : Spatial.EuclideanSpace3 → ℝ) :
    (∫ y, g y ∂fieldDensityMeasure StrongCoupling.Pekar.centeredField) =
      ∫ y, g y*(pekarFieldConvolutionRepresentative y)^2 := by
  rw [pekarReferenceMeasure_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul pekarReferenceWeight_measurable
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul,mul_comm]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis

def pekarTranslationScoreVector (y : Spatial.EuclideanSpace3) : Spatial.EuclideanSpace3 :=
  WithLp.toLp 2 (fun i : Fin 3 => pekarTranslationScore i y)

theorem pekarTranslationScoreVector_apply (y : Spatial.EuclideanSpace3) (i : Fin 3) :
    pekarTranslationScoreVector y i=pekarTranslationScore i y := rfl

theorem integrable_pekarTranslationScore_reference (i : Fin 3) :
    Integrable (pekarTranslationScore i) (fieldDensityMeasure StrongCoupling.Pekar.centeredField) :=
  (integrable_pekarReferenceMeasure_iff _).mpr (integrable_pekarTranslationScore_density i)

theorem integral_pekarTranslationScore_reference_zero (i : Fin 3) :
    (∫ y, pekarTranslationScore i y ∂fieldDensityMeasure StrongCoupling.Pekar.centeredField)=0 := by
  rw [integral_pekarReferenceMeasure,integral_pekarTranslationScore_density_zero]

theorem integrable_pekarTranslationScore_first_reference (i j : Fin 3) :
    Integrable (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] (pekarTranslationScore i)) (fieldDensityMeasure StrongCoupling.Pekar.centeredField) :=
  (integrable_pekarReferenceMeasure_iff _).mpr (integrable_pekarTranslationScore_first_density i j)

theorem integral_pekarTranslationScore_first_reference (i j : Fin 3) :
    (∫ y, StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] (pekarTranslationScore i) y ∂fieldDensityMeasure StrongCoupling.Pekar.centeredField) =
      if i=j then 1 else 0 := by
  rw [integral_pekarReferenceMeasure,pekarTranslationScore_derivative_calibration]

theorem integrable_pekarTranslationScoreVector_sq_reference :
    Integrable (fun y => ‖pekarTranslationScoreVector y‖^2) (fieldDensityMeasure StrongCoupling.Pekar.centeredField) := by
  apply (integrable_pekarReferenceMeasure_iff _).mpr
  simp_rw [EuclideanSpace.real_norm_sq_eq,pekarTranslationScoreVector_apply,Finset.sum_mul]
  exact integrable_finsetSum _ (fun i _ => integrable_pekarTranslationScore_sq_density i)

theorem integral_pekarTranslationScoreVector_sq_reference :
    (∫ y, ‖pekarTranslationScoreVector y‖^2 ∂fieldDensityMeasure StrongCoupling.Pekar.centeredField) =
      3/(4*StrongCoupling.Pekar.fieldTranslationGramConstant) := by
  rw [integral_pekarReferenceMeasure]
  simp only [EuclideanSpace.real_norm_sq_eq,pekarTranslationScoreVector_apply]
  exact pekarTranslationScore_sum_sq_calibration

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped ContDiff
namespace Spatial.Analysis

theorem pekarTranslationScoreVector_contDiff : ContDiff ℝ ∞ pekarTranslationScoreVector := by
  apply (contDiff_piLp 2).mpr
  intro i
  change ContDiff ℝ ∞ (pekarTranslationScore i)
  exact pekarTranslationScore_contDiff i

theorem integrable_pekarTranslationScore_shift (ν : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] (q : Spatial.EuclideanSpace3) (i : Fin 3) :
    Integrable (fun y => pekarTranslationScore i (y-q)) ν := by
  obtain ⟨C,_,hb⟩ := pekarTranslationScore_word_bounded i [] (by simp)
  apply (integrable_const C).mono'
    ((pekarTranslationScore_contDiff i).continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  filter_upwards [] with y
  rw [Real.norm_eq_abs]
  convert hb (y-q) using 1; rfl

theorem integrable_pekarTranslationScoreVector_shift (ν : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] (q : Spatial.EuclideanSpace3) :
    Integrable (fun y => pekarTranslationScoreVector (y-q)) ν := by
  apply integrable_piLp_iff.mpr
  intro i
  exact integrable_pekarTranslationScore_shift ν q i

/-- The literal vector integral in the source contraction construction. -/
def centerScoreMap (ν : Measure Spatial.EuclideanSpace3) (q : Spatial.EuclideanSpace3) :
    Spatial.EuclideanSpace3 := ∫ y, pekarTranslationScoreVector (y-q) ∂ν

theorem centerScoreMap_apply (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
    (q : Spatial.EuclideanSpace3) (i : Fin 3) :
    centerScoreMap ν q i=∫ y, pekarTranslationScore i (y-q) ∂ν := by
  have h := eval_integral_piLp (f := fun y => pekarTranslationScoreVector (y-q))
    (fun j => integrable_pekarTranslationScore_shift ν q j) i
  convert h using 1 <;> rfl

end Spatial.Analysis

end
end
