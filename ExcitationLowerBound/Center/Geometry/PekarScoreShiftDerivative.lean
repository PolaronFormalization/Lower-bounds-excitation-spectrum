import ExcitationLowerBound.Center.Geometry.CenterScoreMap
import ExcitationLowerBound.Center.Geometry.PekarDensityWordDifferentiation
import ExcitationLowerBound.Center.Geometry.SmoothRieszDensityIdentification
import StrongCoupling.Analysis.Sobolev.Derivatives
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Probability.FiniteBoundedLipschitzDistance
import StrongCoupling.Spatial.Probability.FiniteCutoffExtraction

/-!
# Pekar Score Shift Derivative
-/

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis

def normalizedBoundedLipschitzTest (g : Spatial.EuclideanSpace3 → ℝ)
    (A L : ℝ≥0) (hA : ∀ x, |g x| ≤ A) (hL : LipschitzWith L g) : BoundedLipschitzTest := by
  let C : ℝ≥0 := A+L+1
  have hC : 0 < (C:ℝ) := by dsimp only [C]; simp only [NNReal.coe_add,NNReal.coe_one]; positivity
  refine {
    toFun := fun x => g x/(C:ℝ)
    amplitude := A/C
    slope := L/C
    budget := ?_
    value_bound := ?_
    lipschitz := ?_ }
  · change (A:ℝ)/(C:ℝ)+(L:ℝ)/(C:ℝ) ≤ 1
    rw [←add_div]
    apply (div_le_iff₀ hC).mpr
    dsimp only [C]
    simp only [NNReal.coe_add,NNReal.coe_one]
    linarith
  · intro x
    change |g x/(C:ℝ)| ≤ (A:ℝ)/(C:ℝ)
    rw [abs_div,abs_of_pos hC]
    exact div_le_div_of_nonneg_right (hA x) hC.le
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change |g x/(C:ℝ)-g y/(C:ℝ)| ≤ ((L:ℝ)/(C:ℝ))*dist x y
    rw [←sub_div,abs_div,abs_of_pos hC]
    have hxy : |g x-g y| ≤ (L:ℝ)*dist x y := by
      simpa only [Real.dist_eq] using hL.dist_le_mul x y
    exact (div_le_div_of_nonneg_right hxy hC.le).trans_eq (by ring)

theorem boundedLipschitzDistance_bounded_lipschitz_test
    (g : Spatial.EuclideanSpace3 → ℝ) (A L : ℝ≥0)
    (hA : ∀ x, |g x| ≤ A) (hL : LipschitzWith L g)
    (ν σ : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] [IsFiniteMeasure σ] :
    |(∫ x, g x ∂ν)-(∫ x, g x ∂σ)| ≤
      ((A:ℝ)+(L:ℝ)+1)*boundedLipschitzDistance ν σ := by
  let C : ℝ≥0 := A+L+1
  have hC : 0 < (C:ℝ) := by dsimp only [C]; simp only [NNReal.coe_add,NNReal.coe_one]; positivity
  have h := boundedLipschitzDistance_test_le_finite ν σ (normalizedBoundedLipschitzTest g A L hA hL)
  change |(∫ x, g x/(C:ℝ) ∂ν)-(∫ x, g x/(C:ℝ) ∂σ)| ≤ boundedLipschitzDistance ν σ at h
  rw [integral_div,integral_div,←sub_div,abs_div,abs_of_pos hC] at h
  have hs := (div_le_iff₀ hC).mp h
  simpa only [C,NNReal.coe_add,NNReal.coe_one,mul_comm] using hs

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis

theorem lipschitzWith_sub_right_shift (g : Spatial.EuclideanSpace3 → ℝ)
    (L : ℝ≥0) (hL : LipschitzWith L g) (q : Spatial.EuclideanSpace3) :
    LipschitzWith L (fun y => g (y-q)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [dist_sub_right] using hL.dist_le_mul (x-q) (y-q)

theorem boundedLipschitzDistance_shifted_test (g : Spatial.EuclideanSpace3 → ℝ)
    (A L : ℝ≥0) (hA : ∀ x, |g x| ≤ A) (hL : LipschitzWith L g)
    (ν σ : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    (q : Spatial.EuclideanSpace3) :
    |(∫ x, g (x-q) ∂ν)-(∫ x, g (x-q) ∂σ)| ≤
      ((A:ℝ)+(L:ℝ)+1)*boundedLipschitzDistance ν σ :=
  boundedLipschitzDistance_bounded_lipschitz_test _ A L (fun x => hA (x-q))
    (lipschitzWith_sub_right_shift g L hL q) ν σ

end Spatial.Analysis

end
end

section

noncomputable section
open scoped ContDiff
namespace Spatial.Analysis

theorem coordinateWordDerivative_pair_fderiv (f : Spatial.EuclideanSpace3 → ℝ)
    (hf : ContDiff ℝ ∞ f) (j k : Fin 3) (x : Spatial.EuclideanSpace3) :
    StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j,k] f x =
      fderiv ℝ (fderiv ℝ f) x (momentumAxis j) (momentumAxis k) := by
  let L := ContinuousLinearMap.apply ℝ ℝ (momentumAxis k)
  have h := congrFun (coordinateWordDerivative_clm L (fderiv ℝ f)
    (hf.fderiv_right (by simp)) [j]) x
  convert h using 1 <;> rfl

end Spatial.Analysis

end
end

section

noncomputable section
open scoped ContDiff BigOperators
namespace Spatial.Analysis

theorem pekarTranslationScore_fderiv_bounded (i : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖fderiv ℝ (pekarTranslationScore i) y‖ ≤ C := by
  have hall (j : Fin 3) := pekarTranslationScore_word_bounded i [j] (by simp)
  choose B hB hb using hall
  refine ⟨∑ j : Fin 3, B j,Finset.sum_nonneg (fun j _ => hB j),?_⟩
  intro y
  apply (spatialAxis_clm_norm_le_sum (fderiv ℝ (pekarTranslationScore i) y)).trans
  apply Finset.sum_le_sum
  intro j _
  convert hb j y using 1; simp only [Real.norm_eq_abs]; rfl

theorem pekarTranslationScore_second_fderiv_bounded (i : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖fderiv ℝ (fderiv ℝ (pekarTranslationScore i)) y‖ ≤ C := by
  have hall (j k : Fin 3) := pekarTranslationScore_word_bounded i [j,k] (by simp)
  choose B hB hb using hall
  refine ⟨∑ j : Fin 3, ∑ k : Fin 3, B j k,
    Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun k _ => hB j k)),?_⟩
  intro y
  apply (spatialAxis_clm_norm_le_sum (fderiv ℝ (fderiv ℝ (pekarTranslationScore i)) y)).trans
  apply Finset.sum_le_sum
  intro j _
  apply (spatialAxis_clm_norm_le_sum (fderiv ℝ (fderiv ℝ (pekarTranslationScore i)) y (momentumAxis j))).trans
  apply Finset.sum_le_sum
  intro k _
  rw [←coordinateWordDerivative_pair_fderiv _ (pekarTranslationScore_contDiff i) j k y,Real.norm_eq_abs]
  exact hb j k y

end Spatial.Analysis

end
end

section

noncomputable section
open scoped NNReal ContDiff
namespace Spatial.Analysis

theorem exists_pekarTranslationScore_lipschitz (i : Fin 3) :
    ∃ L : ℝ≥0, LipschitzWith L (pekarTranslationScore i) := by
  obtain ⟨C,hC,hb⟩ := pekarTranslationScore_fderiv_bounded i
  refine ⟨⟨C,hC⟩,lipschitzWith_of_nnNorm_fderiv_le
    ((pekarTranslationScore_contDiff i).differentiable (by simp)) ?_⟩
  intro y
  exact_mod_cast hb y

theorem exists_pekarTranslationScore_fderiv_lipschitz (i : Fin 3) :
    ∃ L : ℝ≥0, LipschitzWith L (fderiv ℝ (pekarTranslationScore i)) := by
  obtain ⟨C,hC,hb⟩ := pekarTranslationScore_second_fderiv_bounded i
  have hd : ContDiff ℝ ∞ (fderiv ℝ (pekarTranslationScore i)) :=
    (pekarTranslationScore_contDiff i).fderiv_right (by simp)
  refine ⟨⟨C,hC⟩,lipschitzWith_of_nnNorm_fderiv_le
    (hd.differentiable (by simp)) ?_⟩
  intro y
  exact_mod_cast hb y

theorem exists_pekarTranslationScore_first_lipschitz (i j : Fin 3) :
    ∃ L : ℝ≥0, LipschitzWith L (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] (pekarTranslationScore i)) := by
  obtain ⟨L,hL⟩ := exists_pekarTranslationScore_fderiv_lipschitz i
  let E := ContinuousLinearMap.apply ℝ ℝ (momentumAxis j)
  refine ⟨‖E‖₊*L,?_⟩
  convert E.lipschitzWith.comp hL using 1; rfl

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis

theorem pekarTranslationScore_BL_constant (i : Fin 3) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ν σ : Measure Spatial.EuclideanSpace3)
      [IsFiniteMeasure ν] [IsFiniteMeasure σ] (q : Spatial.EuclideanSpace3),
      |(∫ y, pekarTranslationScore i (y-q) ∂ν)-(∫ y, pekarTranslationScore i (y-q) ∂σ)| ≤
        K*boundedLipschitzDistance ν σ := by
  obtain ⟨A,hA,hb⟩ := pekarTranslationScore_word_bounded i [] (by simp)
  obtain ⟨L,hL⟩ := exists_pekarTranslationScore_lipschitz i
  refine ⟨A+(L:ℝ)+1,by positivity,?_⟩
  intro ν σ hν hσ q
  let := hν
  let := hσ
  apply boundedLipschitzDistance_shifted_test _ (⟨A,hA⟩:ℝ≥0) L _ hL ν σ q
  intro y
  convert hb y using 1 <;> rfl

theorem pekarTranslationScore_first_BL_constant (i j : Fin 3) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ν σ : Measure Spatial.EuclideanSpace3)
      [IsFiniteMeasure ν] [IsFiniteMeasure σ] (q : Spatial.EuclideanSpace3),
      |(∫ y, StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] (pekarTranslationScore i) (y-q) ∂ν)-
        (∫ y, StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] (pekarTranslationScore i) (y-q) ∂σ)| ≤
        K*boundedLipschitzDistance ν σ := by
  obtain ⟨A,hA,hb⟩ := pekarTranslationScore_word_bounded i [j] (by simp)
  obtain ⟨L,hL⟩ := exists_pekarTranslationScore_first_lipschitz i j
  refine ⟨A+(L:ℝ)+1,by positivity,?_⟩
  intro ν σ hν hσ q
  let := hν
  let := hσ
  exact boundedLipschitzDistance_shifted_test _ (⟨A,hA⟩:ℝ≥0) L hb hL ν σ q

end Spatial.Analysis

end
end

section

noncomputable section
open scoped NNReal BigOperators
namespace Spatial.Analysis

theorem spatial_norm_le_sum_abs (x : Spatial.EuclideanSpace3) : ‖x‖ ≤ ∑ i : Fin 3, |x i| := by
  calc
    _ = ‖∑ i : Fin 3, x i • momentumAxis i‖ := congrArg norm (spatialAxis_expansion x).symm
    _ ≤ ∑ i : Fin 3, ‖x i • momentumAxis i‖ := norm_sum_le _ _
    _ = _ := by simp only [norm_smul,Real.norm_eq_abs,momentumAxis_norm,mul_one]

theorem exists_pekarTranslationScoreVector_lipschitz :
    ∃ L : ℝ≥0, LipschitzWith L pekarTranslationScoreVector := by
  choose L hL using exists_pekarTranslationScore_lipschitz
  refine ⟨∑ i : Fin 3, L i,?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  calc
    dist (pekarTranslationScoreVector x) (pekarTranslationScoreVector y) =
      ‖pekarTranslationScoreVector x-pekarTranslationScoreVector y‖ := dist_eq_norm _ _
    _ ≤ ∑ i : Fin 3, |pekarTranslationScore i x-pekarTranslationScore i y| := by
      convert spatial_norm_le_sum_abs (pekarTranslationScoreVector x-pekarTranslationScoreVector y) using 1; rfl
    _ ≤ ∑ i : Fin 3, (L i:ℝ)*dist x y := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [Real.dist_eq] using (hL i).dist_le_mul x y
    _ = _ := by rw [NNReal.coe_sum,Finset.sum_mul]

theorem exists_pekarTranslationScoreVector_fderiv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖fderiv ℝ pekarTranslationScoreVector y‖ ≤ C := by
  obtain ⟨L,hL⟩ := exists_pekarTranslationScoreVector_lipschitz
  exact ⟨L,L.coe_nonneg,fun _ => norm_fderiv_le_of_lipschitz ℝ hL⟩

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis

theorem centerScoreMap_BL_constant :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ν σ : Measure Spatial.EuclideanSpace3)
      [IsFiniteMeasure ν] [IsFiniteMeasure σ] (q : Spatial.EuclideanSpace3),
      ‖centerScoreMap ν q-centerScoreMap σ q‖ ≤ K*boundedLipschitzDistance ν σ := by
  choose K hK hb using pekarTranslationScore_BL_constant
  refine ⟨∑ i : Fin 3, K i,Finset.sum_nonneg (fun i _ => hK i),?_⟩
  intro ν σ hν hσ q
  let := hν
  let := hσ
  calc
    _ ≤ ∑ i : Fin 3, |(centerScoreMap ν q-centerScoreMap σ q) i| := spatial_norm_le_sum_abs _
    _ ≤ ∑ i : Fin 3, K i*boundedLipschitzDistance ν σ := by
      apply Finset.sum_le_sum
      intro i _
      change |centerScoreMap ν q i-centerScoreMap σ q i| ≤ _
      rw [centerScoreMap_apply,centerScoreMap_apply]
      exact hb i ν σ q
    _ = _ := (Finset.sum_mul _ _ _).symm

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set
open scoped NNReal
namespace Spatial.Analysis

theorem boundedLipschitzDistance_reverse_triangle_finite
    (ν σ ρ : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] [IsFiniteMeasure σ] [IsFiniteMeasure ρ] :
    |boundedLipschitzDistance ν ρ-boundedLipschitzDistance σ ρ| ≤ boundedLipschitzDistance ν σ := by
  have h1 := boundedLipschitzDistance_triangle_finite ν σ ρ
  have h2 := boundedLipschitzDistance_triangle_finite σ ν ρ
  rw [boundedLipschitzDistance_symm σ ν] at h2
  exact abs_le.mpr ⟨by linarith only [h2],by linarith only [h1]⟩

theorem boundedLipschitzDistance_translate_le_finite (ν σ : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] [IsFiniteMeasure σ] (q : Spatial.EuclideanSpace3) :
    boundedLipschitzDistance (translatedProbabilityMeasure q ν) (translatedProbabilityMeasure q σ) ≤
      boundedLipschitzDistance ν σ := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨f,rfl⟩
  change |(∫ x, f x ∂Measure.map (fun x => x+q) ν)-
    (∫ x, f x ∂Measure.map (fun x => x+q) σ)| ≤ _
  have hq : Measurable (fun x : Spatial.EuclideanSpace3 => x+q) :=
    (continuous_id.add continuous_const).measurable
  rw [integral_map (μ := ν) hq.aemeasurable f.lipschitz.continuous.aestronglyMeasurable,
    integral_map (μ := σ) hq.aemeasurable f.lipschitz.continuous.aestronglyMeasurable]
  exact boundedLipschitzDistance_test_le_finite ν σ (f.translate q)

theorem boundedLipschitzDistance_translate_finite (ν σ : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] [IsFiniteMeasure σ] (q : Spatial.EuclideanSpace3) :
    boundedLipschitzDistance (translatedProbabilityMeasure q ν) (translatedProbabilityMeasure q σ)=
      boundedLipschitzDistance ν σ := by
  apply le_antisymm (boundedLipschitzDistance_translate_le_finite ν σ q)
  have h := boundedLipschitzDistance_translate_le_finite
    (translatedProbabilityMeasure q ν) (translatedProbabilityMeasure q σ) (-q)
  simpa only [translatedProbabilityMeasure_comp,neg_add_cancel,translatedProbabilityMeasure_zero] using h

theorem boundedLipschitzDistance_translates_bound (ν : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] (q r : Spatial.EuclideanSpace3) :
    boundedLipschitzDistance (translatedProbabilityMeasure q ν) (translatedProbabilityMeasure r ν) ≤
      ν.real univ*dist q r := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨f,rfl⟩
  have hq : Measurable (fun x : Spatial.EuclideanSpace3 => x+q) :=
    (continuous_id.add continuous_const).measurable
  have hr : Measurable (fun x : Spatial.EuclideanSpace3 => x+r) :=
    (continuous_id.add continuous_const).measurable
  have hiq : Integrable (fun x => f (x+q)) ν := (f.translate q).integrable_finite ν
  have hir : Integrable (fun x => f (x+r)) ν := (f.translate r).integrable_finite ν
  change |(∫ x, f x ∂Measure.map (fun x => x+q) ν)-
    (∫ x, f x ∂Measure.map (fun x => x+r) ν)| ≤ _
  rw [integral_map (μ := ν) hq.aemeasurable f.lipschitz.continuous.aestronglyMeasurable,
    integral_map (μ := ν) hr.aemeasurable f.lipschitz.continuous.aestronglyMeasurable,
    ←integral_sub hiq hir]
  have hpoint (x : Spatial.EuclideanSpace3) : ‖f (x+q)-f (x+r)‖ ≤ dist q r := by
    have hs : (f.slope:ℝ) ≤ 1 := by linarith only [f.budget,f.amplitude.coe_nonneg]
    have hh : |f (x+q)-f (x+r)| ≤ (f.slope:ℝ)*dist q r := by
      simpa only [Real.dist_eq,dist_add_left] using f.lipschitz.dist_le_mul (x+q) (x+r)
    rw [Real.norm_eq_abs]
    exact hh.trans ((mul_le_mul_of_nonneg_right hs dist_nonneg).trans_eq (one_mul _))
  simpa only [Real.norm_eq_abs,mul_comm] using
    norm_integral_le_of_norm_le_const (μ := ν) (Filter.Eventually.of_forall hpoint)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem centerScoreMap_reference_translate_zero (a : Spatial.EuclideanSpace3) :
    centerScoreMap (translatedProbabilityMeasure a (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) a=0 := by
  ext i
  rw [centerScoreMap_apply]
  change (∫ y, pekarTranslationScore i (y-a) ∂Measure.map
    (fun y => y+a) (fieldDensityMeasure StrongCoupling.Pekar.centeredField))=0
  have hm : Measurable (fun y : Spatial.EuclideanSpace3 => y+a) :=
    (continuous_id.add continuous_const).measurable
  have hf : AEStronglyMeasurable (fun y => pekarTranslationScore i (y-a))
      (Measure.map (fun y => y+a) (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) :=
    ((pekarTranslationScore_contDiff i).continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  rw [integral_map (μ := fieldDensityMeasure StrongCoupling.Pekar.centeredField) hm.aemeasurable hf]
  simpa only [add_sub_cancel_right] using integral_pekarTranslationScore_reference_zero i

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem centerScoreMap_initial_constant :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
      (q₀ : Spatial.EuclideanSpace3) (δ : ℝ), 0 < δ →
      boundedLipschitzDistance ν (translatedProbabilityMeasure q₀ (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) < 2*δ →
      ‖centerScoreMap ν q₀‖ ≤ C*δ := by
  obtain ⟨K,hK,hb⟩ := centerScoreMap_BL_constant
  refine ⟨2*K+1,by positivity,?_⟩
  intro ν hν q₀ δ hδ hclose
  let := hν
  have h := hb ν (translatedProbabilityMeasure q₀ (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) q₀
  rw [centerScoreMap_reference_translate_zero,sub_zero] at h
  have hs := mul_le_mul_of_nonneg_left hclose.le hK
  nlinarith only [h,hs,hδ]

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

theorem pekarTranslationScoreVector_shift_hasFDerivAt (y q : Spatial.EuclideanSpace3) :
    HasFDerivAt (fun x => pekarTranslationScoreVector (y-x))
      (-fderiv ℝ pekarTranslationScoreVector (y-q)) q := by
  have hs : HasFDerivAt (fun x : Spatial.EuclideanSpace3 => y-x)
      (-ContinuousLinearMap.id ℝ Spatial.EuclideanSpace3) q := by
    convert (hasFDerivAt_const y q).sub (hasFDerivAt_id q) using 1 <;> first | rfl | simpa only [zero_sub]
  have hd := ((pekarTranslationScoreVector_contDiff.differentiable (by simp)) (y-q)).hasFDerivAt.comp q hs
  have he : (fderiv ℝ pekarTranslationScoreVector (y-q)).comp
      (-ContinuousLinearMap.id ℝ Spatial.EuclideanSpace3) =
      -fderiv ℝ pekarTranslationScoreVector (y-q) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply,neg_apply,ContinuousLinearMap.id_apply,map_neg]
  rw [he] at hd
  convert hd using 1; rfl

end Spatial.Analysis

end
end
