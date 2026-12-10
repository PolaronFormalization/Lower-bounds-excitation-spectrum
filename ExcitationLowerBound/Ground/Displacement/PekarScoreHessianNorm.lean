import ExcitationLowerBound.Center.Geometry.CenterFixedPointMap
import ExcitationLowerBound.Center.Geometry.CoordinateWordLocalCongruence
import ExcitationLowerBound.Center.Geometry.PekarDensityWordDifferentiation
import ExcitationLowerBound.Center.Geometry.PekarScoreShiftDerivative
import ExcitationLowerBound.Center.Geometry.PolynomialExponentialBound
import ExcitationLowerBound.Center.Measure.CollectiveCenterWorkingRadius
import ExcitationLowerBound.Center.Measure.JointConfigurationIntegrals
import StrongCoupling.Analysis.Sobolev.Derivatives
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Basic

/-!
# Pekar Score Hessian Norm
-/

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

/-- The original score is uniformly Lipschitz in its center parameter;
the original finite measure mass is retained explicitly. -/
theorem centerScoreMap_parameter_lipschitz :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
      (p q : Spatial.EuclideanSpace3),
      ‖centerScoreMap ν p-centerScoreMap ν q‖ ≤ L*ν.real Set.univ*dist p q := by
  obtain ⟨L,hL⟩ := exists_pekarTranslationScoreVector_lipschitz
  refine ⟨L,L.coe_nonneg,?_⟩
  intro ν hν p q
  let := hν
  rw [centerScoreMap,centerScoreMap,← integral_sub
    (integrable_pekarTranslationScoreVector_shift ν p)
    (integrable_pekarTranslationScoreVector_shift ν q)]
  have hb : ∀ᵐ y ∂ν, ‖pekarTranslationScoreVector (y-p)-pekarTranslationScoreVector (y-q)‖ ≤
      (L:ℝ)*dist p q := by
    filter_upwards [] with y
    have h := hL.norm_sub_le (y-p) (y-q)
    have he : (y-p)-(y-q)=q-p := by abel
    simpa only [he,← dist_eq_norm,dist_comm q p] using h
  have h := norm_integral_le_of_norm_le_const hb
  exact h.trans_eq (by ring)

/-- Source F(rho) is controlled by the actual collective center, since the
same original score vanishes at that center. -/
theorem centerScoreMap_origin_le_collectiveCenter :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν],
      ν ∈ collectiveCenterTube →
      ‖centerScoreMap ν 0‖ ≤ L*ν.real Set.univ*‖collectiveCenter ν‖ := by
  obtain ⟨L,hL,hbound⟩ := centerScoreMap_parameter_lipschitz
  refine ⟨L,hL,?_⟩
  intro ν hν hTube
  let := hν
  have h := hbound ν 0 (collectiveCenter ν)
  rw [collectiveCenter_score_zero ν hTube,sub_zero,dist_zero_left] at h
  exact h

end Spatial.Analysis

end
end

section

noncomputable section
open scoped NNReal BigOperators ContDiff
namespace Spatial.Analysis

def pekarFieldSquareValue (y : Spatial.EuclideanSpace3) : ℝ := (pekarFieldConvolutionRepresentative y)^2

theorem pekarFieldConvolutionRepresentative_fderiv_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖fderiv ℝ pekarFieldConvolutionRepresentative y‖ ≤ C := by
  have hall (j : Fin 3) := pekarFieldConvolutionRepresentative_word_bounded [j]
  choose B hB hb using hall
  refine ⟨∑ j : Fin 3, B j,Finset.sum_nonneg (fun j _ => hB j),?_⟩
  intro y
  apply (spatialAxis_clm_norm_le_sum (fderiv ℝ pekarFieldConvolutionRepresentative y)).trans
  apply Finset.sum_le_sum
  intro j _
  convert hb j y using 1; simp only [Real.norm_eq_abs]; rfl

theorem exists_pekarFieldConvolutionRepresentative_lipschitz :
    ∃ L : ℝ≥0, LipschitzWith L pekarFieldConvolutionRepresentative := by
  obtain ⟨C,hC,hbound⟩ := pekarFieldConvolutionRepresentative_fderiv_bounded
  refine ⟨⟨C,hC⟩,lipschitzWith_of_nnNorm_fderiv_le
    (pekarFieldConvolutionRepresentative_contDiff.differentiable (by simp)) ?_⟩
  intro y
  exact_mod_cast hbound y

theorem pekarFieldSquareValue_bounded_lipschitz :
    ∃ A L : ℝ≥0, (∀ y, |pekarFieldSquareValue y| ≤ A) ∧ LipschitzWith L pekarFieldSquareValue := by
  obtain ⟨B,hB,hbound⟩ := pekarFieldConvolutionRepresentative_bounded
  obtain ⟨L,hL⟩ := exists_pekarFieldConvolutionRepresentative_lipschitz
  refine ⟨⟨B^2,sq_nonneg _⟩,⟨2*B*(L:ℝ),by positivity⟩,?_,?_⟩
  · intro y
    change |(pekarFieldConvolutionRepresentative y)^2| ≤ B^2
    rw [abs_pow]
    exact (sq_le_sq₀ (abs_nonneg _) hB).mpr (hbound y)
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change |pekarFieldSquareValue x-pekarFieldSquareValue y| ≤ (2*B*(L:ℝ))*dist x y
    have he : pekarFieldSquareValue x-pekarFieldSquareValue y =
        (pekarFieldConvolutionRepresentative x-pekarFieldConvolutionRepresentative y)*
          (pekarFieldConvolutionRepresentative x+pekarFieldConvolutionRepresentative y) := by
      unfold pekarFieldSquareValue
      ring
    rw [he,abs_mul]
    have hsum : |pekarFieldConvolutionRepresentative x+pekarFieldConvolutionRepresentative y| ≤ 2*B :=
      (abs_add_le _ _).trans (by linarith only [hbound x,hbound y])
    have hdiff : |pekarFieldConvolutionRepresentative x-pekarFieldConvolutionRepresentative y| ≤ (L:ℝ)*dist x y := by
      simpa only [Real.dist_eq] using hL.dist_le_mul x y
    calc
      _ ≤ ((L:ℝ)*dist x y)*(2*B) := mul_le_mul hdiff hsum (abs_nonneg _) (by positivity)
      _ = _ := by ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem integrable_pekarFieldSquareValue : Integrable pekarFieldSquareValue (volume : Measure Spatial.EuclideanSpace3) := by
  change Integrable (fun y => (pekarFieldConvolutionRepresentative y)^2) (volume : Measure Spatial.EuclideanSpace3)
  have hi := memLp_pekarFieldConvolutionRepresentative_complex.integrable_norm_pow (p := 2) (by norm_num)
  simpa only [pekarFieldSquareValue,Complex.norm_real,Real.norm_eq_abs,sq_abs] using hi

theorem integrable_pekarField_fourth :
    Integrable (fun y => (pekarFieldConvolutionRepresentative y)^4) (volume : Measure Spatial.EuclideanSpace3) := by
  obtain ⟨A,L,hA,_⟩ := pekarFieldSquareValue_bounded_lipschitz
  apply (integrable_pekarFieldSquareValue.const_mul (A:ℝ)).mono'
    ((pekarFieldConvolutionRepresentative_contDiff.continuous.pow 4).aestronglyMeasurable)
  filter_upwards [] with y
  change ‖(pekarFieldConvolutionRepresentative y)^4‖ ≤ (A:ℝ)*(pekarFieldConvolutionRepresentative y)^2
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ (pekarFieldConvolutionRepresentative y)^4)]
  have hb : (pekarFieldConvolutionRepresentative y)^2 ≤ (A:ℝ) :=
    (le_abs_self (pekarFieldSquareValue y)).trans (hA y)
  change (pekarFieldConvolutionRepresentative y)^4 ≤ (A:ℝ)*(pekarFieldConvolutionRepresentative y)^2
  nlinarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg (pekarFieldConvolutionRepresentative y))]

theorem integral_pekarFieldSquareValue_reference :
    (∫ y, pekarFieldSquareValue y ∂fieldDensityMeasure StrongCoupling.Pekar.centeredField) =
      ∫ y, (pekarFieldConvolutionRepresentative y)^4 ∂volume := by
  rw [pekarReferenceMeasure_eq_withDensity]
  have hm : AEMeasurable (fun y => ENNReal.ofReal ((pekarFieldConvolutionRepresentative y)^2)) volume :=
    (pekarFieldConvolutionRepresentative_contDiff.continuous.measurable.pow_const 2).ennreal_ofReal.aemeasurable
  have he := integral_withDensity_eq_integral_toReal_smul₀ hm
    (ae_of_all volume (fun _ => ENNReal.ofReal_lt_top)) pekarFieldSquareValue
  refine he.trans ?_
  apply integral_congr_ae
  filter_upwards [] with y
  rw [ENNReal.toReal_ofReal (sq_nonneg _)]
  change (pekarFieldConvolutionRepresentative y)^2*(pekarFieldConvolutionRepresentative y)^2 =
    (pekarFieldConvolutionRepresentative y)^4
  ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis

theorem centeredMeasure_overlap_perturbation_constants :
    ∃ D L : ℝ, 0 < D ∧ 0 ≤ L ∧
      ∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] (q : Spatial.EuclideanSpace3),
        |(∫ y, pekarFieldSquareValue y ∂translatedProbabilityMeasure q ν)-
          (∫ y, (pekarFieldConvolutionRepresentative y)^4 ∂volume)| ≤
        D*boundedLipschitzDistance ν (fieldDensityMeasure StrongCoupling.Pekar.centeredField)+L*ν.real Set.univ*‖q‖ := by
  obtain ⟨A,L,hA,hL⟩ := pekarFieldSquareValue_bounded_lipschitz
  refine ⟨(A:ℝ)+(L:ℝ)+1,(L:ℝ),by positivity,L.coe_nonneg,?_⟩
  intro ν hν q
  let := hν
  have hmap : Measurable (fun y : Spatial.EuclideanSpace3 => y+q) :=
    (continuous_id.add continuous_const).measurable
  have htranslate : (∫ y, pekarFieldSquareValue y ∂translatedProbabilityMeasure q ν) =
      ∫ y, pekarFieldSquareValue (y-(-q)) ∂ν := by
    change (∫ y, pekarFieldSquareValue y ∂Measure.map (fun y => y+q) ν) = _
    rw [integral_map hmap.aemeasurable hL.continuous.aestronglyMeasurable]
    simp only [sub_neg_eq_add]
  have hshift := integral_bounded_lipschitz_parameter_shift pekarFieldSquareValue A L hA hL ν (-q) 0
  rw [← htranslate] at hshift
  simp only [sub_zero,dist_zero_right,norm_neg] at hshift
  have htest := boundedLipschitzDistance_bounded_lipschitz_test pekarFieldSquareValue A L hA hL
    ν (fieldDensityMeasure StrongCoupling.Pekar.centeredField)
  calc
    _ = |(∫ y, pekarFieldSquareValue y ∂translatedProbabilityMeasure q ν)-
        (∫ y, pekarFieldSquareValue y ∂fieldDensityMeasure StrongCoupling.Pekar.centeredField)| := by
      rw [integral_pekarFieldSquareValue_reference]
    _ ≤ |(∫ y, pekarFieldSquareValue y ∂translatedProbabilityMeasure q ν)-(∫ y, pekarFieldSquareValue y ∂ν)|+
        |(∫ y, pekarFieldSquareValue y ∂ν)-(∫ y, pekarFieldSquareValue y ∂fieldDensityMeasure StrongCoupling.Pekar.centeredField)| :=
      abs_sub_le _ _ _
    _ ≤ (L:ℝ)*ν.real Set.univ*‖q‖+((A:ℝ)+(L:ℝ)+1)*boundedLipschitzDistance ν (fieldDensityMeasure StrongCoupling.Pekar.centeredField) :=
      add_le_add hshift htest
    _ = _ := by ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem finiteMeasure_mass_le_of_reference_BL (C δ : ℝ) (hC : 0 ≤ C) (hδ : δ ≤ 1)
    (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
    (hclose : boundedLipschitzDistance ν (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ≤ C*δ) :
    ν.real Set.univ ≤ ‖StrongCoupling.Pekar.centeredField‖^2+C := by
  have hm := (abs_le.mp (boundedLipschitzDistance_mass_finite ν (fieldDensityMeasure StrongCoupling.Pekar.centeredField))).2
  rw [fieldDensityMeasure_mass] at hm
  have hscale : C*δ ≤ C := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hδ hC
  linarith only [hm,hclose,hscale]

theorem centeredMeasure_uniform_score_expansion (C : ℝ) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
      (δ : ℝ) (q : Spatial.EuclideanSpace3), δ ≤ 1 →
      boundedLipschitzDistance ν (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ≤ C*δ →
      centerScoreMap ν 0=0 →
      ‖centerScoreMap (translatedProbabilityMeasure q ν) 0-centerResponseOperator ν 0 q‖ ≤ K*‖q‖^2 := by
  obtain ⟨B,hB,hbound⟩ := centeredMeasure_score_translation_quadratic
  let M : ℝ := ‖StrongCoupling.Pekar.centeredField‖^2+C
  have hM : 0 ≤ M := add_nonneg (sq_nonneg _) hC
  refine ⟨B*M+1,by positivity,?_⟩
  intro ν hν δ q hδ hclose hzero
  let := hν
  have hm := finiteMeasure_mass_le_of_reference_BL C δ hC hδ ν hclose
  have ht := hbound ν q hzero
  have hs : B*ν.real Set.univ ≤ B*M := mul_le_mul_of_nonneg_left hm hB
  have hq := sq_nonneg ‖q‖
  nlinarith only [ht,mul_le_mul_of_nonneg_right hs hq,hq]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem centeredMeasure_uniform_overlap_expansion (C : ℝ) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
      (δ : ℝ) (q : Spatial.EuclideanSpace3), 0 ≤ δ → δ ≤ 1 →
      boundedLipschitzDistance ν (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ≤ C*δ →
      |(∫ y, pekarFieldSquareValue y ∂translatedProbabilityMeasure q ν)-
        (∫ y, (pekarFieldConvolutionRepresentative y)^4 ∂volume)| ≤ K*(δ+‖q‖) := by
  obtain ⟨D,L,hD,hL,hbound⟩ := centeredMeasure_overlap_perturbation_constants
  let M : ℝ := ‖StrongCoupling.Pekar.centeredField‖^2+C
  have hM : 0 ≤ M := add_nonneg (sq_nonneg _) hC
  let K : ℝ := D*C+L*M+1
  have hK : 0 < K := by dsimp only [K]; positivity
  have hKD : D*C ≤ K := by
    have hLM := mul_nonneg hL hM
    dsimp only [K]
    linarith only [hLM]
  have hKL : L*M ≤ K := by
    have hDC := mul_nonneg hD.le hC
    dsimp only [K]
    linarith only [hDC]
  refine ⟨K,hK,?_⟩
  intro ν hν δ q hδ hδone hclose
  let := hν
  have hm := finiteMeasure_mass_le_of_reference_BL C δ hC hδone ν hclose
  have ht := hbound ν q
  have hfirst := mul_le_mul_of_nonneg_left hclose hD.le
  have hsecond := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hL) (norm_nonneg q)
  calc
    _ ≤ D*boundedLipschitzDistance ν (fieldDensityMeasure StrongCoupling.Pekar.centeredField)+L*ν.real Set.univ*‖q‖ := ht
    _ ≤ D*(C*δ)+L*M*‖q‖ := add_le_add hfirst hsecond
    _ = (D*C)*δ+(L*M)*‖q‖ := by ring
    _ ≤ K*δ+K*‖q‖ := add_le_add (mul_le_mul_of_nonneg_right hKD hδ)
      (mul_le_mul_of_nonneg_right hKL (norm_nonneg q))
    _ = K*(δ+‖q‖) := by ring

end Spatial.Analysis

end
end

section

noncomputable section
open scoped ContDiff BigOperators
namespace Spatial.Analysis

private theorem vector_pair_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Spatial.EuclideanSpace3 → F) (hf : ContDiff ℝ ∞ f) (j k : Fin 3)
    (x : Spatial.EuclideanSpace3) :
    StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j,k] f x=fderiv ℝ (fderiv ℝ f) x (momentumAxis j) (momentumAxis k) := by
  let L := ContinuousLinearMap.apply ℝ F (momentumAxis k)
  have h := congrFun (coordinateWordDerivative_clm L (fderiv ℝ f) (hf.fderiv_right (by simp)) [j]) x
  convert h using 1 <;> rfl

theorem pekarTranslationScoreVector_second_entry (y : Spatial.EuclideanSpace3) (i j k : Fin 3) :
    fderiv ℝ (fderiv ℝ pekarTranslationScoreVector) y (momentumAxis j) (momentumAxis k) i=
      StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j,k] (pekarTranslationScore i) y := by
  let E : Spatial.EuclideanSpace3 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i
  have hE (v : Spatial.EuclideanSpace3) : E v=v i := by simp only [E,PiLp.proj_apply]
  have he : (fun x => E (pekarTranslationScoreVector x))=pekarTranslationScore i := by
    funext x
    rw [hE,pekarTranslationScoreVector_apply]
  have h := congrFun (coordinateWordDerivative_clm E pekarTranslationScoreVector pekarTranslationScoreVector_contDiff [j,k]) y
  rw [he,vector_pair_fderiv _ pekarTranslationScoreVector_contDiff,hE] at h
  exact h.symm

theorem exists_pekarTranslationScoreVector_second_fderiv_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : Spatial.EuclideanSpace3,
      ‖fderiv ℝ (fderiv ℝ pekarTranslationScoreVector) y‖ ≤ B := by
  choose B hB hb using (fun i j k : Fin 3 => pekarTranslationScore_word_bounded i [j,k] (by simp))
  refine ⟨∑ j : Fin 3, ∑ k : Fin 3, ∑ i : Fin 3, B i j k,
    Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun i _ => hB i j k))),?_⟩
  intro y
  apply (spatialAxis_clm_norm_le_sum (fderiv ℝ (fderiv ℝ pekarTranslationScoreVector) y)).trans
  apply Finset.sum_le_sum
  intro j _
  apply (spatialAxis_clm_norm_le_sum (fderiv ℝ (fderiv ℝ pekarTranslationScoreVector) y (momentumAxis j))).trans
  apply Finset.sum_le_sum
  intro k _
  apply (spatial_norm_le_sum_abs _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [pekarTranslationScoreVector_second_entry]
  exact hb i j k y

/-- The actual supremum norm of the second Frechet derivative of the fixed
source score vector; boundedness is proved from the existing word estimates. -/
def pekarScoreHessianNorm : ℝ :=
  ⨆ y : Spatial.EuclideanSpace3, ‖fderiv ℝ (fderiv ℝ pekarTranslationScoreVector) y‖

private theorem pekarScoreHessian_range_bddAbove :
    BddAbove (Set.range (fun y : Spatial.EuclideanSpace3 => ‖fderiv ℝ (fderiv ℝ pekarTranslationScoreVector) y‖)) := by
  obtain ⟨B,_,hb⟩ := exists_pekarTranslationScoreVector_second_fderiv_bound
  exact ⟨B,fun _ ⟨y,hy⟩ => hy ▸ hb y⟩

theorem pekarScoreHessianNorm_bound (y : Spatial.EuclideanSpace3) :
    ‖fderiv ℝ (fderiv ℝ pekarTranslationScoreVector) y‖ ≤ pekarScoreHessianNorm :=
  le_ciSup pekarScoreHessian_range_bddAbove y

theorem pekarScoreHessianNorm_nonneg : 0 ≤ pekarScoreHessianNorm := by
  have h : 0 ≤ ‖fderiv ℝ (fderiv ℝ pekarTranslationScoreVector) 0‖ :=
    norm_nonneg (fderiv ℝ (fderiv ℝ pekarTranslationScoreVector) 0)
  exact h.trans (pekarScoreHessianNorm_bound 0)

end Spatial.Analysis

end
end
