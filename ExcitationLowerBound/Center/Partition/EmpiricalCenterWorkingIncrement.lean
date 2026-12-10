import ExcitationLowerBound.Center.Geometry.CenterFixedPointMap
import ExcitationLowerBound.Center.Geometry.PekarScoreShiftDerivative
import ExcitationLowerBound.Center.Measure.CollectiveCenterInsertionAlgebra
import ExcitationLowerBound.Center.Measure.CollectiveCenterWorkingRadius
import ExcitationLowerBound.Center.Partition.LpTranslationDifferences
import ExcitationLowerBound.Tube.Partition.FiberConfigurationLaw
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Classical.Hessian.Covariance
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.SmoothTestDensity

/-!
# Empirical Center Working Increment
-/

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis

theorem centerPartitionProfileDifference_ae (L : ℝ) (hL : 0 < L) (b b' : Spatial.EuclideanSpace3) :
    (StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-b) (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (electronLocalizationTest.dilate L hL))-
      StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-b') (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (electronLocalizationTest.dilate L hL))) =ᵐ[volume]
      fun x : Spatial.EuclideanSpace3 =>
        ((electronLocalizationCoefficient L (-x) b-electronLocalizationCoefficient L (-x) b'):ℂ) := by
  let V := StrongCoupling.Analysis.Sobolev.Test.toLp 2 (electronLocalizationTest.dilate L hL)
  have ha := (measurePreserving_sub_right (volume : Measure Spatial.EuclideanSpace3) (-b)).quasiMeasurePreserving.ae
    (centerPartitionProfileL2_ae L hL)
  have hb := (measurePreserving_sub_right (volume : Measure Spatial.EuclideanSpace3) (-b')).quasiMeasurePreserving.ae
    (centerPartitionProfileL2_ae L hL)
  filter_upwards [Lp.coeFn_sub (StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-b) V) (StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-b') V),
    StrongCoupling.Analysis.Sobolev.lpTranslation_ae 2 (-b) V,StrongCoupling.Analysis.Sobolev.lpTranslation_ae 2 (-b') V,ha,hb] with x hsub h₁ h₂ h₃ h₄
  change (StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-b) V-StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-b') V) x = _
  rw [hsub]
  change (StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-b) V) x-(StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-b') V) x = _
  rw [h₁,h₂,h₃,h₄]
  simp only [electronLocalizationCoefficient,sub_zero,sub_neg_eq_add,add_comm]

theorem centerPartitionProfileDifference_integral (L : ℝ) (hL : 0 < L) (b b' : Spatial.EuclideanSpace3) :
    (∫ q : Spatial.EuclideanSpace3,
      (electronLocalizationCoefficient L q b-electronLocalizationCoefficient L q b')^2) =
    ‖StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-b) (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (electronLocalizationTest.dilate L hL))-
      StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-b') (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (electronLocalizationTest.dilate L hL))‖^2 := by
  rw [l2_norm_sq (𝕜 := ℂ)]
  have he : (∫ x : Spatial.EuclideanSpace3,
      (electronLocalizationCoefficient L (-x) b-electronLocalizationCoefficient L (-x) b')^2) =
      ∫ q : Spatial.EuclideanSpace3,
        (electronLocalizationCoefficient L q b-electronLocalizationCoefficient L q b')^2 :=
    (Measure.measurePreserving_neg (volume : Measure Spatial.EuclideanSpace3)).integral_comp
      (Homeomorph.neg Spatial.EuclideanSpace3).measurableEmbedding
      (fun q : Spatial.EuclideanSpace3 =>
        (electronLocalizationCoefficient L q b-electronLocalizationCoefficient L q b')^2)
  rw [←he]
  apply integral_congr_ae
  filter_upwards [centerPartitionProfileDifference_ae L hL b b'] with x hx
  rw [hx,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis

def centerPartitionOverlapDefect (L : ℝ) (b b' : Spatial.EuclideanSpace3) : ℝ :=
  (1/2)*(∫ q : Spatial.EuclideanSpace3,
    (electronLocalizationCoefficient L q b-electronLocalizationCoefficient L q b')^2)

theorem centerPartitionOverlapDefect_nonneg (L : ℝ) (b b' : Spatial.EuclideanSpace3) :
    0 ≤ centerPartitionOverlapDefect L b b' :=
  mul_nonneg (by norm_num) (integral_nonneg (fun _ => sq_nonneg _))

theorem centerPartitionOverlapDefect_continuous (L : ℝ) (hL : 0 < L) :
    Continuous (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 => centerPartitionOverlapDefect L p.1 p.2) := by
  let V := StrongCoupling.Analysis.Sobolev.Test.toLp 2 (electronLocalizationTest.dilate L hL)
  have hT := StrongCoupling.Analysis.Sobolev.continuous_lpTranslation_orbit 2 (by norm_num) V
  have hc : Continuous (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      (1/2:ℝ)*‖StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-p.1) V-StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-p.2) V‖^2) :=
    continuous_const.mul (((hT.comp continuous_fst.neg).sub (hT.comp continuous_snd.neg)).norm.pow 2)
  have he : (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 => centerPartitionOverlapDefect L p.1 p.2) =
      (fun p => (1/2:ℝ)*‖StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-p.1) V-StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-p.2) V‖^2) := by
    funext p
    exact congrArg (fun x : ℝ => (1/2)*x) (centerPartitionProfileDifference_integral L hL p.1 p.2)
  rw [he]
  exact hc

theorem exists_centerPartitionOverlapDefect_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℝ) (hL : 0 < L) (b b' : Spatial.EuclideanSpace3),
      centerPartitionOverlapDefect L b b' ≤ C*L⁻¹^2*‖b-b'‖^2 := by
  let K : ℝ := ∑ j : Fin 3, ‖StrongCoupling.Analysis.Sobolev.Test.toLp 2
    (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j electronLocalizationTest)‖
  have hK : 0 ≤ K := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  refine ⟨K^2+1,by positivity,?_⟩
  intro L hL b b'
  let V := StrongCoupling.Analysis.Sobolev.Test.toLp 2 (electronLocalizationTest.dilate L hL)
  have hn : ‖StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-b) V-StrongCoupling.Analysis.Sobolev.lpTranslation 2 (-b') V‖ ≤ (L⁻¹*K)*‖b-b'‖ := by
    rw [lpTranslation_norm_sub_eq]
    have hb := centerPartitionProfileL2_translation_bound L hL (-b-(-b'))
    have he : -b-(-b')=-(b-b') := by abel
    simpa only [he,norm_neg] using hb
  have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (inv_nonneg.mpr hL.le) hK) (norm_nonneg (b-b')))).mpr hn
  have ht := mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 1/2)
  unfold centerPartitionOverlapDefect
  rw [centerPartitionProfileDifference_integral L hL b b']
  have hpos : 0 ≤ L⁻¹^2*‖b-b'‖^2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  nlinarith only [ht,hpos,mul_nonneg (sq_nonneg K) hpos]

end Spatial.Analysis

end
end

section

noncomputable section
open scoped BigOperators
namespace Spatial.Analysis

theorem exists_pekarTranslationScoreVector_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖pekarTranslationScoreVector y‖ ≤ C := by
  choose C hC hb using fun i : Fin 3 => pekarTranslationScore_word_bounded i [] (by simp)
  refine ⟨∑ i : Fin 3, C i,Finset.sum_nonneg (fun i _ => hC i),?_⟩
  intro y
  have hs := spatial_norm_le_sum_abs (pekarTranslationScoreVector y)
  refine hs.trans (Finset.sum_le_sum (fun i _ => ?_))
  convert hb i y using 1; rfl

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis

theorem exists_collectiveCenter_working_increment_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
      (t : ℝ≥0) (y : Spatial.EuclideanSpace3),
      boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν < collectiveCenterWorkingRadius/4 →
      (t:ℝ) < collectiveCenterWorkingRadius/4 →
      ‖collectiveCenter (ν+t • Measure.dirac y)-collectiveCenter ν‖ ≤ C*(t:ℝ) := by
  obtain ⟨B,hB,hscore⟩ := exists_pekarTranslationScoreVector_bound
  let C : ℝ := 2*B+collectiveCenterGeometryConstant*(collectiveCenterWorkingRadius/4)+1
  have hC : 0 < C := by
    dsimp only [C]
    have hg := collectiveCenterGeometryConstant_pos
    have hr := collectiveCenterWorkingRadius_pos
    positivity
  refine ⟨C,hC,?_⟩
  intro ν hν t y hd ht
  let := hν
  have hdN : boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν < collectiveCenterNeumannRadius := by
    have hr := collectiveCenterWorkingRadius_pos
    have hle := collectiveCenterWorkingRadius_le_neumann
    linarith only [hd,hr,hle]
  have hInv : ‖collectiveCenterResponseInverse ν‖ ≤ 2 :=
    responseNeumannInverse_norm _ (collectiveCenterNeumannRadius_spec.2.2 ν hdN)
  have hA : ‖collectiveCenterResponseInverse ν (pekarTranslationScoreVector (y-collectiveCenter ν))‖ ≤ 2*B :=
    ((collectiveCenterResponseInverse ν).le_opNorm _).trans
      (mul_le_mul hInv (hscore _) (norm_nonneg _) (by norm_num))
  have hlinear : ‖(t:ℝ) • collectiveCenterResponseInverse ν (pekarTranslationScoreVector (y-collectiveCenter ν))‖ ≤
      (t:ℝ)*(2*B) := by
    rw [norm_smul,Real.norm_of_nonneg t.coe_nonneg]
    exact mul_le_mul_of_nonneg_left hA t.coe_nonneg
  have hR := collectiveCenter_working_insertion ν t y hd ht
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (collectiveCenter (ν+t • Measure.dirac y)-collectiveCenter ν)
    ((t:ℝ) • collectiveCenterResponseInverse ν (pekarTranslationScoreVector (y-collectiveCenter ν))) 0
  simp only [sub_zero] at htri
  have hquad : (t:ℝ)^2 ≤ (collectiveCenterWorkingRadius/4)*(t:ℝ) := by
    nlinarith only [mul_le_mul_of_nonneg_right ht.le t.coe_nonneg]
  have hscaled := mul_le_mul_of_nonneg_left hquad collectiveCenterGeometryConstant_pos.le
  dsimp only [C]
  nlinarith only [htri,hlinear,hR,hscaled,t.coe_nonneg]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators
namespace Spatial.Analysis
open Spatial.Bosons

theorem centerResponseOperator_empirical {n : ℕ} (c : ℝ≥0)
    (Y : Coordinates n) (q : Spatial.EuclideanSpace3) :
    centerResponseOperator (empiricalConfigurationMeasure c Y) q =
      (c:ℝ) • ∑ i, fderiv ℝ pekarTranslationScoreVector (Y i-q) := by
  unfold centerResponseOperator empiricalConfigurationMeasure
  rw [integral_smul_nnreal_measure,
    integral_finsetSum_measure (fun i _ => integrable_dirac (by simp))]
  simp only [integral_dirac]
  rfl

def empiricalCenterResponseRaw (n : ℕ) (c : ℝ≥0) (δ : ℝ) (Y : Coordinates n) :
    Spatial.EuclideanSpace3 →L[ℝ] Spatial.EuclideanSpace3 :=
  centerResponseOperator (empiricalConfigurationMeasure c Y) (empiricalCollectiveCenter n c δ Y)

theorem measurable_empiricalCenterResponseRaw (n : ℕ) (c : ℝ≥0) (δ : ℝ)
    (hδ : 0 < δ) (hδε : δ ≤ collectiveCenterTubeRadius) :
    Measurable (empiricalCenterResponseRaw n c δ) := by
  have hB := measurable_empiricalCollectiveCenter n c δ hδ hδε
  have hD : Continuous (fderiv ℝ pekarTranslationScoreVector) :=
    pekarTranslationScoreVector_contDiff.continuous_fderiv (by simp)
  have hs : Measurable (fun Y : Coordinates n => ∑ i : Fin n,
      fderiv ℝ pekarTranslationScoreVector (Y i-empiricalCollectiveCenter n c δ Y)) := by
    apply Finset.measurable_sum
    intro i _
    exact hD.measurable.comp ((measurable_pi_apply i).sub hB)
  have he : empiricalCenterResponseRaw n c δ = fun Y : Coordinates n =>
      (c:ℝ) • ∑ i : Fin n, fderiv ℝ pekarTranslationScoreVector (Y i-empiricalCollectiveCenter n c δ Y) := by
    funext Y
    exact centerResponseOperator_empirical c Y _
  rw [he]
  convert hs.const_smul (c:ℝ) using 1

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped NNReal Topology
namespace Spatial.Analysis
open Spatial.Bosons

def empiricalCenterInverse (n : ℕ) (c : ℝ≥0) (δ : ℝ) : Coordinates n → ResponseOperator := by
  classical
  exact fun Y => if Y ∈ empiricalCenterTube n c δ then
    collectiveCenterResponseInverse (empiricalConfigurationMeasure c Y) else 0

def empiricalCenterInverseApprox (n : ℕ) (c : ℝ≥0) (δ : ℝ) (k : ℕ) :
    Coordinates n → ResponseOperator := by
  classical
  exact fun Y => if Y ∈ empiricalCenterTube n c δ then
    responseNeumannPartial (empiricalCenterResponseRaw n c δ Y) k else 0

theorem empiricalCenterResponseRaw_eq {n : ℕ} (c : ℝ≥0) (δ : ℝ) (Y : Coordinates n)
    (hY : Y ∈ empiricalCenterTube n c δ) :
    empiricalCenterResponseRaw n c δ Y=collectiveCenterResponse (empiricalConfigurationMeasure c Y) := by
  classical
  unfold empiricalCenterResponseRaw
  simp only [empiricalCollectiveCenter,ite_eq_left hY]
  rfl

theorem measurable_empiricalCenterInverseApprox (n : ℕ) (c : ℝ≥0) (δ : ℝ)
    (hδ : 0 < δ) (hδr : δ ≤ collectiveCenterNeumannRadius) (k : ℕ) :
    Measurable (empiricalCenterInverseApprox n c δ k) := by
  classical
  have hA := measurable_empiricalCenterResponseRaw n c δ hδ
    (hδr.trans collectiveCenterNeumannRadius_spec.2.1)
  exact ((continuous_responseNeumannPartial k).measurable.comp hA).piecewise
    (isOpen_empiricalCenterTube n c δ).measurableSet measurable_const

theorem empiricalCenterInverseApprox_tendsto (n : ℕ) (c : ℝ≥0) (δ : ℝ)
    (hδ : 0 < δ) (hδr : δ ≤ collectiveCenterNeumannRadius) (Y : Coordinates n) :
    Tendsto (fun k => empiricalCenterInverseApprox n c δ k Y) atTop
      (𝓝 (empiricalCenterInverse n c δ Y)) := by
  classical
  by_cases hY : Y ∈ empiricalCenterTube n c δ
  · have hA := collectiveCenterNeumannRadius_spec.2.2 (empiricalConfigurationMeasure c Y) (hY.trans_le hδr)
    simp only [empiricalCenterInverseApprox,empiricalCenterInverse,ite_eq_left hY,empiricalCenterResponseRaw_eq c δ Y hY]
    exact responseNeumannPartial_tendsto _ hA
  · simp only [empiricalCenterInverseApprox,empiricalCenterInverse,ite_eq_right hY]
    exact tendsto_const_nhds

theorem measurable_empiricalCenterInverse (n : ℕ) (c : ℝ≥0) (δ : ℝ)
    (hδ : 0 < δ) (hδr : δ ≤ collectiveCenterNeumannRadius) :
    Measurable (empiricalCenterInverse n c δ) :=
  measurable_of_pointwise_tendsto (measurable_empiricalCenterInverseApprox n c δ hδ hδr)
    (empiricalCenterInverseApprox_tendsto n c δ hδ hδr)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis
open Spatial.Bosons

def centerPairTube (n : ℕ) (c : ℝ≥0) (δ : ℝ) : Set (Coordinates n × Spatial.EuclideanSpace3) :=
  {p | p.1 ∈ empiricalCenterTube n c (δ/4)}

def centerOverlapWeight (n : ℕ) (α δ : ℝ) : Coordinates n × Spatial.EuclideanSpace3 → ℝ := by
  classical
  let c := Real.toNNReal ((α^2)⁻¹)
  exact fun p => if p ∈ centerPairTube n c δ then
    1-Real.exp (-(StrongCoupling.Pekar.fieldTranslationGramConstant*α^2/2)*‖empiricalCenterIncrement n c δ p‖^2) else 0

def centerScoreWeight (n : ℕ) (α δ : ℝ) : Coordinates n × Spatial.EuclideanSpace3 → ℝ := by
  classical
  let c := Real.toNNReal ((α^2)⁻¹)
  exact fun p => if p ∈ centerPairTube n c δ then
    ‖empiricalCenterInverse n c δ p.1
      (pekarTranslationScoreVector (p.2-empiricalCollectiveCenter n c δ p.1))‖^2 else 0

def centerPairRemainder (n : ℕ) (α δ : ℝ) (p : Coordinates n × Spatial.EuclideanSpace3) : ℝ :=
  centerOverlapWeight n α δ p-StrongCoupling.Pekar.fieldTranslationGramConstant/(2*α^2)*centerScoreWeight n α δ p

theorem measurableSet_centerPairTube (n : ℕ) (c : ℝ≥0) (δ : ℝ) :
    MeasurableSet (centerPairTube n c δ) :=
  (isOpen_empiricalCenterTube n c (δ/4)).measurableSet.preimage measurable_fst

theorem measurable_centerOverlapWeight (n : ℕ) (α δ : ℝ)
    (hδ : 0 < δ) (hδε : δ ≤ collectiveCenterTubeRadius) :
    Measurable (centerOverlapWeight n α δ) := by
  classical
  let c := Real.toNNReal ((α^2)⁻¹)
  have hB := measurable_empiricalCenterIncrement n c δ hδ hδε
  have he : Measurable (fun p =>
      1-Real.exp (-(StrongCoupling.Pekar.fieldTranslationGramConstant*α^2/2)*‖empiricalCenterIncrement n c δ p‖^2)) :=
    measurable_const.sub (Real.continuous_exp.measurable.comp
      (measurable_const.mul (hB.norm.pow_const 2)))
  exact he.piecewise (measurableSet_centerPairTube n c δ) measurable_const

theorem measurable_centerScoreWeight (n : ℕ) (α δ : ℝ)
    (hδ : 0 < δ) (hδr : δ ≤ collectiveCenterNeumannRadius) :
    Measurable (centerScoreWeight n α δ) := by
  classical
  let c := Real.toNNReal ((α^2)⁻¹)
  have hδε := hδr.trans collectiveCenterNeumannRadius_spec.2.1
  have hB : Measurable (fun p : Coordinates n × Spatial.EuclideanSpace3 => empiricalCollectiveCenter n c δ p.1) :=
    (measurable_empiricalCollectiveCenter n c δ hδ hδε).comp measurable_fst
  have hI : Measurable (fun p : Coordinates n × Spatial.EuclideanSpace3 => empiricalCenterInverse n c δ p.1) :=
    (measurable_empiricalCenterInverse n c δ hδ hδr).comp measurable_fst
  have hf : Measurable (fun p : Coordinates n × Spatial.EuclideanSpace3 =>
      pekarTranslationScoreVector (p.2-empiricalCollectiveCenter n c δ p.1)) :=
    pekarTranslationScoreVector_contDiff.continuous.measurable.comp (measurable_snd.sub hB)
  have ha : Measurable (fun p : Coordinates n × Spatial.EuclideanSpace3 =>
      empiricalCenterInverse n c δ p.1 (pekarTranslationScoreVector (p.2-empiricalCollectiveCenter n c δ p.1))) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Spatial.EuclideanSpace3)
      (F := Spatial.EuclideanSpace3)).continuous.measurable.comp (hI.prodMk hf)
  exact (ha.norm.pow_const 2).piecewise (measurableSet_centerPairTube n c δ) measurable_const

theorem measurable_centerPairRemainder (n : ℕ) (α δ : ℝ)
    (hδ : 0 < δ) (hδr : δ ≤ collectiveCenterNeumannRadius) :
    Measurable (centerPairRemainder n α δ) :=
  (measurable_centerOverlapWeight n α δ hδ (hδr.trans collectiveCenterNeumannRadius_spec.2.1)).sub
    ((measurable_centerScoreWeight n α δ hδ hδr).const_mul _)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis
open Spatial.Bosons

theorem exists_empiricalCenter_working_increment_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (n : ℕ) (Y : Coordinates n) (y : Spatial.EuclideanSpace3),
      Y ∈ empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) (collectiveCenterWorkingRadius/4) →
      α⁻¹^2 < collectiveCenterWorkingRadius/4 →
      ‖collectiveCenter (scaledEmpiricalConfigurationMeasure α (empiricalInsertCoordinates n (Y,y)))-
        collectiveCenter (scaledEmpiricalConfigurationMeasure α Y)‖ ≤ C*α⁻¹^2 := by
  obtain ⟨C,hC,hbound⟩ := exists_collectiveCenter_working_increment_bound
  refine ⟨C,hC,?_⟩
  intro α n Y y hY ht
  let c := Real.toNNReal ((α^2)⁻¹)
  have hc : (c:ℝ)=α⁻¹^2 := by
    dsimp only [c]
    rw [Real.coe_toNNReal',max_eq_left (inv_nonneg.mpr (sq_nonneg α)),inv_pow]
  have hb := hbound (empiricalConfigurationMeasure c Y) c y hY (by rw [hc]; exact ht)
  change ‖collectiveCenter (empiricalConfigurationMeasure c (empiricalInsertCoordinates n (Y,y)))-
    collectiveCenter (empiricalConfigurationMeasure c Y)‖ ≤ C*α⁻¹^2
  rw [empiricalConfigurationMeasure_insert]
  simpa only [hc] using hb

end Spatial.Analysis

end
end
