import ExcitationLowerBound.Center.Geometry.CenterFixedPointMap
import ExcitationLowerBound.Center.Geometry.CenterScoreMap
import ExcitationLowerBound.Center.Geometry.CollectiveCenterCovariance
import ExcitationLowerBound.Center.Geometry.PekarScoreShiftDerivative
import ExcitationLowerBound.Center.Measure.EmpiricalCenterScoreMap
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.MatrixNeumannInverse
import StrongCoupling.Spatial.Probability.FiniteCutoffExtraction

/-!
# Collective Center Insertion Algebra
-/

section

noncomputable section
open MeasureTheory Filter
open scoped NNReal Topology
namespace Spatial.Analysis
open Spatial.Bosons

def empiricalCenterRawIterate (n : ℕ) (c : ℝ≥0) (δ : ℝ) (k : ℕ) (Y : Coordinates n) :
    Spatial.EuclideanSpace3 :=
  (centerFixedPointMap (empiricalConfigurationMeasure c Y))^[k] (empiricalCenterInitial n c δ Y)

def empiricalCenterIterate (n : ℕ) (c : ℝ≥0) (δ : ℝ) (k : ℕ) : Coordinates n → Spatial.EuclideanSpace3 := by
  classical
  exact fun Y => if Y ∈ empiricalCenterTube n c δ then empiricalCenterRawIterate n c δ k Y else 0

def empiricalCollectiveCenter (n : ℕ) (c : ℝ≥0) (δ : ℝ) : Coordinates n → Spatial.EuclideanSpace3 := by
  classical
  exact fun Y => if Y ∈ empiricalCenterTube n c δ then collectiveCenter (empiricalConfigurationMeasure c Y) else 0

theorem empiricalCenterIterate_outside (n : ℕ) (c : ℝ≥0) (δ : ℝ) (k : ℕ)
    (Y : Coordinates n) (hY : Y ∉ empiricalCenterTube n c δ) :
    empiricalCenterIterate n c δ k Y=0 := by
  classical
  simp only [empiricalCenterIterate,ite_eq_right hY]

theorem empiricalCollectiveCenter_outside (n : ℕ) (c : ℝ≥0) (δ : ℝ)
    (Y : Coordinates n) (hY : Y ∉ empiricalCenterTube n c δ) :
    empiricalCollectiveCenter n c δ Y=0 := by
  classical
  simp only [empiricalCollectiveCenter,ite_eq_right hY]

theorem empiricalCenterIterate_zero (n : ℕ) (c : ℝ≥0) (δ : ℝ) (Y : Coordinates n) :
    empiricalCenterIterate n c δ 0 Y=empiricalCenterInitial n c δ Y := by
  classical
  by_cases hY : Y ∈ empiricalCenterTube n c δ
  · simp only [empiricalCenterIterate,ite_eq_left hY]
    rfl
  · rw [empiricalCenterIterate_outside n c δ 0 Y hY,empiricalCenterInitial_outside c δ Y hY]

theorem measurable_empiricalCenterRawIterate (n : ℕ) (c : ℝ≥0) (δ : ℝ) (k : ℕ) :
    Measurable (empiricalCenterRawIterate n c δ k) := by
  induction k with
  | zero => exact measurable_empiricalCenterInitial n c δ
  | succ k ih =>
    have he : empiricalCenterRawIterate n c δ (k+1) = fun Y =>
        empiricalCenterRawIterate n c δ k Y+
          centerScoreMap (empiricalConfigurationMeasure c Y) (empiricalCenterRawIterate n c δ k Y) := by
      funext Y
      unfold empiricalCenterRawIterate
      rw [Function.iterate_succ_apply']
      rfl
    rw [he]
    exact ih.add (measurable_empiricalCenterScoreMap c _ ih)

theorem measurable_empiricalCenterIterate (n : ℕ) (c : ℝ≥0) (δ : ℝ) (k : ℕ) :
    Measurable (empiricalCenterIterate n c δ k) := by
  classical
  exact (measurable_empiricalCenterRawIterate n c δ k).piecewise
    (isOpen_empiricalCenterTube n c δ).measurableSet measurable_const

theorem empiricalCenterIterate_tendsto (n : ℕ) (c : ℝ≥0) (δ : ℝ)
    (hδ : 0 < δ) (hδε : δ ≤ collectiveCenterTubeRadius) (Y : Coordinates n) :
    Tendsto (fun k => empiricalCenterIterate n c δ k Y) atTop
      (𝓝 (empiricalCollectiveCenter n c δ Y)) := by
  classical
  by_cases hY : Y ∈ empiricalCenterTube n c δ
  · have hTube : empiricalConfigurationMeasure c Y ∈ collectiveCenterTube :=
      ⟨inferInstance,hY.trans_le hδε⟩
    have hnear := empiricalCenterInitial_near c δ hδ Y hY
    have h := collectiveCenter_iterates_tendsto (empiricalConfigurationMeasure c Y) hTube
      (empiricalCenterInitial n c δ Y) δ hδ hδε hnear
    simpa only [empiricalCenterIterate,empiricalCollectiveCenter,ite_eq_left hY,empiricalCenterRawIterate] using h
  · simp only [empiricalCenterIterate,empiricalCollectiveCenter,ite_eq_right hY]
    exact tendsto_const_nhds

theorem measurable_empiricalCollectiveCenter (n : ℕ) (c : ℝ≥0) (δ : ℝ)
    (hδ : 0 < δ) (hδε : δ ≤ collectiveCenterTubeRadius) :
    Measurable (empiricalCollectiveCenter n c δ) :=
  measurable_of_pointwise_tendsto (measurable_empiricalCenterIterate n c δ)
    (empiricalCenterIterate_tendsto n c δ hδ hδε)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis
open Spatial.Bosons

theorem empiricalConfigurationMeasure_permutation {n : ℕ} (c : ℝ≥0)
    (Y : Coordinates n) (σ : Equiv.Perm (Fin n)) :
    empiricalConfigurationMeasure c (Y ∘ σ)=empiricalConfigurationMeasure c Y := by
  unfold empiricalConfigurationMeasure
  congr 1
  exact Equiv.sum_comp σ (fun i => Measure.dirac (Y i))

theorem empiricalConfigurationMeasure_translation {n : ℕ} (c : ℝ≥0)
    (Y : Coordinates n) (a : Spatial.EuclideanSpace3) :
    empiricalConfigurationMeasure c (fun i => Y i+a)=
      translatedProbabilityMeasure a (empiricalConfigurationMeasure c Y) := by
  have ha : Measurable (fun x : Spatial.EuclideanSpace3 => x+a) :=
    (continuous_id.add continuous_const).measurable
  unfold empiricalConfigurationMeasure translatedProbabilityMeasure
  rw [Measure.map_smul _ ha.aemeasurable,Measure.map_finset_sum' ha.aemeasurable]
  simp only [Measure.map_dirac]

theorem empiricalCenterTube_permutation {n : ℕ} (c : ℝ≥0) (δ : ℝ)
    (Y : Coordinates n) (σ : Equiv.Perm (Fin n)) :
    (Y ∘ σ) ∈ empiricalCenterTube n c δ ↔ Y ∈ empiricalCenterTube n c δ := by
  change boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField)
    (empiricalConfigurationMeasure c (Y ∘ σ)) < δ ↔ _
  rw [empiricalConfigurationMeasure_permutation]
  rfl

theorem empiricalCollectiveCenter_permutation {n : ℕ} (c : ℝ≥0) (δ : ℝ)
    (Y : Coordinates n) (σ : Equiv.Perm (Fin n)) :
    empiricalCollectiveCenter n c δ (Y ∘ σ)=empiricalCollectiveCenter n c δ Y := by
  classical
  have hperm := empiricalCenterTube_permutation c δ Y σ
  by_cases h : Y ∈ empiricalCenterTube n c δ
  · simp only [empiricalCollectiveCenter, ite_eq_left h, ite_eq_left (hperm.mpr h),
      empiricalConfigurationMeasure_permutation]
  · rw [empiricalCollectiveCenter_outside _ _ _ _ (mt hperm.mp h),
      empiricalCollectiveCenter_outside _ _ _ _ h]

theorem empiricalCenterTube_translation {n : ℕ} (c : ℝ≥0) (δ : ℝ)
    (Y : Coordinates n) (a : Spatial.EuclideanSpace3) :
    (fun i => Y i+a) ∈ empiricalCenterTube n c δ ↔ Y ∈ empiricalCenterTube n c δ := by
  change boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField)
    (empiricalConfigurationMeasure c (fun i => Y i+a)) < δ ↔ _
  rw [empiricalConfigurationMeasure_translation,boundedLipschitzOrbitDistance_translate_finite]
  rfl

theorem empiricalCollectiveCenter_translation {n : ℕ} (c : ℝ≥0) (δ : ℝ)
    (hδε : δ ≤ collectiveCenterTubeRadius) (Y : Coordinates n)
    (hY : Y ∈ empiricalCenterTube n c δ) (a : Spatial.EuclideanSpace3) :
    empiricalCollectiveCenter n c δ (fun i => Y i+a)=empiricalCollectiveCenter n c δ Y+a := by
  classical
  have hYa := (empiricalCenterTube_translation c δ Y a).mpr hY
  have hTube : empiricalConfigurationMeasure c Y ∈ collectiveCenterTube :=
    ⟨inferInstance,hY.trans_le hδε⟩
  simp only [empiricalCollectiveCenter,ite_eq_left hY,ite_eq_left hYa,empiricalConfigurationMeasure_translation]
  exact collectiveCenter_translate (empiricalConfigurationMeasure c Y) hTube a

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis

theorem exists_collectiveCenter_local_stability :
    ∃ η C : ℝ, 0 < η ∧ η ≤ collectiveCenterTubeRadius/4 ∧ 0 < C ∧
      ∀ (ν σ : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] [IsFiniteMeasure σ]
        (q₀ : Spatial.EuclideanSpace3),
        boundedLipschitzDistance ν (translatedProbabilityMeasure q₀ (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) < 2*η →
        boundedLipschitzDistance σ (translatedProbabilityMeasure q₀ (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) < 2*η →
        dist (collectiveCenter ν) (collectiveCenter σ) ≤ C*boundedLipschitzDistance ν σ := by
  obtain ⟨C₁,hC₁,hA⟩ := centerResponseOperator_near_reference_constant
  obtain ⟨K,hK,hF⟩ := centerScoreMap_BL_constant
  have hC₀ := collectiveCenter_choice_spec.1
  have hε := collectiveCenter_choice_spec.2.2.1
  let S : ℝ := C₁*(1+2*collectiveCenterConstant)
  have hS : 0 < S := by dsimp only [S]; positivity
  let η : ℝ := min (collectiveCenterTubeRadius/4) (1/(8*S))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηfour : η ≤ collectiveCenterTubeRadius/4 := min_le_left _ _
  have hηε : η ≤ collectiveCenterTubeRadius := by linarith only [hηfour,hε]
  have hηone := hηε.trans collectiveCenter_choice_spec.2.2.2.1
  have hcap : η*(8*S) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 8*S)).mp (min_le_right _ _)
  refine ⟨η,2*K+1,hη,hηfour,by positivity,?_⟩
  intro ν σ hν hσ q₀ hcloseν hcloseσ
  let := hν
  let := hσ
  have hTubeν : ν ∈ collectiveCenterTube := by
    refine ⟨inferInstance,?_⟩
    have h := boundedLipschitzOrbitDistance_le_finite (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν q₀
    linarith only [h,hcloseν,hηfour,hε]
  have hTubeσ : σ ∈ collectiveCenterTube := by
    refine ⟨inferInstance,?_⟩
    have h := boundedLipschitzOrbitDistance_le_finite (fieldDensityMeasure StrongCoupling.Pekar.centeredField) σ q₀
    linarith only [h,hcloseσ,hηfour,hε]
  have hνball := collectiveCenter_near_approximate ν hTubeν q₀ η hη hηε hcloseν
  have hσball := collectiveCenter_near_approximate σ hTubeσ q₀ η hη hηε hcloseσ
  have hquarter (x : Spatial.EuclideanSpace3) (hx : x ∈ Metric.closedBall q₀ (2*collectiveCenterConstant*η)) :
      ‖1-centerResponseOperator ν x‖ ≤ (1/4:ℝ) := by
    rw [norm_sub_rev]
    have h := hA ν q₀ x η hη hηone hcloseν
    have hd : dist x q₀ ≤ 2*collectiveCenterConstant*η := hx
    have hs := mul_le_mul_of_nonneg_left hd hC₁.le
    have hb : ‖centerResponseOperator ν x-1‖ ≤ S*η := by
      dsimp only [S]
      nlinarith only [h,hs]
    nlinarith only [hb,hcap]
  have hLip : LipschitzOnWith (1/4) (centerFixedPointMap ν)
      (Metric.closedBall q₀ (2*collectiveCenterConstant*η)) := by
    apply (convex_closedBall q₀ (2*collectiveCenterConstant*η)).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun x _ => (centerFixedPointMap_hasFDerivAt ν x).hasFDerivWithinAt)
    intro x hx
    exact_mod_cast hquarter x hx
  have hcompare := hLip.dist_le_mul (collectiveCenter ν) hνball (collectiveCenter σ) hσball
  rw [(centerFixedPointMap_fixed_iff ν (collectiveCenter ν)).mpr (collectiveCenter_score_zero ν hTubeν)] at hcompare
  change dist (collectiveCenter ν) (centerFixedPointMap ν (collectiveCenter σ)) ≤
    (1/4:ℝ)*dist (collectiveCenter ν) (collectiveCenter σ) at hcompare
  have hf := hF ν σ (collectiveCenter σ)
  have he : centerFixedPointMap ν (collectiveCenter σ)-collectiveCenter σ =
      centerScoreMap ν (collectiveCenter σ)-centerScoreMap σ (collectiveCenter σ) := by
    rw [collectiveCenter_score_zero σ hTubeσ]
    dsimp only [centerFixedPointMap]
    abel
  have ha : dist (centerFixedPointMap ν (collectiveCenter σ)) (collectiveCenter σ) ≤ K*boundedLipschitzDistance ν σ := by
    rw [dist_eq_norm,he]
    exact hf
  have ht := dist_triangle (collectiveCenter ν) (centerFixedPointMap ν (collectiveCenter σ)) (collectiveCenter σ)
  have hD := boundedLipschitzDistance_nonneg_finite ν σ
  nlinarith only [ht,hcompare,ha,hD,mul_nonneg hK hD]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set
open scoped NNReal
namespace Spatial.Analysis

theorem centerScoreMap_add_atom (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
    (t : ℝ≥0) (y q : Spatial.EuclideanSpace3) :
    centerScoreMap (ν+t • Measure.dirac y) q =
      centerScoreMap ν q+(t:ℝ) • pekarTranslationScoreVector (y-q) := by
  unfold centerScoreMap
  rw [integral_add_measure (integrable_pekarTranslationScoreVector_shift ν q)
    (integrable_pekarTranslationScoreVector_shift (t • Measure.dirac y) q),
    integral_smul_nnreal_measure,integral_dirac]
  rfl

theorem boundedLipschitzDistance_add_atom (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
    (t : ℝ≥0) (y : Spatial.EuclideanSpace3) :
    boundedLipschitzDistance ν (ν+t • Measure.dirac y) ≤ (t:ℝ) := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨f,rfl⟩
  change |(∫ x, f x ∂ν)-(∫ x, f x ∂(ν+t • Measure.dirac y))| ≤ (t:ℝ)
  rw [integral_add_measure (f.integrable_finite ν) (f.integrable_finite (t • Measure.dirac y)),
    integral_smul_nnreal_measure,integral_dirac]
  simp only [NNReal.smul_def,smul_eq_mul]
  have he : (∫ x, f x ∂ν)-((∫ x, f x ∂ν)+(t:ℝ)*f y)=-(t:ℝ)*f y := by ring
  rw [he,abs_mul,abs_neg,abs_of_nonneg t.coe_nonneg]
  exact (mul_le_mul_of_nonneg_left (f.abs_le_one y) t.coe_nonneg).trans_eq (mul_one _)

theorem boundedLipschitzOrbitDistance_add_atom (ref ν : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ref] [IsFiniteMeasure ν] (t : ℝ≥0) (y : Spatial.EuclideanSpace3) :
    boundedLipschitzOrbitDistance ref (ν+t • Measure.dirac y) ≤ boundedLipschitzOrbitDistance ref ν+(t:ℝ) := by
  have h := (abs_le.mp (boundedLipschitzOrbitDistance_lipschitz_finite ref (ν+t • Measure.dirac y) ν)).2
  rw [boundedLipschitzDistance_symm (ν+t • Measure.dirac y) ν] at h
  have hb := boundedLipschitzDistance_add_atom ν t y
  linarith only [h,hb]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis

theorem exists_collectiveCenter_coarse_insertion :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ collectiveCenterTubeRadius/4 ∧ 0 < C ∧
      ∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] (t : ℝ≥0) (y : Spatial.EuclideanSpace3),
        boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν < ε/4 → (t:ℝ) < ε/4 →
        ν ∈ collectiveCenterTube ∧ ν+t • Measure.dirac y ∈ collectiveCenterTube ∧
        ‖collectiveCenter (ν+t • Measure.dirac y)-collectiveCenter ν‖ ≤ C*(t:ℝ) := by
  obtain ⟨ε,C,hε,hεfour,hC,hLip⟩ := exists_collectiveCenter_local_stability
  have hTubeRadius := collectiveCenter_choice_spec.2.2.1
  refine ⟨ε,C,hε,hεfour,hC,?_⟩
  intro ν hν t y horbit ht
  let := hν
  let σ := ν+t • Measure.dirac y
  have hD := boundedLipschitzDistance_add_atom ν t y
  have hOrbitσ := boundedLipschitzOrbitDistance_add_atom (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν t y
  have hTubeν : ν ∈ collectiveCenterTube := by
    refine ⟨inferInstance,?_⟩
    linarith only [horbit,hεfour,hTubeRadius]
  have hTubeσ : σ ∈ collectiveCenterTube := by
    refine ⟨inferInstance,?_⟩
    change boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField) (ν+t • Measure.dirac y) < collectiveCenterTubeRadius
    linarith only [hOrbitσ,horbit,ht,hεfour,hTubeRadius]
  obtain ⟨q₀,hq⟩ := exists_near_translate_of_orbit_lt (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν (ε/4) (by positivity) horbit
  have hnearν : boundedLipschitzDistance ν (translatedProbabilityMeasure q₀ (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) < 2*ε := by
    linarith only [hq,hε]
  have htriangle := boundedLipschitzDistance_triangle_finite σ ν
    (translatedProbabilityMeasure q₀ (fieldDensityMeasure StrongCoupling.Pekar.centeredField))
  rw [boundedLipschitzDistance_symm σ ν] at htriangle
  have hnearσ : boundedLipschitzDistance σ (translatedProbabilityMeasure q₀ (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) < 2*ε := by
    change boundedLipschitzDistance ν σ ≤ (t:ℝ) at hD
    linarith only [htriangle,hD,hq,ht,hε]
  have hb := hLip ν σ q₀ hnearν hnearσ
  have hh := hb.trans (mul_le_mul_of_nonneg_left hD hC.le)
  refine ⟨hTubeν,hTubeσ,?_⟩
  rw [←dist_eq_norm,dist_comm]
  exact hh

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

def collectiveCenterResponse (ν : Measure Spatial.EuclideanSpace3) :
    Spatial.EuclideanSpace3 →L[ℝ] Spatial.EuclideanSpace3 := centerResponseOperator ν (collectiveCenter ν)

theorem collectiveCenter_response_constant :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
      (δ : ℝ), 0 < δ → δ ≤ collectiveCenterTubeRadius →
      boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν < δ →
      ‖collectiveCenterResponse ν-1‖ ≤ C*δ := by
  obtain ⟨C,hC,hA⟩ := centerResponseOperator_near_reference_constant
  have hC₀ := collectiveCenter_choice_spec.1
  refine ⟨C*(1+2*collectiveCenterConstant),by positivity,?_⟩
  intro ν hν δ hδ hδε horbit
  let := hν
  have hTube : ν ∈ collectiveCenterTube := ⟨inferInstance,horbit.trans_le hδε⟩
  obtain ⟨q₀,hclose⟩ := exists_near_translate_of_orbit_lt (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν δ hδ horbit
  have hb := collectiveCenter_near_approximate ν hTube q₀ δ hδ hδε hclose
  have ht := hA ν q₀ (collectiveCenter ν) δ hδ (hδε.trans collectiveCenter_choice_spec.2.2.2.1) hclose
  have hs := mul_le_mul_of_nonneg_left hb hC.le
  change ‖centerResponseOperator ν (collectiveCenter ν)-1‖ ≤ C*(1+2*collectiveCenterConstant)*δ
  nlinarith only [ht,hs]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

def collectiveCenterResponseInverse (ν : Measure Spatial.EuclideanSpace3) : ResponseOperator :=
  responseNeumannInverse (collectiveCenterResponse ν)

theorem exists_collectiveCenter_inverse_radius :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ collectiveCenterTubeRadius ∧
      ∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν],
        boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν < ε →
        collectiveCenterResponse ν*collectiveCenterResponseInverse ν=1 ∧
        collectiveCenterResponseInverse ν*collectiveCenterResponse ν=1 ∧
        ‖collectiveCenterResponseInverse ν‖ ≤ 2 := by
  obtain ⟨C,hC,hbound⟩ := collectiveCenter_response_constant
  let ε : ℝ := min collectiveCenterTubeRadius (1/(4*C))
  have hε : 0 < ε := lt_min collectiveCenter_choice_spec.2.2.1 (by positivity)
  have hεtube : ε ≤ collectiveCenterTubeRadius := min_le_left _ _
  have hεcap : ε ≤ 1/(4*C) := min_le_right _ _
  have hprod : ε*(4*C) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 4*C)).mp hεcap
  refine ⟨ε,hε,hεtube,?_⟩
  intro ν hν horbit
  let := hν
  have h := hbound ν ε hε hεtube horbit
  have hdefect : ‖collectiveCenterResponse ν-1‖ ≤ (1/2:ℝ) := by
    nlinarith only [h,hprod]
  exact ⟨response_mul_neumannInverse _ hdefect,response_neumannInverse_mul _ hdefect,
    responseNeumannInverse_norm _ hdefect⟩

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis

theorem collectiveCenter_insertion_equation
    (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
    (t : ℝ≥0) (y : Spatial.EuclideanSpace3)
    (hν : ν ∈ collectiveCenterTube) (hσ : ν+t • Measure.dirac y ∈ collectiveCenterTube) :
    let q := collectiveCenter ν
    let h := collectiveCenter (ν+t • Measure.dirac y)-q
    let E := centerScoreMap ν (q+h)-centerScoreMap ν q+collectiveCenterResponse ν h
    collectiveCenterResponse ν h = (t:ℝ) • pekarTranslationScoreVector (y-q)+
      (E+(t:ℝ) • (pekarTranslationScoreVector (y-(q+h))-pekarTranslationScoreVector (y-q))) := by
  dsimp only
  have hz := collectiveCenter_score_zero ν hν
  have ha := collectiveCenter_score_zero (ν+t • Measure.dirac y) hσ
  rw [centerScoreMap_add_atom] at ha
  have he : collectiveCenter ν+(collectiveCenter (ν+t • Measure.dirac y)-collectiveCenter ν) =
      collectiveCenter (ν+t • Measure.dirac y) := by abel
  rw [he,hz,sub_zero,smul_sub]
  calc
    _ = collectiveCenterResponse ν (collectiveCenter (ν+t • Measure.dirac y)-collectiveCenter ν)+
        (centerScoreMap ν (collectiveCenter (ν+t • Measure.dirac y))+
          (t:ℝ) • pekarTranslationScoreVector (y-collectiveCenter (ν+t • Measure.dirac y))) := by rw [ha,add_zero]
    _ = _ := by abel

theorem response_inverse_remainder_identity (A J : ResponseOperator)
    (hJA : J*A=1) (h v R : Spatial.EuclideanSpace3) (t : ℝ)
    (he : A h=t • v+R) : h-t • J v=J R := by
  have hi : J (A h)=h := by
    have hh := congrArg (fun T : ResponseOperator => T h) hJA
    exact hh
  have hh := congrArg J he
  rw [map_add,map_smul,hi] at hh
  exact sub_eq_iff_eq_add.mpr (hh.trans (add_comm _ _))

end Spatial.Analysis

end
end
