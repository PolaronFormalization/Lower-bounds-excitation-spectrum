import ExcitationLowerBound.Center.Geometry.CenterFixedPointMap
import ExcitationLowerBound.Center.Geometry.CollectiveCenterCenteredBound
import ExcitationLowerBound.Center.Geometry.CollectiveCenterCovariance
import ExcitationLowerBound.Center.Geometry.PekarScoreShiftDerivative
import ExcitationLowerBound.Center.Measure.CollectiveCenterInsertionAlgebra
import ExcitationLowerBound.Center.Measure.JointConfigurationIntegrals
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Basic

/-!
# Collective Center Working Radius
-/

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis

theorem center_insertion_remainder_constant (M C : ℝ) (hM : 0 ≤ M) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
      (q h y : Spatial.EuclideanSpace3) (t : ℝ≥0),
      ν.real Set.univ ≤ M → ‖h‖ ≤ C*(t:ℝ) →
      ‖(centerScoreMap ν (q+h)-centerScoreMap ν q+centerResponseOperator ν q h)+
        (t:ℝ) • (pekarTranslationScoreVector (y-(q+h))-pekarTranslationScoreVector (y-q))‖ ≤ K*(t:ℝ)^2 := by
  obtain ⟨K,hK,hTaylor⟩ := centerScoreMap_taylor_constant
  obtain ⟨L,hL⟩ := exists_pekarTranslationScoreVector_lipschitz
  refine ⟨K*M*C^2+(L:ℝ)*C+1,by positivity,?_⟩
  intro ν hν q h y t hmass hh
  let := hν
  have ht := hTaylor ν q h
  have hs := hL.dist_le_mul (y-(q+h)) (y-q)
  have he : (y-(q+h))-(y-q) = -h := by abel
  rw [dist_eq_norm,dist_eq_norm,he,norm_neg] at hs
  have hnorm : ‖(t:ℝ) • (pekarTranslationScoreVector (y-(q+h))-pekarTranslationScoreVector (y-q))‖ ≤
      (t:ℝ)*(L:ℝ)*‖h‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.coe_nonneg]
    exact (mul_le_mul_of_nonneg_left hs t.coe_nonneg).trans_eq (mul_assoc _ _ _).symm
  have hm : K*ν.real Set.univ*‖h‖^2 ≤ K*M*‖h‖^2 := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass hK) (sq_nonneg _)
  have hh2 : ‖h‖^2 ≤ C^2*(t:ℝ)^2 := by
    simpa only [mul_pow] using (sq_le_sq₀ (norm_nonneg h) (mul_nonneg hC t.coe_nonneg)).mpr hh
  have hquad := mul_le_mul_of_nonneg_left hh2 (mul_nonneg hK hM)
  have hlinear := mul_le_mul_of_nonneg_left hh (mul_nonneg t.coe_nonneg L.coe_nonneg)
  have hn := norm_add_le
    (centerScoreMap ν (q+h)-centerScoreMap ν q+centerResponseOperator ν q h)
    ((t:ℝ) • (pekarTranslationScoreVector (y-(q+h))-pekarTranslationScoreVector (y-q)))
  nlinarith only [hn,ht,hnorm,hm,hquad,hlinear,sq_nonneg (t:ℝ)]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem finiteMeasure_mass_le_of_orbit_lt (ref ν : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ref] [IsFiniteMeasure ν] (δ : ℝ) (hδ : 0 < δ)
    (hD : boundedLipschitzOrbitDistance ref ν < δ) :
    ν.real Set.univ ≤ ref.real Set.univ+2*δ := by
  obtain ⟨q,hq⟩ := exists_near_translate_of_orbit_lt ref ν δ hδ hD
  have h := (abs_le.mp (boundedLipschitzDistance_mass_finite ν (translatedProbabilityMeasure q ref))).2
  rw [translatedProbabilityMeasure_real_univ] at h
  linarith only [h,hq]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis

theorem exists_collectiveCenter_insertion_bound :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ collectiveCenterTubeRadius/4 ∧ 0 < C ∧
      ∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
        (t : ℝ≥0) (y : Spatial.EuclideanSpace3),
        boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν < ε/4 →
        (t:ℝ) < ε/4 →
        ‖collectiveCenter (ν+t • Measure.dirac y)-collectiveCenter ν-
          (t:ℝ) • collectiveCenterResponseInverse ν (pekarTranslationScoreVector (y-collectiveCenter ν))‖ ≤
          C*(t:ℝ)^2 := by
  obtain ⟨εB,CB,hεB,hεBfour,hCB,hcoarse⟩ := exists_collectiveCenter_coarse_insertion
  obtain ⟨εI,hεI,hεItube,hinverse⟩ := exists_collectiveCenter_inverse_radius
  let M : ℝ := ‖StrongCoupling.Pekar.centeredField‖^2+2
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  obtain ⟨K,hK,hR⟩ := center_insertion_remainder_constant M CB hM hCB.le
  let ε : ℝ := min εB εI
  have hε : 0 < ε := lt_min hεB hεI
  have hεB' : ε ≤ εB := min_le_left _ _
  have hεI' : ε ≤ εI := min_le_right _ _
  have hεfour : ε ≤ collectiveCenterTubeRadius/4 := hεB'.trans hεBfour
  refine ⟨ε,2*K,hε,hεfour,by positivity,?_⟩
  intro ν hν t y hd ht
  let := hν
  have hdB : boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν < εB/4 := by linarith only [hd,hεB']
  have htB : (t:ℝ) < εB/4 := by linarith only [ht,hεB']
  obtain ⟨hTube,hTube',hstep⟩ := hcoarse ν t y hdB htB
  have hdI : boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν < εI := by linarith only [hd,hεI',hεI]
  obtain ⟨_,hJA,hJ⟩ := hinverse ν hdI
  have hdOne : boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν < 1 := by
    have hεOne := collectiveCenter_choice_spec.2.2.2.1
    linarith only [hd,hεfour,hεOne]
  have hmass := finiteMeasure_mass_le_of_orbit_lt (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν 1 zero_lt_one hdOne
  rw [fieldDensityMeasure_mass] at hmass
  let q := collectiveCenter ν
  let h := collectiveCenter (ν+t • Measure.dirac y)-q
  let R := (centerScoreMap ν (q+h)-centerScoreMap ν q+collectiveCenterResponse ν h)+
    (t:ℝ) • (pekarTranslationScoreVector (y-(q+h))-pekarTranslationScoreVector (y-q))
  have hrem : ‖R‖ ≤ K*(t:ℝ)^2 := hR ν q h y t (by simpa only [M,mul_one] using hmass) hstep
  have he : collectiveCenterResponse ν h=(t:ℝ) • pekarTranslationScoreVector (y-q)+R :=
    collectiveCenter_insertion_equation ν t y hTube hTube'
  have hi := response_inverse_remainder_identity (collectiveCenterResponse ν)
    (collectiveCenterResponseInverse ν) hJA h (pekarTranslationScoreVector (y-q)) R t he
  change ‖h-(t:ℝ) • collectiveCenterResponseInverse ν (pekarTranslationScoreVector (y-q))‖ ≤ _
  rw [hi]
  have hn := (collectiveCenterResponseInverse ν).le_opNorm R
  have hn' := mul_le_mul_of_nonneg_right hJ (norm_nonneg R)
  nlinarith only [hn,hn',hrem]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis

theorem exists_collectiveCenter_alpha_insertion_bound :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ collectiveCenterTubeRadius/4 ∧ 0 < C ∧
      ∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
        (α : ℝ) (y : Spatial.EuclideanSpace3), 0 < α →
        boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν < ε/4 →
        α⁻¹^2 < ε/4 →
        ‖collectiveCenter (ν+Real.toNNReal (α⁻¹^2) • Measure.dirac y)-collectiveCenter ν-
          α⁻¹^2 • collectiveCenterResponseInverse ν (pekarTranslationScoreVector (y-collectiveCenter ν))‖ ≤
          C*α⁻¹^4 := by
  obtain ⟨ε,C,hε,hεfour,hC,hbound⟩ := exists_collectiveCenter_insertion_bound
  refine ⟨ε,C,hε,hεfour,hC,?_⟩
  intro ν hν α y _ hd ht
  let := hν
  have hc : (Real.toNNReal (α⁻¹^2):ℝ)=α⁻¹^2  := by
    rw [Real.coe_toNNReal',max_eq_left (sq_nonneg _)]
  have h := hbound ν (Real.toNNReal (α⁻¹^2)) y hd (by rw [hc]; exact ht)
  have hp : (α⁻¹^2)^2=α⁻¹^4 := by ring
  simpa only [hc,hp] using h

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis

/-- The geometric part of the original center lemma on one common tube.
Sectorwise Borel realization is proved separately. -/
theorem exists_center_contraction_geometry :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ collectiveCenterTubeRadius ∧ 0 < C ∧
      (∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] (δ : ℝ),
        0 < δ → δ ≤ ε →
        boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν < δ →
        centerScoreMap ν (collectiveCenter ν)=0 ∧
        boundedLipschitzDistance (translatedProbabilityMeasure (-collectiveCenter ν) ν)
          (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ≤ C*δ ∧
        ‖collectiveCenterResponse ν-1‖ ≤ C*δ ∧
        collectiveCenterResponse ν*collectiveCenterResponseInverse ν=1 ∧
        collectiveCenterResponseInverse ν*collectiveCenterResponse ν=1 ∧
        ‖collectiveCenterResponseInverse ν‖ ≤ C) ∧
      (∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
        (t : ℝ≥0) (y : Spatial.EuclideanSpace3),
        boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν < ε/4 →
        (t:ℝ) < ε/4 →
        ‖collectiveCenter (ν+t • Measure.dirac y)-collectiveCenter ν-
          (t:ℝ) • collectiveCenterResponseInverse ν (pekarTranslationScoreVector (y-collectiveCenter ν))‖ ≤
          C*(t:ℝ)^2) := by
  obtain ⟨εI,hεI,hεItube,hI⟩ := exists_collectiveCenter_inverse_radius
  obtain ⟨εB,CB,hεB,hεBfour,hCB,hB⟩ := exists_collectiveCenter_insertion_bound
  obtain ⟨CC,hCC,hC⟩ := collectiveCenter_centered_BL_constant
  obtain ⟨CA,hCA,hA⟩ := collectiveCenter_response_constant
  let ε := min εI εB
  have hε : 0 < ε := lt_min hεI hεB
  have hεI' : ε ≤ εI := min_le_left _ _
  have hεB' : ε ≤ εB := min_le_right _ _
  have hεtube : ε ≤ collectiveCenterTubeRadius := hεI'.trans hεItube
  let C := CC+CA+CB+2
  have hCpos : 0 < C := by dsimp only [C]; positivity
  have hCC' : CC ≤ C := by dsimp only [C]; linarith
  have hCA' : CA ≤ C := by dsimp only [C]; linarith
  have hCB' : CB ≤ C := by dsimp only [C]; linarith
  have htwo : 2 ≤ C := by dsimp only [C]; linarith
  refine ⟨ε,C,hε,hεtube,hCpos,?_,?_⟩
  · intro ν hν δ hδ hδε hd
    let := hν
    have hδtube := hδε.trans hεtube
    have hTube : ν ∈ collectiveCenterTube := ⟨inferInstance,hd.trans_le hδtube⟩
    obtain ⟨hi,hj,hn⟩ := hI ν (hd.trans_le (hδε.trans hεI'))
    exact ⟨collectiveCenter_score_zero ν hTube,
      (hC ν δ hδ hδtube hd).trans (mul_le_mul_of_nonneg_right hCC' hδ.le),
      (hA ν δ hδ hδtube hd).trans (mul_le_mul_of_nonneg_right hCA' hδ.le),hi,hj,hn.trans htwo⟩
  · intro ν hν t y hd ht
    let := hν
    have hdB : boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν < εB/4 := by linarith only [hd,hεB']
    have htB : (t:ℝ) < εB/4 := by linarith only [ht,hεB']
    exact (hB ν t y hdB htB).trans (mul_le_mul_of_nonneg_right hCB' (sq_nonneg _))

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped NNReal Topology BigOperators
namespace Spatial.Analysis
open Spatial.Bosons

def jointCollectiveCenter (α δ : ℝ) (x : JointConfiguration) : Spatial.EuclideanSpace3 :=
  empiricalCollectiveCenter x.1 (Real.toNNReal ((α^2)⁻¹)) δ x.2

theorem jointCollectiveCenter_measurable (α δ : ℝ) (hδ : 0 < δ)
    (hδε : δ ≤ collectiveCenterTubeRadius) : Measurable (jointCollectiveCenter α δ) := by
  apply jointConfiguration_measurable
  intro n
  exact measurable_empiricalCollectiveCenter n (Real.toNNReal ((α^2)⁻¹)) δ hδ hδε

theorem jointCollectiveCenter_eq (α δ : ℝ) (x : JointConfiguration)
    (hx : empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) x < δ) :
    jointCollectiveCenter α δ x=collectiveCenter (scaledEmpiricalConfigurationMeasure α x.2) := by
  classical
  have hY : x.2 ∈ empiricalCenterTube x.1 (Real.toNNReal ((α^2)⁻¹)) δ := hx
  simp only [jointCollectiveCenter,empiricalCollectiveCenter,ite_eq_left hY]
  rfl

theorem empiricalCenterIterate_succ_of_mem (n : ℕ) (c : ℝ≥0) (δ : ℝ)
    (Y : Coordinates n) (hY : Y ∈ empiricalCenterTube n c δ) (k : ℕ) :
    empiricalCenterIterate n c δ (k+1) Y=empiricalCenterIterate n c δ k Y+
      (c:ℝ) • ∑ i, pekarTranslationScoreVector (Y i-empiricalCenterIterate n c δ k Y) := by
  classical
  simp only [empiricalCenterIterate,ite_eq_left hY,empiricalCenterRawIterate]
  rw [Function.iterate_succ_apply']
  unfold centerFixedPointMap
  rw [centerScoreMap_empirical]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped NNReal Topology BigOperators
namespace Spatial.Analysis
open Spatial.Bosons

theorem measurableCollectiveCenter_sector_contract (n : ℕ) (c : ℝ≥0) (δ : ℝ)
    (hδ : 0 < δ) (hδε : δ ≤ collectiveCenterTubeRadius) :
    Measurable (empiricalCollectiveCenter n c δ) ∧
    (∀ Y, Tendsto (fun k => empiricalCenterIterate n c δ k Y) atTop
      (𝓝 (empiricalCollectiveCenter n c δ Y))) ∧
    (∀ (Y : Coordinates n) (σ : Equiv.Perm (Fin n)),
      empiricalCollectiveCenter n c δ (Y ∘ σ)=empiricalCollectiveCenter n c δ Y) ∧
    (∀ Y ∈ empiricalCenterTube n c δ, ∀ a,
      empiricalCollectiveCenter n c δ (fun i => Y i+a)=empiricalCollectiveCenter n c δ Y+a) ∧
    (∀ Y ∈ empiricalCenterTube n c δ,
      empiricalCollectiveCenter n c δ Y=collectiveCenter (empiricalConfigurationMeasure c Y)) ∧
    (∀ Y ∈ empiricalCenterTube n c δ, ∀ k,
      empiricalCenterIterate n c δ (k+1) Y=empiricalCenterIterate n c δ k Y+
        (c:ℝ) • ∑ i, pekarTranslationScoreVector (Y i-empiricalCenterIterate n c δ k Y)) := by
  classical
  refine ⟨measurable_empiricalCollectiveCenter n c δ hδ hδε,
    empiricalCenterIterate_tendsto n c δ hδ hδε,
    empiricalCollectiveCenter_permutation c δ,
    fun Y hY a => empiricalCollectiveCenter_translation c δ hδε Y hY a,?_,
    fun Y hY k => empiricalCenterIterate_succ_of_mem n c δ Y hY k⟩
  intro Y hY
  simp only [empiricalCollectiveCenter,ite_eq_left hY]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis

theorem exists_collectiveCenter_geometry_and_borel :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ collectiveCenterTubeRadius ∧ 0 < C ∧
      (∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] (δ : ℝ),
        0 < δ → δ ≤ ε →
        boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν < δ →
        centerScoreMap ν (collectiveCenter ν)=0 ∧
        boundedLipschitzDistance (translatedProbabilityMeasure (-collectiveCenter ν) ν)
          (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ≤ C*δ ∧
        ‖collectiveCenterResponse ν-1‖ ≤ C*δ ∧
        collectiveCenterResponse ν*collectiveCenterResponseInverse ν=1 ∧
        collectiveCenterResponseInverse ν*collectiveCenterResponse ν=1 ∧
        ‖collectiveCenterResponseInverse ν‖ ≤ C) ∧
      (∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
        (t : ℝ≥0) (y : Spatial.EuclideanSpace3),
        boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν < ε/4 →
        (t:ℝ) < ε/4 →
        ‖collectiveCenter (ν+t • Measure.dirac y)-collectiveCenter ν-
          (t:ℝ) • collectiveCenterResponseInverse ν (pekarTranslationScoreVector (y-collectiveCenter ν))‖ ≤
          C*(t:ℝ)^2) ∧
      (∀ (n : ℕ) (c : ℝ≥0), Measurable (empiricalCollectiveCenter n c ε)) ∧
      (∀ α : ℝ, Measurable (jointCollectiveCenter α ε)) := by
  obtain ⟨ε,C,hε,hεtube,hC,hest,hinsert⟩ := exists_center_contraction_geometry
  refine ⟨ε,C,hε,hεtube,hC,hest,hinsert,?_,?_⟩
  · intro n c
    exact measurable_empiricalCollectiveCenter n c ε hε hεtube
  · intro α
    exact jointCollectiveCenter_measurable α ε hε hεtube

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem exists_collectiveCenter_neumann_radius :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ collectiveCenterTubeRadius ∧
      ∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν],
        boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν < ε →
        ‖collectiveCenterResponse ν-1‖ ≤ (1/2:ℝ) := by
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
  nlinarith only [h,hprod]

def collectiveCenterNeumannRadius : ℝ := Classical.choose exists_collectiveCenter_neumann_radius

theorem collectiveCenterNeumannRadius_spec :
    0 < collectiveCenterNeumannRadius ∧ collectiveCenterNeumannRadius ≤ collectiveCenterTubeRadius ∧
      ∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν],
        boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν < collectiveCenterNeumannRadius →
        ‖collectiveCenterResponse ν-1‖ ≤ (1/2:ℝ) :=
  Classical.choose_spec exists_collectiveCenter_neumann_radius

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis

def collectiveCenterGeometryRadius : ℝ := Classical.choose exists_collectiveCenter_geometry_and_borel

def collectiveCenterGeometryConstant : ℝ :=
  Classical.choose (Classical.choose_spec exists_collectiveCenter_geometry_and_borel)

def collectiveCenterWorkingRadius : ℝ := min collectiveCenterGeometryRadius collectiveCenterNeumannRadius

theorem collectiveCenterGeometryRadius_pos : 0 < collectiveCenterGeometryRadius :=
  (Classical.choose_spec (Classical.choose_spec exists_collectiveCenter_geometry_and_borel)).1

theorem collectiveCenterWorkingRadius_pos : 0 < collectiveCenterWorkingRadius :=
  lt_min collectiveCenterGeometryRadius_pos collectiveCenterNeumannRadius_spec.1

theorem collectiveCenterWorkingRadius_le_neumann : collectiveCenterWorkingRadius ≤ collectiveCenterNeumannRadius :=
  min_le_right _ _

theorem collectiveCenterWorkingRadius_le_tube : collectiveCenterWorkingRadius ≤ collectiveCenterTubeRadius :=
  collectiveCenterWorkingRadius_le_neumann.trans collectiveCenterNeumannRadius_spec.2.1

theorem collectiveCenterGeometryConstant_pos : 0 < collectiveCenterGeometryConstant :=
  (Classical.choose_spec (Classical.choose_spec exists_collectiveCenter_geometry_and_borel)).2.2.1

theorem collectiveCenter_working_insertion
    (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] (t : ℝ≥0) (y : Spatial.EuclideanSpace3)
    (hd : boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν < collectiveCenterWorkingRadius/4)
    (ht : (t:ℝ) < collectiveCenterWorkingRadius/4) :
    ‖collectiveCenter (ν+t • Measure.dirac y)-collectiveCenter ν-
      (t:ℝ) • collectiveCenterResponseInverse ν (pekarTranslationScoreVector (y-collectiveCenter ν))‖ ≤
      collectiveCenterGeometryConstant*(t:ℝ)^2 := by
  have hε : collectiveCenterWorkingRadius ≤ collectiveCenterGeometryRadius := min_le_left _ _
  have hd' : boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν < collectiveCenterGeometryRadius/4 := by
    linarith only [hd,hε]
  have ht' : (t:ℝ) < collectiveCenterGeometryRadius/4 := by linarith only [ht,hε]
  exact (Classical.choose_spec (Classical.choose_spec exists_collectiveCenter_geometry_and_borel)).2.2.2.2.1 ν t y hd' ht'

end Spatial.Analysis

end
end
