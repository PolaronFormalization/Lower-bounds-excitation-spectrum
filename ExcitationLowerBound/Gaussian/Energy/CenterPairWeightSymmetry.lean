import ExcitationLowerBound.Center.Measure.CenterResponseCovariance
import ExcitationLowerBound.Center.Measure.CollectiveCenterWorkingRadius
import ExcitationLowerBound.Gaussian.Energy.ExpNegativeQuadraticRemainder
import ExcitationLowerBound.Gaussian.Energy.GaussianLiftPairOverlap
import StrongCoupling.Classical.Hessian.Covariance
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Basic

/-!
# Center Pair Weight Symmetry
-/

section

noncomputable section
namespace Spatial.Analysis

/-- Scalar bookkeeping for the uniform Gaussian overlap expansion. -/
theorem gaussianOverlap_scalar_control (s a h E S : ℝ) (hs : 0 ≤ s)
    (hh : 0 ≤ h) (hS : 0 ≤ S) (hsize : s ≤ S * h)
    (herror : |s - a| ≤ E * h ^ 2) :
    |1 - Real.exp (-s) - a| ≤ (S ^ 2 / 2 + E) * h ^ 2 := by
  have hsq : s ^ 2 ≤ (S * h) ^ 2 :=
    (sq_le_sq₀ hs (mul_nonneg hS hh)).mpr hsize
  calc
    _ = |(1 - Real.exp (-s) - s) + (s - a)| := by congr 1; ring
    _ ≤ |1 - Real.exp (-s) - s| + |s - a| := abs_add_le _ _
    _ ≤ s ^ 2 / 2 + E * h ^ 2 := add_le_add (expNegative_quadratic_remainder s hs) herror
    _ ≤ _ := by nlinarith only [hsq]

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

/-- Uniform overlap expansion from a true vector increment and its remainder. -/
theorem smallIncrement_gaussian_overlap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d b : E) (h G B R : ℝ) (hh : 0 < h) (hh1 : h ≤ 1)
    (hG : 0 ≤ G) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hb : ‖b‖ ≤ B) (he : ‖d - h • b‖ ≤ R * h ^ 2) :
    |1 - Real.exp (-(G / (2 * h)) * ‖d‖ ^ 2) - (G * h / 2) * ‖b‖ ^ 2| ≤
      ((G / 2 * (B + R) ^ 2) ^ 2 / 2 + G / 2 * R * (2 * B + R)) * h ^ 2 := by
  obtain ⟨hd, hsq⟩ := smallIncrement_norm_control d b h B R hh.le hh1 hB hR hb he
  let s := G / (2 * h) * ‖d‖ ^ 2
  let a := G * h / 2 * ‖b‖ ^ 2
  have hgdiv : 0 ≤ G / (2 * h) := div_nonneg hG (by positivity)
  have hs : 0 ≤ s := mul_nonneg hgdiv (sq_nonneg _)
  have hsize : s ≤ (G / 2 * (B + R) ^ 2) * h := by
    have hn := (sq_le_sq₀ (norm_nonneg d) (mul_nonneg (add_nonneg hB hR) hh.le)).mpr hd
    calc
      _ ≤ G / (2 * h) * ((B + R) * h) ^ 2 := mul_le_mul_of_nonneg_left hn hgdiv
      _ = _ := by field_simp [ne_of_gt hh]
  have herr : |s - a| ≤ (G / 2 * R * (2 * B + R)) * h ^ 2 := by
    calc
      _ = |G / (2 * h) * (‖d‖ ^ 2 - h ^ 2 * ‖b‖ ^ 2)| := by
        congr 1; dsimp only [s, a]; field_simp [ne_of_gt hh]
      _ = G / (2 * h) * |‖d‖ ^ 2 - h ^ 2 * ‖b‖ ^ 2| := by rw [abs_mul, abs_of_nonneg hgdiv]
      _ ≤ G / (2 * h) * (R * (2 * B + R) * h ^ 3) := mul_le_mul_of_nonneg_left hsq hgdiv
      _ = _ := by field_simp [ne_of_gt hh]
  have hout := gaussianOverlap_scalar_control s a h (G / 2 * R * (2 * B + R))
    (G / 2 * (B + R) ^ 2) hs hh.le (by positivity) hsize herr
  simpa only [s, a, neg_mul] using hout

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis
open Spatial.Bosons

/-- Actual original empirical pair increment, with the fixed source working radius. -/
theorem centerPairIncrement_expansion (n : ℕ) (α : ℝ)
    (hsmall : α⁻¹ ^ 2 < collectiveCenterWorkingRadius / 4)
    (p : Coordinates n × Spatial.EuclideanSpace3)
    (hp : p ∈ centerPairTube n (Real.toNNReal ((α ^ 2)⁻¹)) collectiveCenterWorkingRadius) :
    ‖empiricalCenterIncrement n (Real.toNNReal ((α ^ 2)⁻¹)) collectiveCenterWorkingRadius p -
      α⁻¹ ^ 2 • empiricalCenterInverse n (Real.toNNReal ((α ^ 2)⁻¹)) collectiveCenterWorkingRadius p.1
        (pekarTranslationScoreVector (p.2 - empiricalCollectiveCenter n
          (Real.toNNReal ((α ^ 2)⁻¹)) collectiveCenterWorkingRadius p.1))‖ ≤
      collectiveCenterGeometryConstant * α⁻¹ ^ 4 := by
  let c := Real.toNNReal ((α ^ 2)⁻¹)
  let ν := empiricalConfigurationMeasure c p.1
  have hc : (c : ℝ) = α⁻¹ ^ 2 := by
    dsimp only [c]
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr (sq_nonneg α)), inv_pow]
  have ht : (c : ℝ) < collectiveCenterWorkingRadius / 4 := by rw [hc]; exact hsmall
  have hY := (centerPairTube_domains n c collectiveCenterWorkingRadius
    collectiveCenterWorkingRadius_pos ht p hp).1
  have hb : empiricalCenterInverse n c collectiveCenterWorkingRadius p.1
      (pekarTranslationScoreVector (p.2 - empiricalCollectiveCenter n c collectiveCenterWorkingRadius p.1)) =
      collectiveCenterResponseInverse ν (pekarTranslationScoreVector (p.2 - collectiveCenter ν)) := by
    classical
    simp only [empiricalCenterInverse, empiricalCollectiveCenter, ite_eq_left hY]
    rfl
  have hd := centerPairIncrement_canonical n c collectiveCenterWorkingRadius
    collectiveCenterWorkingRadius_pos ht p hp
  have hi := collectiveCenter_working_insertion ν c p.2 hp ht
  rw [← hd, ← hb, hc] at hi
  simpa only [show (α⁻¹ ^ 2) ^ 2 = α⁻¹ ^ 4 by ring] using hi

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis
open Spatial.Bosons

theorem empiricalCenterInverse_norm (n : ℕ) (c : ℝ≥0) (δ : ℝ)
    (hδr : δ ≤ collectiveCenterNeumannRadius) (Y : Coordinates n) :
    ‖empiricalCenterInverse n c δ Y‖ ≤ 2 := by
  classical
  by_cases hY : Y ∈ empiricalCenterTube n c δ
  · have hA := collectiveCenterNeumannRadius_spec.2.2 (empiricalConfigurationMeasure c Y) (hY.trans_le hδr)
    simp only [empiricalCenterInverse,ite_eq_left hY]
    exact responseNeumannInverse_norm _ hA
  · simp only [empiricalCenterInverse,ite_eq_right hY,norm_zero]
    norm_num

theorem centerOverlapWeight_bounds (n : ℕ) (α δ : ℝ) (p : Coordinates n × Spatial.EuclideanSpace3) :
    0 ≤ centerOverlapWeight n α δ p ∧ centerOverlapWeight n α δ p ≤ 1 := by
  classical
  unfold centerOverlapWeight
  split_ifs with hp
  · have hnonneg : 0 ≤ StrongCoupling.Pekar.fieldTranslationGramConstant*α^2/2 :=
      div_nonneg (mul_nonneg StrongCoupling.Pekar.fieldTranslationGramConstant_pos.le (sq_nonneg _)) (by norm_num)
    have hexp : Real.exp (-(StrongCoupling.Pekar.fieldTranslationGramConstant*α^2/2)*
        ‖empiricalCenterIncrement n (Real.toNNReal ((α^2)⁻¹)) δ p‖^2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnonneg) (sq_nonneg _))
    have hpos := Real.exp_pos (-(StrongCoupling.Pekar.fieldTranslationGramConstant*α^2/2)*
        ‖empiricalCenterIncrement n (Real.toNNReal ((α^2)⁻¹)) δ p‖^2)
    exact ⟨by linarith only [hexp],by linarith only [hpos]⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem exists_centerScoreWeight_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (α δ : ℝ), δ ≤ collectiveCenterNeumannRadius →
      ∀ p : Coordinates n × Spatial.EuclideanSpace3,
        0 ≤ centerScoreWeight n α δ p ∧ centerScoreWeight n α δ p ≤ C := by
  obtain ⟨B,hB,hf⟩ := exists_pekarTranslationScoreVector_bound
  refine ⟨(2*B)^2,sq_nonneg _,?_⟩
  intro n α δ hδr p
  classical
  unfold centerScoreWeight
  split_ifs with hp
  · refine ⟨sq_nonneg _,?_⟩
    let c := Real.toNNReal ((α^2)⁻¹)
    let v := pekarTranslationScoreVector (p.2-empiricalCollectiveCenter n c δ p.1)
    have hI := empiricalCenterInverse_norm n c δ hδr p.1
    have hv := hf (p.2-empiricalCollectiveCenter n c δ p.1)
    have hn := (empiricalCenterInverse n c δ p.1).le_opNorm v
    have hb : ‖empiricalCenterInverse n c δ p.1 v‖ ≤ 2*B :=
      hn.trans ((mul_le_mul_of_nonneg_right hI (norm_nonneg v)).trans
        (mul_le_mul_of_nonneg_left hv (by norm_num)))
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 2*B)).mpr hb
  · exact ⟨le_rfl,sq_nonneg _⟩

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis
open Spatial.Bosons

/-- The source uniform alpha^-4 remainder of the actual zero-extended overlap. -/
theorem exists_centerPairRemainder_sharp_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ), 1 ≤ α →
      α⁻¹ ^ 2 < collectiveCenterWorkingRadius / 4 →
      ∀ (n : ℕ) (p : Coordinates n × Spatial.EuclideanSpace3),
        |centerPairRemainder n α collectiveCenterWorkingRadius p| ≤ C * α⁻¹ ^ 4 := by
  obtain ⟨B, hB, hf⟩ := exists_pekarTranslationScoreVector_bound
  let G := StrongCoupling.Pekar.fieldTranslationGramConstant
  let R := collectiveCenterGeometryConstant
  let K := (G / 2 * (2 * B + R) ^ 2) ^ 2 / 2 + G / 2 * R * (4 * B + R)
  have hG : 0 ≤ G := StrongCoupling.Pekar.fieldTranslationGramConstant_pos.le
  have hR : 0 ≤ R := collectiveCenterGeometryConstant_pos.le
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨1 + K, by positivity, ?_⟩
  intro α ha hsmall n p
  have hα : 0 < α := lt_of_lt_of_le zero_lt_one ha
  have hα0 := ne_of_gt hα
  have hh : 0 < α⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hα)
  have hh1 : α⁻¹ ^ 2 ≤ 1 := by
    have hsq : 1 ≤ α ^ 2 := by nlinarith only [ha]
    have hi := (inv_le_one₀ (sq_pos_of_pos hα)).mpr hsq
    simpa only [inv_pow] using hi
  let c := Real.toNNReal ((α ^ 2)⁻¹)
  classical
  by_cases hp : p ∈ centerPairTube n c collectiveCenterWorkingRadius
  · let d := empiricalCenterIncrement n c collectiveCenterWorkingRadius p
    let b := empiricalCenterInverse n c collectiveCenterWorkingRadius p.1
      (pekarTranslationScoreVector (p.2 - empiricalCollectiveCenter n c collectiveCenterWorkingRadius p.1))
    have hb : ‖b‖ ≤ 2 * B := by
      let v := pekarTranslationScoreVector (p.2 - empiricalCollectiveCenter n c collectiveCenterWorkingRadius p.1)
      exact ((empiricalCenterInverse n c collectiveCenterWorkingRadius p.1).le_opNorm v).trans
        ((mul_le_mul_of_nonneg_right (empiricalCenterInverse_norm n c collectiveCenterWorkingRadius
          collectiveCenterWorkingRadius_le_neumann p.1) (norm_nonneg v)).trans
            (mul_le_mul_of_nonneg_left (hf _) (by norm_num)))
    have he : ‖d - α⁻¹ ^ 2 • b‖ ≤ R * α⁻¹ ^ 4 :=
      centerPairIncrement_expansion n α hsmall p hp
    have he' : ‖d - α⁻¹ ^ 2 • b‖ ≤ R * (α⁻¹ ^ 2) ^ 2 :=
      he.trans_eq (by ring)
    have hout := smallIncrement_gaussian_overlap d b (α⁻¹ ^ 2) G (2 * B) R hh hh1 hG (by positivity) hR hb he'
    have hs : G / (2 * α⁻¹ ^ 2) = G * α ^ 2 / 2 := by field_simp [hα0]
    have hl : G * α⁻¹ ^ 2 / 2 = G / (2 * α ^ 2) := by field_simp [hα0]
    have hh4 : (α⁻¹ ^ 2) ^ 2 = α⁻¹ ^ 4 := by ring
    rw [hs, hl, hh4] at hout
    have hbound : |centerPairRemainder n α collectiveCenterWorkingRadius p| ≤ K * α⁻¹ ^ 4 := by
      simpa only [centerPairRemainder, centerOverlapWeight, centerScoreWeight, ite_eq_left hp,
        K, G, R, d, b, c, show 2 * (2 * B) = 4 * B by ring] using hout
    exact hbound.trans (mul_le_mul_of_nonneg_right (by linarith : K ≤ 1 + K) (by positivity))
  · have hO : centerOverlapWeight n α collectiveCenterWorkingRadius p = 0 := by
      change (if p ∈ centerPairTube n c collectiveCenterWorkingRadius then _ else 0) = 0
      exact ite_eq_right hp
    have hS : centerScoreWeight n α collectiveCenterWorkingRadius p = 0 := by
      change (if p ∈ centerPairTube n c collectiveCenterWorkingRadius then _ else 0) = 0
      exact ite_eq_right hp
    rw [centerPairRemainder, hO, hS, mul_zero, sub_self, abs_zero]
    positivity

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis
open Spatial.Bosons

theorem translatedProbabilityMeasure_add_atom (ν : Measure Spatial.EuclideanSpace3)
    (c : ℝ≥0) (y a : Spatial.EuclideanSpace3) :
    translatedProbabilityMeasure a (ν+c • Measure.dirac y)=
      translatedProbabilityMeasure a ν+c • Measure.dirac (y+a) := by
  have hm : Measurable (fun z : Spatial.EuclideanSpace3 => z+a) :=
    (continuous_id.add continuous_const).measurable
  unfold translatedProbabilityMeasure
  rw [Measure.map_add _ _ hm,Measure.map_smul _ hm.aemeasurable,Measure.map_dirac]

theorem centerPairTube_translation {n : ℕ} (c : ℝ≥0) (δ : ℝ)
    (Y : Coordinates n) (y a : Spatial.EuclideanSpace3) :
    ((fun i => Y i+a),y+a) ∈ centerPairTube n c δ ↔ (Y,y) ∈ centerPairTube n c δ :=
  empiricalCenterTube_translation c (δ/4) Y a

theorem empiricalCenterInverse_translation {n : ℕ} (c : ℝ≥0) (δ : ℝ)
    (hδε : δ ≤ collectiveCenterTubeRadius) (Y : Coordinates n)
    (hY : Y ∈ empiricalCenterTube n c δ) (a : Spatial.EuclideanSpace3) :
    empiricalCenterInverse n c δ (fun i => Y i+a)=empiricalCenterInverse n c δ Y := by
  classical
  have hYa := (empiricalCenterTube_translation c δ Y a).mpr hY
  have hTube : empiricalConfigurationMeasure c Y ∈ collectiveCenterTube :=
    ⟨inferInstance,hY.trans_le hδε⟩
  simp only [empiricalCenterInverse,ite_eq_left hY,ite_eq_left hYa,empiricalConfigurationMeasure_translation]
  exact collectiveCenterResponseInverse_translate (empiricalConfigurationMeasure c Y) hTube a

theorem centerPairIncrement_translation {n : ℕ} (c : ℝ≥0) (δ : ℝ)
    (hδ : 0 < δ) (hδε : δ ≤ collectiveCenterTubeRadius) (hc : (c:ℝ) < δ/4)
    (Y : Coordinates n) (y : Spatial.EuclideanSpace3) (hp : (Y,y) ∈ centerPairTube n c δ)
    (a : Spatial.EuclideanSpace3) :
    empiricalCenterIncrement n c δ ((fun i => Y i+a),y+a)=empiricalCenterIncrement n c δ (Y,y) := by
  have hpa := (centerPairTube_translation c δ Y y a).mpr hp
  obtain ⟨hY,hYa⟩ := centerPairTube_domains n c δ hδ hc (Y,y) hp
  have hTube : empiricalConfigurationMeasure c Y ∈ collectiveCenterTube :=
    ⟨inferInstance,hY.trans_le hδε⟩
  have hTube' : empiricalConfigurationMeasure c Y+c • Measure.dirac y ∈ collectiveCenterTube := by
    refine ⟨inferInstance,?_⟩
    have hq : boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField)
      (empiricalConfigurationMeasure c (empiricalInsertCoordinates n (Y,y))) < δ := hYa
    rw [empiricalConfigurationMeasure_insert] at hq
    exact hq.trans_le hδε
  rw [centerPairIncrement_canonical n c δ hδ hc _ hpa,centerPairIncrement_canonical n c δ hδ hc _ hp,
    empiricalConfigurationMeasure_translation,
    ←translatedProbabilityMeasure_add_atom (empiricalConfigurationMeasure c Y) c y a,
    collectiveCenter_translate _ hTube' a,collectiveCenter_translate _ hTube a]
  abel

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis
open Spatial.Bosons

theorem centerOverlapWeight_translation {n : ℕ} (α δ : ℝ) (hδ : 0 < δ)
    (hδε : δ ≤ collectiveCenterTubeRadius) (hsmall : (α^2)⁻¹ < δ/4)
    (Y : Coordinates n) (y a : Spatial.EuclideanSpace3) :
    centerOverlapWeight n α δ ((fun i => Y i+a),y+a)=centerOverlapWeight n α δ (Y,y) := by
  classical
  let c := Real.toNNReal ((α^2)⁻¹)
  have hc : (c:ℝ) < δ/4 := by
    simpa only [c,Real.coe_toNNReal _ (inv_nonneg.mpr (sq_nonneg α))] using hsmall
  by_cases hp : (Y,y) ∈ centerPairTube n c δ
  · have hpa := (centerPairTube_translation c δ Y y a).mpr hp
    have hi := centerPairIncrement_translation c δ hδ hδε hc Y y hp a
    dsimp only [c] at hp hpa hi
    simp only [centerOverlapWeight,ite_eq_left hp,ite_eq_left hpa,hi]
  · have hpa : ((fun i => Y i+a),y+a) ∉ centerPairTube n c δ :=
      fun h => hp ((centerPairTube_translation c δ Y y a).mp h)
    dsimp only [c] at hp hpa
    simp only [centerOverlapWeight,ite_eq_right hp,ite_eq_right hpa]

theorem centerScoreWeight_translation {n : ℕ} (α δ : ℝ) (hδ : 0 < δ)
    (hδε : δ ≤ collectiveCenterTubeRadius) (hsmall : (α^2)⁻¹ < δ/4)
    (Y : Coordinates n) (y a : Spatial.EuclideanSpace3) :
    centerScoreWeight n α δ ((fun i => Y i+a),y+a)=centerScoreWeight n α δ (Y,y) := by
  classical
  let c := Real.toNNReal ((α^2)⁻¹)
  have hc : (c:ℝ) < δ/4 := by
    simpa only [c,Real.coe_toNNReal _ (inv_nonneg.mpr (sq_nonneg α))] using hsmall
  by_cases hp : (Y,y) ∈ centerPairTube n c δ
  · have hpa := (centerPairTube_translation c δ Y y a).mpr hp
    have hY := (centerPairTube_domains n c δ hδ hc (Y,y) hp).1
    have hi := empiricalCenterInverse_translation c δ hδε Y hY a
    have hB := empiricalCollectiveCenter_translation c δ hδε Y hY a
    have he : (y+a)-(empiricalCollectiveCenter n c δ Y+a)=y-empiricalCollectiveCenter n c δ Y := by abel
    dsimp only [c] at hp hpa hi hB he
    simp only [centerScoreWeight,ite_eq_left hp,ite_eq_left hpa,hi,hB,he]
  · have hpa : ((fun i => Y i+a),y+a) ∉ centerPairTube n c δ :=
      fun h => hp ((centerPairTube_translation c δ Y y a).mp h)
    dsimp only [c] at hp hpa
    simp only [centerScoreWeight,ite_eq_right hp,ite_eq_right hpa]

theorem centerPairRemainder_translation {n : ℕ} (α δ : ℝ) (hδ : 0 < δ)
    (hδε : δ ≤ collectiveCenterTubeRadius) (hsmall : (α^2)⁻¹ < δ/4)
    (Y : Coordinates n) (y a : Spatial.EuclideanSpace3) :
    centerPairRemainder n α δ ((fun i => Y i+a),y+a)=centerPairRemainder n α δ (Y,y) := by
  unfold centerPairRemainder
  rw [centerOverlapWeight_translation α δ hδ hδε hsmall Y y a,
    centerScoreWeight_translation α δ hδ hδε hsmall Y y a]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis
open Spatial.Bosons

theorem empiricalCenterInverse_permutation {n : ℕ} (c : ℝ≥0) (δ : ℝ)
    (Y : Coordinates n) (σ : Equiv.Perm (Fin n)) :
    empiricalCenterInverse n c δ (Y ∘ σ)=empiricalCenterInverse n c δ Y := by
  classical
  simp only [empiricalCenterInverse, empiricalCenterTube_permutation,
    empiricalConfigurationMeasure_permutation]

theorem empiricalCenterIncrement_permutation {n : ℕ} (c : ℝ≥0) (δ : ℝ)
    (Y : Coordinates n) (y : Spatial.EuclideanSpace3) (σ : Equiv.Perm (Fin n)) :
    empiricalCenterIncrement n c δ (Y ∘ σ,y)=empiricalCenterIncrement n c δ (Y,y) := by
  classical
  have hmem : empiricalInsertCoordinates n (Y ∘ σ, y) ∈ empiricalCenterTube (n+1) c δ ↔
      empiricalInsertCoordinates n (Y, y) ∈ empiricalCenterTube (n+1) c δ := by
    simp only [empiricalCenterTube, Set.mem_ofPred_eq, empiricalConfigurationMeasure_insert,
      empiricalConfigurationMeasure_permutation]
  simp only [empiricalCenterIncrement, empiricalCollectiveCenter, hmem,
    empiricalCenterTube_permutation, empiricalConfigurationMeasure_insert,
    empiricalConfigurationMeasure_permutation]

theorem centerPairTube_permutation {n : ℕ} (c : ℝ≥0) (δ : ℝ)
    (Y : Coordinates n) (y : Spatial.EuclideanSpace3) (σ : Equiv.Perm (Fin n)) :
    (Y ∘ σ,y) ∈ centerPairTube n c δ ↔ (Y,y) ∈ centerPairTube n c δ := by
  simp only [centerPairTube,empiricalCenterTube,Set.mem_ofPred_eq,empiricalConfigurationMeasure_permutation]

theorem centerOverlapWeight_permutation {n : ℕ} (α δ : ℝ)
    (Y : Coordinates n) (y : Spatial.EuclideanSpace3) (σ : Equiv.Perm (Fin n)) :
    centerOverlapWeight n α δ (Y ∘ σ,y)=centerOverlapWeight n α δ (Y,y) := by
  classical
  simp only [centerOverlapWeight,centerPairTube_permutation,empiricalCenterIncrement_permutation]

theorem centerScoreWeight_permutation {n : ℕ} (α δ : ℝ)
    (Y : Coordinates n) (y : Spatial.EuclideanSpace3) (σ : Equiv.Perm (Fin n)) :
    centerScoreWeight n α δ (Y ∘ σ,y)=centerScoreWeight n α δ (Y,y) := by
  classical
  simp only [centerScoreWeight,centerPairTube_permutation,empiricalCenterInverse_permutation,
    empiricalCollectiveCenter_permutation]

theorem centerPairRemainder_permutation {n : ℕ} (α δ : ℝ)
    (Y : Coordinates n) (y : Spatial.EuclideanSpace3) (σ : Equiv.Perm (Fin n)) :
    centerPairRemainder n α δ (Y ∘ σ,y)=centerPairRemainder n α δ (Y,y) := by
  unfold centerPairRemainder
  rw [centerOverlapWeight_permutation,centerScoreWeight_permutation]

end Spatial.Analysis

end
end
