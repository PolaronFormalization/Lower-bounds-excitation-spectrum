import ExcitationLowerBound.Center.Geometry.CenterScoreMap
import ExcitationLowerBound.Center.Geometry.FiniteMeasureTranslationLower
import ExcitationLowerBound.Center.Geometry.PekarScoreShiftDerivative
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Probability.FiniteBoundedLipschitzDistance

/-!
# Collective Center Covariance
-/

section

noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis

theorem finiteMeasure_positive_closedBall (ν : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] (hν : ν ≠ 0) :
    ∃ R : ℝ, 1 ≤ R ∧ 0 < ν.real (Metric.closedBall (0 : Spatial.EuclideanSpace3) R) := by
  obtain ⟨n,hn⟩ := exists_pos_ball (0 : Spatial.EuclideanSpace3) hν
  let R : ℝ := (n:ℝ)+1
  have hR : 1 ≤ R := by
    dsimp only [R]
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hsubset : Metric.ball (0 : Spatial.EuclideanSpace3) (n:ℝ) ⊆ Metric.closedBall 0 R :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by dsimp only [R]; linarith))
  have hm : 0 < ν (Metric.closedBall (0 : Spatial.EuclideanSpace3) R) := hn.trans_le (measure_mono hsubset)
  refine ⟨R,hR,?_⟩
  exact ENNReal.toReal_pos hm.ne' (measure_ne_top ν _)

/-- Every finite nonzero positive measure has a uniformly separated translation
orbit, with the same amplitude-plus-slope test budget as the manuscript. The
clipped projection proof also covers singular measures. -/
theorem finiteMeasureTranslationDisplacement_separated (ν : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] (hν : ν ≠ 0) (s : ℝ) (hs : 0 < s) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : Spatial.EuclideanSpace3, s ≤ ‖q‖ →
      c ≤ finiteMeasureTranslationDisplacement ν q := by
  obtain ⟨R,hR,hm⟩ := finiteMeasure_positive_closedBall ν hν
  have hRpos : 0 < R := by linarith
  let a : ℝ := (1/2)*min (s/(2*R)) (1/2)
  have ha : 0 < a := by dsimp only [a]; positivity
  refine ⟨a*ν.real (Metric.closedBall (0 : Spatial.EuclideanSpace3) R),mul_pos ha hm,?_⟩
  intro q hqnorm
  have hq : q ≠ 0 := by intro h; rw [h,norm_zero] at hqnorm; linarith
  let v := translationUnitDirection q
  have hv : ‖v‖ ≤ 1 := (translationUnitDirection_norm q hq).le
  let f := clippedProjectionTest R hR v hv
  apply boundedLipschitzDistance_translation_lower_of_increment ν f q
    (Metric.closedBall 0 R) measurableSet_closedBall a
  · intro x
    exact clippedProjectionValue_direction_nonneg R hRpos q hq x
  · intro x hx
    exact clippedProjectionValue_direction_lower R hRpos s q hq hqnorm x hx

theorem finiteMeasureTranslationDisplacement_pos (ν : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] (hν : ν ≠ 0) (q : Spatial.EuclideanSpace3) (hq : q ≠ 0) :
    0 < finiteMeasureTranslationDisplacement ν q := by
  obtain ⟨c,hc,hsep⟩ := finiteMeasureTranslationDisplacement_separated ν hν ‖q‖ (norm_pos_iff.mpr hq)
  exact hc.trans_le (hsep q le_rfl)

theorem finiteMeasure_no_translation_period (ν : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] (hν : ν ≠ 0) (q : Spatial.EuclideanSpace3)
    (hperiod : translatedProbabilityMeasure q ν=ν) : q=0 := by
  by_contra hq
  have hp := finiteMeasureTranslationDisplacement_pos ν hν q hq
  unfold finiteMeasureTranslationDisplacement at hp
  rw [hperiod,boundedLipschitzDistance_self] at hp
  exact (lt_irrefl (0:ℝ)) hp

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis

/-- Full source translation-separation contract, in fact valid for every
finite nonzero positive measure without a regularity hypothesis on its density. -/
theorem translationOrbitSeparation (ν : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] (hν : ν ≠ 0) :
    Continuous (finiteMeasureTranslationDisplacement ν) ∧
    finiteMeasureTranslationDisplacement ν 0=0 ∧
    (∀ q, finiteMeasureTranslationDisplacement ν q ≤ ν.real univ*‖q‖) ∧
    (∀ s : ℝ, 0 < s → ∃ c : ℝ, 0 < c ∧ ∀ q : Spatial.EuclideanSpace3,
      s ≤ ‖q‖ → c ≤ finiteMeasureTranslationDisplacement ν q) :=
  ⟨finiteMeasureTranslationDisplacement_continuous ν,
    finiteMeasureTranslationDisplacement_zero ν,finiteMeasureTranslationDisplacement_bound ν,
    finiteMeasureTranslationDisplacement_separated ν hν⟩

theorem pekarReferenceDensityMeasure_ne_zero : fieldDensityMeasure StrongCoupling.Pekar.centeredField ≠ 0 := by
  intro hz
  have hm := fieldDensityMeasure_mass StrongCoupling.Pekar.centeredField
  rw [hz] at hm
  have hp := pekarChosenField_mass_pos
  change (0:ℝ)=‖StrongCoupling.Pekar.centeredField‖^2 at hm
  linarith only [hm,hp]

/-- The reference is the actual unnormalized phi-squared density measure. -/
theorem pekarTranslationOrbitSeparation :
    Continuous (finiteMeasureTranslationDisplacement (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) ∧
    (∀ q, finiteMeasureTranslationDisplacement (fieldDensityMeasure StrongCoupling.Pekar.centeredField) q ≤
      ‖StrongCoupling.Pekar.centeredField‖^2*‖q‖) ∧
    (∀ s : ℝ, 0 < s → ∃ c : ℝ, 0 < c ∧ ∀ q : Spatial.EuclideanSpace3,
      s ≤ ‖q‖ → c ≤ finiteMeasureTranslationDisplacement (fieldDensityMeasure StrongCoupling.Pekar.centeredField) q) := by
  refine ⟨finiteMeasureTranslationDisplacement_continuous _,?_,
    finiteMeasureTranslationDisplacement_separated _ pekarReferenceDensityMeasure_ne_zero⟩
  intro q
  simpa only [fieldDensityMeasure_mass] using
    finiteMeasureTranslationDisplacement_bound (fieldDensityMeasure StrongCoupling.Pekar.centeredField) q

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis

theorem exists_near_translate_of_orbit_lt (ref ν : Measure Spatial.EuclideanSpace3)
    (δ : ℝ) (hδ : 0 < δ) (hD : boundedLipschitzOrbitDistance ref ν < δ) :
    ∃ q : Spatial.EuclideanSpace3, boundedLipschitzDistance ν (translatedProbabilityMeasure q ref) < 2*δ := by
  by_contra hn
  have hlower : 2*δ ≤ boundedLipschitzOrbitDistance ref ν := by
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨q,rfl⟩
    exact le_of_not_gt (fun h => hn ⟨q,h⟩)
  linarith only [hlower,hD,hδ]

theorem exists_pekar_approximate_translate_radius (s : ℝ) (hs : 0 < s) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
      (q₀ q₁ : Spatial.EuclideanSpace3),
      boundedLipschitzDistance ν (translatedProbabilityMeasure q₀ (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) < 2*γ →
      boundedLipschitzDistance ν (translatedProbabilityMeasure q₁ (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) < 2*γ →
      dist q₁ q₀ < s := by
  obtain ⟨c,hc,hsep⟩ := pekarTranslationOrbitSeparation.2.2 s hs
  refine ⟨c/8,by positivity,?_⟩
  intro ν hν q₀ q₁ h₀ h₁
  let := hν
  by_contra hn
  have hnorm : s ≤ ‖q₁-q₀‖ := by simpa only [dist_eq_norm] using le_of_not_gt hn
  have hlo := hsep (q₁-q₀) hnorm
  have ht := boundedLipschitzDistance_triangle_finite
    (translatedProbabilityMeasure q₀ (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) ν
    (translatedProbabilityMeasure q₁ (fieldDensityMeasure StrongCoupling.Pekar.centeredField))
  rw [boundedLipschitzDistance_between_translates,
    boundedLipschitzDistance_symm (translatedProbabilityMeasure q₀ (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) ν] at ht
  nlinarith only [hlo,ht,h₀,h₁,hc]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

theorem exists_center_consistent_zero :
    ∃ C₀ r ε : ℝ, 0 < C₀ ∧ 0 < r ∧ 0 < ε ∧ ε ≤ 1 ∧ 2*C₀*ε < r/4 ∧
      ∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν],
        boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν < ε →
        ∃ b : Spatial.EuclideanSpace3, centerScoreMap ν b=0 ∧
          ∀ (q₀ : Spatial.EuclideanSpace3) (δ : ℝ), 0 < δ → δ ≤ ε →
            boundedLipschitzDistance ν (translatedProbabilityMeasure q₀ (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) < 2*δ →
            b ∈ Metric.closedBall q₀ (2*C₀*δ) ∧
            Tendsto (fun n : ℕ => (centerFixedPointMap ν)^[n] q₀) atTop (𝓝 b) ∧
            ∀ b' ∈ Metric.closedBall q₀ r, centerScoreMap ν b'=0 → b'=b := by
  obtain ⟨C₀,r,δ₀,hC₀,hr,hδ₀,hδone,hsmall,hlocal⟩ := exists_center_local_fixed_point
  obtain ⟨γ,hγ,hnear⟩ := exists_pekar_approximate_translate_radius (r/4) (by positivity)
  let ε : ℝ := min δ₀ γ
  have hε : 0 < ε := lt_min hδ₀ hγ
  have hεold : ε ≤ δ₀ := min_le_left _ _
  have hεγ : ε ≤ γ := min_le_right _ _
  have h2C : 0 ≤ 2*C₀ := by positivity
  have hsmallε : 2*C₀*ε < r/4 := (mul_le_mul_of_nonneg_left hεold h2C).trans_lt hsmall
  refine ⟨C₀,r,ε,hC₀,hr,hε,hεold.trans hδone,hsmallε,?_⟩
  intro ν hν horbit
  let := hν
  obtain ⟨qstar,hstar⟩ := exists_near_translate_of_orbit_lt (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν ε hε horbit
  obtain ⟨b,_,hz,_,huniq⟩ := hlocal ν qstar ε hε hεold hstar
  refine ⟨b,hz,?_⟩
  intro q₀ δ hδ hδε hclose
  obtain ⟨bδ,hbδ,hzδ,hlimδ,huniqδ⟩ := hlocal ν q₀ δ hδ (hδε.trans hεold) hclose
  have hsγ := hstar.trans_le (mul_le_mul_of_nonneg_left hεγ (by norm_num : (0:ℝ) ≤ 2))
  have hqγ := hclose.trans_le (mul_le_mul_of_nonneg_left (hδε.trans hεγ) (by norm_num : (0:ℝ) ≤ 2))
  have hq := hnear ν qstar q₀ hsγ hqγ
  have hdist : dist bδ q₀ ≤ 2*C₀*δ := hbδ
  have hrad := mul_le_mul_of_nonneg_left hδε h2C
  have ht := dist_triangle bδ q₀ qstar
  have hbig : bδ ∈ Metric.closedBall qstar r := by
    change dist bδ qstar ≤ r
    linarith only [ht,hdist,hrad,hsmallε,hq,hr]
  have he := huniq bδ hbig hzδ
  rw [←he]
  exact ⟨hbδ,hlimδ,huniqδ⟩

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

def CenterZeroProfile (C r ε : ℝ) (ν : Measure Spatial.EuclideanSpace3)
    (b : Spatial.EuclideanSpace3) : Prop :=
  centerScoreMap ν b=0 ∧ ∀ (q₀ : Spatial.EuclideanSpace3) (δ : ℝ), 0 < δ → δ ≤ ε →
    boundedLipschitzDistance ν (translatedProbabilityMeasure q₀ (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) < 2*δ →
    b ∈ Metric.closedBall q₀ (2*C*δ) ∧
    Tendsto (fun n : ℕ => (centerFixedPointMap ν)^[n] q₀) atTop (𝓝 b) ∧
    ∀ b' ∈ Metric.closedBall q₀ r, centerScoreMap ν b'=0 → b'=b

/-- These constants are selected once from the proved native existence result. -/
def collectiveCenterConstant : ℝ := Classical.choose exists_center_consistent_zero
def collectiveCenterLocalRadius : ℝ := Classical.choose (Classical.choose_spec exists_center_consistent_zero)
def collectiveCenterTubeRadius : ℝ := Classical.choose (Classical.choose_spec (Classical.choose_spec exists_center_consistent_zero))

theorem collectiveCenter_choice_spec :
    0 < collectiveCenterConstant ∧ 0 < collectiveCenterLocalRadius ∧ 0 < collectiveCenterTubeRadius ∧
    collectiveCenterTubeRadius ≤ 1 ∧ 2*collectiveCenterConstant*collectiveCenterTubeRadius < collectiveCenterLocalRadius/4 ∧
    ∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν],
      boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν < collectiveCenterTubeRadius →
      ∃ b, CenterZeroProfile collectiveCenterConstant collectiveCenterLocalRadius collectiveCenterTubeRadius ν b := by
  convert Classical.choose_spec (Classical.choose_spec (Classical.choose_spec exists_center_consistent_zero)) using 1 <;> rfl

def collectiveCenterTube : Set (Measure Spatial.EuclideanSpace3) :=
  {ν | IsFiniteMeasure ν ∧ boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν < collectiveCenterTubeRadius}

theorem collectiveCenter_zero_exists (ν : Measure Spatial.EuclideanSpace3) (h : ν ∈ collectiveCenterTube) :
    ∃ b, CenterZeroProfile collectiveCenterConstant collectiveCenterLocalRadius collectiveCenterTubeRadius ν b := by
  let := h.1
  exact collectiveCenter_choice_spec.2.2.2.2.2 ν h.2

def collectiveCenter (ν : Measure Spatial.EuclideanSpace3) : Spatial.EuclideanSpace3 := by
  classical
  exact if h : ν ∈ collectiveCenterTube then Classical.choose (collectiveCenter_zero_exists ν h) else 0

theorem collectiveCenter_spec (ν : Measure Spatial.EuclideanSpace3) (h : ν ∈ collectiveCenterTube) :
    CenterZeroProfile collectiveCenterConstant collectiveCenterLocalRadius collectiveCenterTubeRadius ν (collectiveCenter ν) := by
  rw [collectiveCenter,dite_eq_left h]
  exact Classical.choose_spec (collectiveCenter_zero_exists ν h)

theorem collectiveCenter_score_zero (ν : Measure Spatial.EuclideanSpace3) (h : ν ∈ collectiveCenterTube) :
    centerScoreMap ν (collectiveCenter ν)=0 := (collectiveCenter_spec ν h).1

theorem collectiveCenter_near_approximate (ν : Measure Spatial.EuclideanSpace3) (h : ν ∈ collectiveCenterTube)
    (q₀ : Spatial.EuclideanSpace3) (δ : ℝ) (hδ : 0 < δ) (hδε : δ ≤ collectiveCenterTubeRadius)
    (hclose : boundedLipschitzDistance ν (translatedProbabilityMeasure q₀ (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) < 2*δ) :
    dist (collectiveCenter ν) q₀ ≤ 2*collectiveCenterConstant*δ :=
  ((collectiveCenter_spec ν h).2 q₀ δ hδ hδε hclose).1

theorem collectiveCenter_iterates_tendsto (ν : Measure Spatial.EuclideanSpace3) (h : ν ∈ collectiveCenterTube)
    (q₀ : Spatial.EuclideanSpace3) (δ : ℝ) (hδ : 0 < δ) (hδε : δ ≤ collectiveCenterTubeRadius)
    (hclose : boundedLipschitzDistance ν (translatedProbabilityMeasure q₀ (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) < 2*δ) :
    Tendsto (fun n : ℕ => (centerFixedPointMap ν)^[n] q₀) atTop (𝓝 (collectiveCenter ν)) :=
  ((collectiveCenter_spec ν h).2 q₀ δ hδ hδε hclose).2.1

theorem collectiveCenter_unique_near (ν : Measure Spatial.EuclideanSpace3) (h : ν ∈ collectiveCenterTube)
    (q₀ : Spatial.EuclideanSpace3) (δ : ℝ) (hδ : 0 < δ) (hδε : δ ≤ collectiveCenterTubeRadius)
    (hclose : boundedLipschitzDistance ν (translatedProbabilityMeasure q₀ (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) < 2*δ)
    (b : Spatial.EuclideanSpace3) (hb : b ∈ Metric.closedBall q₀ collectiveCenterLocalRadius)
    (hz : centerScoreMap ν b=0) : b=collectiveCenter ν :=
  ((collectiveCenter_spec ν h).2 q₀ δ hδ hδε hclose).2.2 b hb hz

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis

theorem boundedLipschitzOrbitDistance_translate_le_finite (ref ν : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ref] [IsFiniteMeasure ν] (a : Spatial.EuclideanSpace3) :
    boundedLipschitzOrbitDistance ref (translatedProbabilityMeasure a ν) ≤ boundedLipschitzOrbitDistance ref ν := by
  change boundedLipschitzOrbitDistance ref (translatedProbabilityMeasure a ν) ≤
    sInf (Set.range (fun q : Spatial.EuclideanSpace3 => boundedLipschitzDistance ν (translatedProbabilityMeasure q ref)))
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨q,rfl⟩
  have h := boundedLipschitzOrbitDistance_le_finite ref (translatedProbabilityMeasure a ν) (a+q)
  have he := boundedLipschitzDistance_translate_finite ν (translatedProbabilityMeasure q ref) a
  rw [translatedProbabilityMeasure_comp] at he
  exact h.trans_eq he

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis

theorem boundedLipschitzOrbitDistance_translate_finite (ref ν : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ref] [IsFiniteMeasure ν] (a : Spatial.EuclideanSpace3) :
    boundedLipschitzOrbitDistance ref (translatedProbabilityMeasure a ν)=boundedLipschitzOrbitDistance ref ν := by
  apply le_antisymm (boundedLipschitzOrbitDistance_translate_le_finite ref ν a)
  have h := boundedLipschitzOrbitDistance_translate_le_finite ref (translatedProbabilityMeasure a ν) (-a)
  simpa only [translatedProbabilityMeasure_comp,neg_add_cancel,translatedProbabilityMeasure_zero] using h

theorem boundedLipschitzOrbitDistance_reference_translate_zero (ref : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ref] (a : Spatial.EuclideanSpace3) :
    boundedLipschitzOrbitDistance ref (translatedProbabilityMeasure a ref)=0 := by
  apply le_antisymm _ (boundedLipschitzOrbitDistance_nonneg_finite _ _)
  have h := boundedLipschitzOrbitDistance_le_finite ref (translatedProbabilityMeasure a ref) a
  simpa only [boundedLipschitzDistance_self] using h

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem collectiveCenterTube_translate (ν : Measure Spatial.EuclideanSpace3)
    (h : ν ∈ collectiveCenterTube) (a : Spatial.EuclideanSpace3) :
    translatedProbabilityMeasure a ν ∈ collectiveCenterTube := by
  have hν : IsFiniteMeasure ν := h.1
  let : IsFiniteMeasure ν := hν
  let : IsFiniteMeasure (fieldDensityMeasure StrongCoupling.Pekar.centeredField) := inferInstance
  have hclose : boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν < collectiveCenterTubeRadius := h.2
  have he : boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField)
      (translatedProbabilityMeasure a ν)=boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν :=
    boundedLipschitzOrbitDistance_translate_finite (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν a
  change IsFiniteMeasure (translatedProbabilityMeasure a ν) ∧
    boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField) (translatedProbabilityMeasure a ν) < collectiveCenterTubeRadius
  exact ⟨inferInstance,he.trans_lt hclose⟩

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem collectiveCenter_reference_translate (a : Spatial.EuclideanSpace3) :
    collectiveCenter (translatedProbabilityMeasure a (fieldDensityMeasure StrongCoupling.Pekar.centeredField))=a := by
  have hε := collectiveCenter_choice_spec.2.2.1
  have hr := collectiveCenter_choice_spec.2.1
  have hTube : translatedProbabilityMeasure a (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ∈ collectiveCenterTube := by
    refine ⟨inferInstance,?_⟩
    rw [boundedLipschitzOrbitDistance_reference_translate_zero]
    exact hε
  have hclose : boundedLipschitzDistance
      (translatedProbabilityMeasure a (fieldDensityMeasure StrongCoupling.Pekar.centeredField))
      (translatedProbabilityMeasure a (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) < 2*collectiveCenterTubeRadius := by
    rw [boundedLipschitzDistance_self]
    positivity
  have hself : a ∈ Metric.closedBall a collectiveCenterLocalRadius := by
    rw [Metric.mem_closedBall,dist_self]
    exact hr.le
  exact (collectiveCenter_unique_near _ hTube a collectiveCenterTubeRadius hε le_rfl hclose a hself
    (centerScoreMap_reference_translate_zero a)).symm

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

theorem centerScoreMap_translate (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
    (a q : Spatial.EuclideanSpace3) :
    centerScoreMap (translatedProbabilityMeasure a ν) (q+a)=centerScoreMap ν q := by
  ext i
  rw [centerScoreMap_apply,centerScoreMap_apply]
  change (∫ y, pekarTranslationScore i (y-(q+a)) ∂Measure.map (fun y => y+a) ν) =
    ∫ y, pekarTranslationScore i (y-q) ∂ν
  have hm : Measurable (fun y : Spatial.EuclideanSpace3 => y+a) :=
    (continuous_id.add continuous_const).measurable
  have hf : AEStronglyMeasurable (fun y => pekarTranslationScore i (y-(q+a)))
      (Measure.map (fun y => y+a) ν) :=
    ((pekarTranslationScore_contDiff i).continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  rw [integral_map (μ := ν) hm.aemeasurable hf]
  apply integral_congr_ae
  filter_upwards [] with y
  apply congrArg (pekarTranslationScore i)
  abel

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem collectiveCenter_translate (ν : Measure Spatial.EuclideanSpace3)
    (h : ν ∈ collectiveCenterTube) (a : Spatial.EuclideanSpace3) :
    collectiveCenter (translatedProbabilityMeasure a ν)=collectiveCenter ν+a := by
  let := h.1
  have hTube := collectiveCenterTube_translate ν h a
  have hε := collectiveCenter_choice_spec.2.2.1
  have hr := collectiveCenter_choice_spec.2.1
  have hsmall := collectiveCenter_choice_spec.2.2.2.2.1
  obtain ⟨q₀,hnear⟩ := exists_near_translate_of_orbit_lt (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν
    collectiveCenterTubeRadius hε h.2
  have hshift := boundedLipschitzDistance_translate_finite ν
    (translatedProbabilityMeasure q₀ (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) a
  rw [translatedProbabilityMeasure_comp,add_comm a q₀] at hshift
  have hnearShift := hshift.trans_lt hnear
  have hb := collectiveCenter_near_approximate ν h q₀ collectiveCenterTubeRadius hε le_rfl hnear
  have hball : collectiveCenter ν+a ∈ Metric.closedBall (q₀+a) collectiveCenterLocalRadius := by
    change dist (collectiveCenter ν+a) (q₀+a) ≤ collectiveCenterLocalRadius
    rw [dist_add_right]
    linarith only [hb,hsmall,hr]
  have hzero : centerScoreMap (translatedProbabilityMeasure a ν) (collectiveCenter ν+a)=0 := by
    rw [centerScoreMap_translate,collectiveCenter_score_zero ν h]
  exact (collectiveCenter_unique_near _ hTube (q₀+a) collectiveCenterTubeRadius hε le_rfl hnearShift
    (collectiveCenter ν+a) hball hzero).symm

end Spatial.Analysis

end
end
