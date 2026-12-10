import ExcitationLowerBound.Center.Geometry.CenterFixedPointMap
import ExcitationLowerBound.Center.Geometry.PekarScoreShiftDerivative
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Probability.EmpiricalDistanceContinuity

/-!
# Finite Measure Translation Lower
-/

section

noncomputable section
open MeasureTheory Set
open scoped NNReal
namespace Spatial.Analysis

theorem exists_center_local_contraction_data :
    ∃ C₀ r δ₀ : ℝ, 0 < C₀ ∧ 0 < r ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 2*C₀*δ₀ < r/4 ∧
      ∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
        (q₀ : Spatial.EuclideanSpace3) (δ : ℝ), 0 < δ → δ ≤ δ₀ →
        boundedLipschitzDistance ν (translatedProbabilityMeasure q₀ (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) < 2*δ →
        ‖centerScoreMap ν q₀‖ ≤ C₀*δ ∧
        LipschitzOnWith (1/4) (centerFixedPointMap ν) (Metric.closedBall q₀ r) ∧
        MapsTo (centerFixedPointMap ν) (Metric.closedBall q₀ (2*C₀*δ)) (Metric.closedBall q₀ (2*C₀*δ)) := by
  obtain ⟨C₀,hC₀,hF₀⟩ := centerScoreMap_initial_constant
  obtain ⟨C₁,hC₁,hA⟩ := centerResponseOperator_near_reference_constant
  obtain ⟨r,δ₀,hr,hδ₀,hδone,hCr,hCδ,hsmall⟩ := exists_center_contraction_parameters C₀ C₁ hC₀.le hC₁.le
  refine ⟨C₀,r,δ₀,hC₀,hr,hδ₀,hδone,hsmall,?_⟩
  intro ν hν q₀ δ hδ hδbound hclose
  let := hν
  have hF := hF₀ ν q₀ δ hδ hclose
  have hquarter (x : Spatial.EuclideanSpace3) (hx : x ∈ Metric.closedBall q₀ r) :
      ‖1-centerResponseOperator ν x‖ ≤ (1/4:ℝ) := by
    rw [norm_sub_rev]
    have h := hA ν q₀ x δ hδ (hδbound.trans hδone) hclose
    have hxr : dist x q₀ ≤ r := hx
    have hs := mul_le_mul_of_nonneg_left hxr hC₁.le
    have hd := mul_le_mul_of_nonneg_left hδbound hC₁.le
    nlinarith only [h,hs,hd,hCr,hCδ]
  have hLip : LipschitzOnWith (1/4) (centerFixedPointMap ν) (Metric.closedBall q₀ r) := by
    apply (convex_closedBall q₀ r).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun x _ => (centerFixedPointMap_hasFDerivAt ν x).hasFDerivWithinAt)
    intro x hx
    exact_mod_cast hquarter x hx
  refine ⟨hF,hLip,?_⟩
  have hrad : 2*C₀*δ ≤ r := by
    have h := mul_le_mul_of_nonneg_left hδbound (show 0 ≤ 2*C₀ by positivity)
    linarith only [h,hsmall,hr]
  have hbase : q₀ ∈ Metric.closedBall q₀ r := by
    rw [Metric.mem_closedBall,dist_self]
    exact hr.le
  intro x hx
  have hxsmall : dist x q₀ ≤ 2*C₀*δ := hx
  have hxbig : x ∈ Metric.closedBall q₀ r := hxsmall.trans hrad
  have hdist := hLip.dist_le_mul x hxbig q₀ hbase
  have he : centerFixedPointMap ν q₀-q₀=centerScoreMap ν q₀ := by
    dsimp only [centerFixedPointMap]
    abel
  have hbaseDist : dist (centerFixedPointMap ν q₀) q₀ ≤ C₀*δ := by
    rw [dist_eq_norm,he]
    exact hF
  have ht := dist_triangle (centerFixedPointMap ν x) (centerFixedPointMap ν q₀) q₀
  change dist (centerFixedPointMap ν x) q₀ ≤ 2*C₀*δ
  change dist (centerFixedPointMap ν x) (centerFixedPointMap ν q₀) ≤ (1/4:ℝ)*dist x q₀ at hdist
  nlinarith only [ht,hdist,hbaseDist,hxsmall,mul_pos hC₀ hδ]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set Filter
open scoped NNReal Topology
namespace Spatial.Analysis

theorem exists_center_local_fixed_point :
    ∃ C₀ r δ₀ : ℝ, 0 < C₀ ∧ 0 < r ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧ 2*C₀*δ₀ < r/4 ∧
      ∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
        (q₀ : Spatial.EuclideanSpace3) (δ : ℝ), 0 < δ → δ ≤ δ₀ →
        boundedLipschitzDistance ν (translatedProbabilityMeasure q₀ (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) < 2*δ →
        ∃ b ∈ Metric.closedBall q₀ (2*C₀*δ), centerScoreMap ν b=0 ∧
          Tendsto (fun n : ℕ => (centerFixedPointMap ν)^[n] q₀) atTop (𝓝 b) ∧
          ∀ b' ∈ Metric.closedBall q₀ r, centerScoreMap ν b'=0 → b'=b := by
  obtain ⟨C₀,r,δ₀,hC₀,hr,hδ₀,hδone,hsmall,hdata⟩ := exists_center_local_contraction_data
  refine ⟨C₀,r,δ₀,hC₀,hr,hδ₀,hδone,hsmall,?_⟩
  intro ν hν q₀ δ hδ hδbound hclose
  let := hν
  obtain ⟨_,hLip,hMaps⟩ := hdata ν q₀ δ hδ hδbound hclose
  let S := Metric.closedBall q₀ (2*C₀*δ)
  have hrad : 2*C₀*δ ≤ r := by
    have h := mul_le_mul_of_nonneg_left hδbound (show 0 ≤ 2*C₀ by positivity)
    linarith only [h,hsmall,hr]
  have hsub : S ⊆ Metric.closedBall q₀ r := Metric.closedBall_subset_closedBall hrad
  have hcomplete : IsComplete S := Metric.isClosed_closedBall.isComplete
  have hstart : q₀ ∈ S := by
    rw [Metric.mem_closedBall,dist_self]
    positivity
  have hcontract : ContractingWith (1/4) (hMaps.restrict (centerFixedPointMap ν) S S) := by
    refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (centerFixedPointMap ν x) (centerFixedPointMap ν y) ≤ (1/4:ℝ)*dist (x:Spatial.EuclideanSpace3) (y:Spatial.EuclideanSpace3)
    exact hLip.dist_le_mul x (hsub x.property) y (hsub y.property)
  obtain ⟨b,hb,hfix,hlim,_⟩ := ContractingWith.exists_fixedPoint' hcomplete hMaps hcontract hstart
    (edist_ne_top q₀ (centerFixedPointMap ν q₀))
  have hzero := (centerFixedPointMap_fixed_iff ν b).mp hfix.eq
  refine ⟨b,hb,hzero,hlim,?_⟩
  intro b' hb' hz'
  have ht := hLip.dist_le_mul b' hb' b (hsub hb)
  rw [(centerFixedPointMap_fixed_iff ν b').mpr hz',hfix.eq] at ht
  change dist b' b ≤ (1/4:ℝ)*dist b' b at ht
  exact dist_eq_zero.mp (by linarith only [ht,dist_nonneg (x := b') (y := b)])

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis

def finiteMeasureTranslationDisplacement (ν : Measure Spatial.EuclideanSpace3)
    (q : Spatial.EuclideanSpace3) : ℝ :=
  boundedLipschitzDistance ν (translatedProbabilityMeasure q ν)

theorem finiteMeasureTranslationDisplacement_nonneg (ν : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] (q : Spatial.EuclideanSpace3) :
    0 ≤ finiteMeasureTranslationDisplacement ν q := boundedLipschitzDistance_nonneg_finite _ _

theorem finiteMeasureTranslationDisplacement_zero (ν : Measure Spatial.EuclideanSpace3) :
    finiteMeasureTranslationDisplacement ν 0=0 := by
  rw [finiteMeasureTranslationDisplacement,translatedProbabilityMeasure_zero,boundedLipschitzDistance_self]

theorem finiteMeasureTranslationDisplacement_increment (ν : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] (q r : Spatial.EuclideanSpace3) :
    |finiteMeasureTranslationDisplacement ν q-finiteMeasureTranslationDisplacement ν r| ≤
      ν.real univ*dist q r := by
  have h := boundedLipschitzDistance_reverse_triangle_finite
    (translatedProbabilityMeasure q ν) (translatedProbabilityMeasure r ν) ν
  rw [boundedLipschitzDistance_symm (translatedProbabilityMeasure q ν) ν,
    boundedLipschitzDistance_symm (translatedProbabilityMeasure r ν) ν] at h
  exact h.trans (boundedLipschitzDistance_translates_bound ν q r)

theorem finiteMeasureTranslationDisplacement_lipschitz (ν : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] :
    LipschitzWith ⟨ν.real univ,(show 0 ≤ (ν univ).toReal from ENNReal.toReal_nonneg)⟩
      (finiteMeasureTranslationDisplacement ν) := by
  apply LipschitzWith.of_dist_le_mul
  intro q r
  change |finiteMeasureTranslationDisplacement ν q-finiteMeasureTranslationDisplacement ν r| ≤
    ν.real univ*dist q r
  exact finiteMeasureTranslationDisplacement_increment ν q r

theorem finiteMeasureTranslationDisplacement_continuous (ν : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] : Continuous (finiteMeasureTranslationDisplacement ν) :=
  (finiteMeasureTranslationDisplacement_lipschitz ν).continuous

theorem finiteMeasureTranslationDisplacement_bound (ν : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] (q : Spatial.EuclideanSpace3) :
    finiteMeasureTranslationDisplacement ν q ≤ ν.real univ*‖q‖ := by
  have h := finiteMeasureTranslationDisplacement_increment ν q 0
  rw [finiteMeasureTranslationDisplacement_zero,sub_zero,
    abs_of_nonneg (finiteMeasureTranslationDisplacement_nonneg ν q),dist_zero_right] at h
  exact h

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem boundedLipschitzDistance_between_translates (ν : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] (q r : Spatial.EuclideanSpace3) :
    boundedLipschitzDistance (translatedProbabilityMeasure q ν) (translatedProbabilityMeasure r ν) =
      finiteMeasureTranslationDisplacement ν (r-q) := by
  have h := boundedLipschitzDistance_translate_finite (translatedProbabilityMeasure q ν)
    (translatedProbabilityMeasure r ν) (-q)
  rw [translatedProbabilityMeasure_comp,translatedProbabilityMeasure_comp,neg_add_cancel,
    translatedProbabilityMeasure_zero] at h
  have he : -q+r=r-q := by abel
  rw [he] at h
  exact h.symm

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

/-- A bounded monotone one-Lipschitz coordinate test. -/
def centeredUnitClip (t : ℝ) : ℝ := max (-1) (min 1 t)

theorem centeredUnitClip_lipschitz : LipschitzWith 1 centeredUnitClip :=
  (LipschitzWith.id.const_min 1).const_max (-1)

theorem centeredUnitClip_monotone : Monotone centeredUnitClip := by
  intro s t h
  exact max_le_max le_rfl (min_le_min le_rfl h)

theorem centeredUnitClip_abs_le (t : ℝ) : |centeredUnitClip t| ≤ 1 := by
  apply abs_le.mpr
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem centeredUnitClip_eq (t : ℝ) (hl : -1 ≤ t) (hu : t ≤ 1) : centeredUnitClip t=t := by
  rw [centeredUnitClip,min_eq_right hu,max_eq_right hl]

theorem centeredUnitClip_increment_nonneg (t a : ℝ) (ha : 0 ≤ a) :
    0 ≤ centeredUnitClip (t+a)-centeredUnitClip t :=
  sub_nonneg.mpr (centeredUnitClip_monotone (le_add_of_nonneg_right ha))

theorem centeredUnitClip_increment_lower (t a : ℝ)
    (hl : -(1/2:ℝ) ≤ t) (hu : t ≤ (1/2:ℝ)) :
    min a (1/2) ≤ centeredUnitClip (t+a)-centeredUnitClip t := by
  rw [centeredUnitClip_eq t (by linarith) (by linarith)]
  have h1 : t+min a (1/2) ≤ 1 := by linarith only [hu,min_le_right a (1/2:ℝ)]
  have h2 : t+min a (1/2) ≤ t+a := add_le_add le_rfl (min_le_left _ _)
  have h3 := (le_min h1 h2).trans (le_max_right (-1:ℝ) (min 1 (t+a)))
  change min a (1/2) ≤ max (-1) (min 1 (t+a))-t
  linarith only [h3]

end Spatial.Analysis

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace Spatial.Analysis

def clippedProjectionCoordinate (R : ℝ) (v x : Spatial.EuclideanSpace3) : ℝ :=
  ⟪v,x⟫_ℝ/(2*R)

def clippedProjectionValue (R : ℝ) (v x : Spatial.EuclideanSpace3) : ℝ :=
  (1/2)*centeredUnitClip (clippedProjectionCoordinate R v x)

theorem clippedProjectionCoordinate_lipschitz (R : ℝ) (hR : 1 ≤ R)
    (v : Spatial.EuclideanSpace3) (hv : ‖v‖ ≤ 1) : LipschitzWith 1 (clippedProjectionCoordinate R v) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change |clippedProjectionCoordinate R v x-clippedProjectionCoordinate R v y| ≤ 1*dist x y
  rw [one_mul,clippedProjectionCoordinate,clippedProjectionCoordinate,←sub_div,abs_div,
    abs_of_pos (by linarith : 0 < 2*R)]
  apply (div_le_iff₀ (by linarith : 0 < 2*R)).mpr
  have hi : |⟪v,x⟫_ℝ-⟪v,y⟫_ℝ| ≤ dist x y := by
    calc
      _ = |⟪v,x-y⟫_ℝ| := by rw [inner_sub_right]
      _ ≤ ‖v‖*‖x-y‖ := abs_real_inner_le_norm _ _
      _ ≤ 1*‖x-y‖ := mul_le_mul_of_nonneg_right hv (norm_nonneg _)
      _ = _ := by rw [one_mul,dist_eq_norm]
  nlinarith [dist_nonneg (x := x) (y := y)]

theorem clippedProjectionValue_lipschitz (R : ℝ) (hR : 1 ≤ R)
    (v : Spatial.EuclideanSpace3) (hv : ‖v‖ ≤ 1) : LipschitzWith (1/2) (clippedProjectionValue R v) := by
  have hc := centeredUnitClip_lipschitz.comp (clippedProjectionCoordinate_lipschitz R hR v hv)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change |(1/2)*centeredUnitClip (clippedProjectionCoordinate R v x)-
    (1/2)*centeredUnitClip (clippedProjectionCoordinate R v y)| ≤ (1/2:ℝ)*dist x y
  rw [←mul_sub,abs_mul,abs_of_pos (by norm_num : 0 < (1/2:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hh := hc.dist_le_mul x y
  simp only [Real.dist_eq,NNReal.coe_one,one_mul,Function.comp_apply] at hh
  convert hh using 1

def clippedProjectionTest (R : ℝ) (hR : 1 ≤ R) (v : Spatial.EuclideanSpace3)
    (hv : ‖v‖ ≤ 1) : BoundedLipschitzTest where
  toFun := clippedProjectionValue R v
  amplitude := 1/2
  slope := 1/2
  budget := by norm_num
  value_bound := fun x => by
    change |(1/2)*centeredUnitClip (clippedProjectionCoordinate R v x)| ≤ (1/2:ℝ)
    rw [abs_mul,abs_of_pos (by norm_num : 0 < (1/2:ℝ))]
    exact (mul_le_mul_of_nonneg_left (centeredUnitClip_abs_le _) (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq (mul_one _)
  lipschitz := clippedProjectionValue_lipschitz R hR v hv

theorem clippedProjectionCoordinate_add (R : ℝ) (v x q : Spatial.EuclideanSpace3) :
    clippedProjectionCoordinate R v (x+q)=
      clippedProjectionCoordinate R v x+clippedProjectionCoordinate R v q := by
  simp only [clippedProjectionCoordinate,inner_add_right,add_div]

theorem clippedProjectionValue_increment_nonneg (R : ℝ) (v x q : Spatial.EuclideanSpace3)
    (hq : 0 ≤ clippedProjectionCoordinate R v q) :
    0 ≤ clippedProjectionValue R v (x+q)-clippedProjectionValue R v x := by
  unfold clippedProjectionValue
  rw [clippedProjectionCoordinate_add,←mul_sub]
  exact mul_nonneg (by norm_num) (centeredUnitClip_increment_nonneg _ _ hq)

theorem clippedProjectionValue_increment_lower (R : ℝ) (v x q : Spatial.EuclideanSpace3)
    (hx : |clippedProjectionCoordinate R v x| ≤ (1/2:ℝ)) :
    (1/2)*min (clippedProjectionCoordinate R v q) (1/2) ≤
      clippedProjectionValue R v (x+q)-clippedProjectionValue R v x := by
  unfold clippedProjectionValue
  rw [clippedProjectionCoordinate_add,←mul_sub]
  exact mul_le_mul_of_nonneg_left (centeredUnitClip_increment_lower _ _ (abs_le.mp hx).1
    (abs_le.mp hx).2) (by norm_num)

end Spatial.Analysis

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace Spatial.Analysis

def translationUnitDirection (q : Spatial.EuclideanSpace3) : Spatial.EuclideanSpace3 := ‖q‖⁻¹ • q

theorem translationUnitDirection_norm (q : Spatial.EuclideanSpace3) (hq : q ≠ 0) :
    ‖translationUnitDirection q‖=1 := by
  rw [translationUnitDirection,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq)]

theorem translationUnitDirection_inner (q : Spatial.EuclideanSpace3) (hq : q ≠ 0) :
    ⟪translationUnitDirection q,q⟫_ℝ=‖q‖ := by
  rw [translationUnitDirection,real_inner_smul_left,real_inner_self_eq_norm_sq]
  calc
    _ = (‖q‖⁻¹*‖q‖)*‖q‖ := by ring
    _ = _ := by rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq),one_mul]

theorem clippedProjectionCoordinate_direction (R : ℝ) (q : Spatial.EuclideanSpace3) (hq : q ≠ 0) :
    clippedProjectionCoordinate R (translationUnitDirection q) q=‖q‖/(2*R) := by
  rw [clippedProjectionCoordinate,translationUnitDirection_inner q hq]

theorem clippedProjectionCoordinate_ball (R : ℝ) (hR : 0 < R)
    (q : Spatial.EuclideanSpace3) (hq : q ≠ 0) (x : Spatial.EuclideanSpace3)
    (hx : x ∈ Metric.closedBall (0 : Spatial.EuclideanSpace3) R) :
    |clippedProjectionCoordinate R (translationUnitDirection q) x| ≤ (1/2:ℝ) := by
  have hxn : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall,dist_zero_right] using hx
  have hi := abs_real_inner_le_norm (translationUnitDirection q) x
  rw [translationUnitDirection_norm q hq,one_mul] at hi
  rw [clippedProjectionCoordinate,abs_div,abs_of_pos (by positivity : 0 < 2*R)]
  apply (div_le_iff₀ (by positivity : 0 < 2*R)).mpr
  linarith only [hi,hxn]

theorem clippedProjectionValue_direction_nonneg (R : ℝ) (hR : 0 < R)
    (q : Spatial.EuclideanSpace3) (hq : q ≠ 0) (x : Spatial.EuclideanSpace3) :
    0 ≤ clippedProjectionValue R (translationUnitDirection q) (x+q)-
      clippedProjectionValue R (translationUnitDirection q) x := by
  apply clippedProjectionValue_increment_nonneg
  rw [clippedProjectionCoordinate_direction R q hq]
  exact div_nonneg (norm_nonneg _) (by positivity)

theorem clippedProjectionValue_direction_lower (R : ℝ) (hR : 0 < R) (s : ℝ)
    (q : Spatial.EuclideanSpace3) (hq : q ≠ 0) (hs : s ≤ ‖q‖)
    (x : Spatial.EuclideanSpace3) (hx : x ∈ Metric.closedBall (0 : Spatial.EuclideanSpace3) R) :
    (1/2)*min (s/(2*R)) (1/2) ≤ clippedProjectionValue R (translationUnitDirection q) (x+q)-
      clippedProjectionValue R (translationUnitDirection q) x := by
  have h := clippedProjectionValue_increment_lower R (translationUnitDirection q) x q
    (clippedProjectionCoordinate_ball R hR q hq x hx)
  rw [clippedProjectionCoordinate_direction R q hq] at h
  exact (mul_le_mul_of_nonneg_left
    (min_le_min (div_le_div_of_nonneg_right hs (by positivity : 0 ≤ 2*R)) le_rfl)
    (by norm_num : (0:ℝ) ≤ 1/2)).trans h

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis

/-- A nonnegative translation increment on a set of positive mass detects the
original shared-budget BL distance. Integrability is derived from the test. -/
theorem boundedLipschitzDistance_translation_lower_of_increment
    (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
    (f : BoundedLipschitzTest) (q : Spatial.EuclideanSpace3)
    (S : Set Spatial.EuclideanSpace3) (hS : MeasurableSet S) (c : ℝ)
    (hinc : ∀ x, 0 ≤ f (x+q)-f x)
    (hlower : ∀ x ∈ S, c ≤ f (x+q)-f x) :
    c*ν.real S ≤ boundedLipschitzDistance ν (translatedProbabilityMeasure q ν) := by
  have hiq : Integrable (fun x => f (x+q)) ν := (f.translate q).integrable_finite ν
  have hi := f.integrable_finite ν
  have hm : (∫ x, f x ∂translatedProbabilityMeasure q ν) = ∫ x, f (x+q) ∂ν := by
    change (∫ x, f x ∂Measure.map (fun x => x+q) ν)=_
    exact integral_map (continuous_id.add continuous_const).measurable.aemeasurable
      f.lipschitz.continuous.aestronglyMeasurable
  have he : (∫ x, f (x+q)-f x ∂ν)=
      (∫ x, f x ∂translatedProbabilityMeasure q ν)-(∫ x, f x ∂ν) := by
    rw [integral_sub hiq hi,hm]
  have hmono : (∫ x, S.indicator (fun _ => c) x ∂ν) ≤ ∫ x, f (x+q)-f x ∂ν := by
    apply integral_mono_ae ((integrable_const c).indicator hS) (hiq.sub hi)
    filter_upwards [] with x
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      exact hlower x hx
    · rw [indicator_of_notMem hx]
      exact hinc x
  rw [integral_indicator_const c hS,smul_eq_mul] at hmono
  calc
    c*ν.real S = ν.real S*c := mul_comm _ _
    _ ≤ ∫ x, f (x+q)-f x ∂ν := hmono
    _ ≤ |∫ x, f (x+q)-f x ∂ν| := le_abs_self _
    _ = |(∫ x, f x ∂ν)-(∫ x, f x ∂translatedProbabilityMeasure q ν)| := by rw [he,abs_sub_comm]
    _ ≤ _ := boundedLipschitzDistance_test_le_finite ν (translatedProbabilityMeasure q ν) f

end Spatial.Analysis

end
end
