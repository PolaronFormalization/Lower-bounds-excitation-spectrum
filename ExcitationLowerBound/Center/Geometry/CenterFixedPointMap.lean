import Mathlib.Basic.Real.Basic
import ExcitationLowerBound.Center.Geometry.CenterScoreMap
import ExcitationLowerBound.Center.Geometry.PekarScoreShiftDerivative
import ExcitationLowerBound.Center.Geometry.SmoothRieszDensityIdentification
import StrongCoupling.Analysis.Sobolev.Derivatives
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Probability.FiniteBoundedLipschitzDistance

/-!
# Center Fixed Point Map
-/

section

noncomputable section
open MeasureTheory Filter Set
namespace Spatial.Analysis

/-- Literal response integral of the original score derivative. -/
def centerResponseOperator (ν : Measure Spatial.EuclideanSpace3) (q : Spatial.EuclideanSpace3) :
    Spatial.EuclideanSpace3 →L[ℝ] Spatial.EuclideanSpace3 :=
  ∫ y, fderiv ℝ pekarTranslationScoreVector (y-q) ∂ν

theorem integrable_centerResponseOperator (ν : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] (q : Spatial.EuclideanSpace3) :
    Integrable (fun y => fderiv ℝ pekarTranslationScoreVector (y-q)) ν := by
  obtain ⟨C,_,hb⟩ := exists_pekarTranslationScoreVector_fderiv_bound
  apply (integrable_const C).mono'
    ((pekarTranslationScoreVector_contDiff.continuous_fderiv (by simp)).comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable
  exact Eventually.of_forall (fun y => hb (y-q))

theorem centerScoreMap_hasFDerivAt (ν : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] (q : Spatial.EuclideanSpace3) :
    HasFDerivAt (centerScoreMap ν) (-centerResponseOperator ν q) q := by
  obtain ⟨C,_,hb⟩ := exists_pekarTranslationScoreVector_fderiv_bound
  have hm (x : Spatial.EuclideanSpace3) :
      AEStronglyMeasurable (fun y => pekarTranslationScoreVector (y-x)) ν :=
    (pekarTranslationScoreVector_contDiff.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  have hd : AEStronglyMeasurable (fun y => -fderiv ℝ pekarTranslationScoreVector (y-q)) ν :=
    (integrable_centerResponseOperator ν q).neg.aestronglyMeasurable
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := ν) (𝕜 := ℝ)
    (F := fun x y => pekarTranslationScoreVector (y-x))
    (F' := fun x y => -fderiv ℝ pekarTranslationScoreVector (y-x))
    (bound := fun _ => C) (s := Set.univ) (x₀ := q) Filter.univ_mem
    (Eventually.of_forall hm) (integrable_pekarTranslationScoreVector_shift ν q) hd
    (Eventually.of_forall (fun y x _ => by simpa only [norm_neg] using hb (y-x)))
    (integrable_const C) (Eventually.of_forall (fun y x _ => pekarTranslationScoreVector_shift_hasFDerivAt y x))
  have he : HasFDerivAt (centerScoreMap ν)
      (∫ y, -fderiv ℝ pekarTranslationScoreVector (y-q) ∂ν) q := by
    convert h using 1; rfl
  simpa only [integral_neg,centerResponseOperator] using he

theorem centerScoreMap_fderiv (ν : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] (q : Spatial.EuclideanSpace3) :
    fderiv ℝ (centerScoreMap ν) q = -centerResponseOperator ν q :=
  (centerScoreMap_hasFDerivAt ν q).fderiv

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

theorem pekarTranslationScoreVector_fderiv_entry (y : Spatial.EuclideanSpace3) (i j : Fin 3) :
    fderiv ℝ pekarTranslationScoreVector y (momentumAxis j) i =
      StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] (pekarTranslationScore i) y := by
  let E : Spatial.EuclideanSpace3 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i
  have hE (v : Spatial.EuclideanSpace3) : E v=v i := by
    simp only [E,PiLp.proj_apply]
  have he : (fun x => E (pekarTranslationScoreVector x))=pekarTranslationScore i := by
    funext x
    rw [hE,pekarTranslationScoreVector_apply]
  have hd := E.hasFDerivAt.comp y
    (((pekarTranslationScoreVector_contDiff.differentiable (by simp)) y).hasFDerivAt)
  change HasFDerivAt (fun x => E (pekarTranslationScoreVector x))
    (E.comp (fderiv ℝ pekarTranslationScoreVector y)) y at hd
  rw [he] at hd
  have h := congrArg (fun A : Spatial.EuclideanSpace3 →L[ℝ] ℝ => A (momentumAxis j)) hd.fderiv
  simp only [ContinuousLinearMap.comp_apply] at h
  rw [hE] at h
  change fderiv ℝ pekarTranslationScoreVector y (momentumAxis j) i =
    fderiv ℝ (pekarTranslationScore i) y (momentumAxis j)
  exact h.symm

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
namespace Spatial.Analysis

theorem centerResponseOperator_entry (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
    (q : Spatial.EuclideanSpace3) (i j : Fin 3) :
    centerResponseOperator ν q (momentumAxis j) i =
      ∫ y, StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] (pekarTranslationScore i) (y-q) ∂ν := by
  let E : Spatial.EuclideanSpace3 →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i
  let Q : (Spatial.EuclideanSpace3 →L[ℝ] Spatial.EuclideanSpace3) →L[ℝ] ℝ :=
    E.comp (ContinuousLinearMap.apply ℝ Spatial.EuclideanSpace3 (momentumAxis j))
  change Q (∫ y, fderiv ℝ pekarTranslationScoreVector (y-q) ∂ν) = _
  rw [←Q.integral_comp_comm (integrable_centerResponseOperator ν q)]
  apply integral_congr_ae
  filter_upwards [] with y
  change fderiv ℝ pekarTranslationScoreVector (y-q) (momentumAxis j) i = _
  exact pekarTranslationScoreVector_fderiv_entry (y-q) i j

end Spatial.Analysis

end
end

section

noncomputable section
open scoped BigOperators
namespace Spatial.Analysis

theorem spatialOperator_norm_le_sum_entries
    (A : Spatial.EuclideanSpace3 →L[ℝ] Spatial.EuclideanSpace3) :
    ‖A‖ ≤ ∑ j : Fin 3, ∑ i : Fin 3, |A (momentumAxis j) i| := by
  exact (spatialAxis_clm_norm_le_sum A).trans
    (Finset.sum_le_sum (fun j _ => spatial_norm_le_sum_abs (A (momentumAxis j))))

theorem spatialOperator_ext_axes
    (A B : Spatial.EuclideanSpace3 →L[ℝ] Spatial.EuclideanSpace3)
    (h : ∀ j : Fin 3, A (momentumAxis j)=B (momentumAxis j)) : A=B := by
  apply ContinuousLinearMap.ext
  intro x
  have hx := congrArg A (spatialAxis_expansion x)
  have hy := congrArg B (spatialAxis_expansion x)
  rw [←hx,←hy]
  simp only [map_sum,map_smul,h]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis

theorem centerResponseOperator_BL_constant :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ν σ : Measure Spatial.EuclideanSpace3)
      [IsFiniteMeasure ν] [IsFiniteMeasure σ] (q : Spatial.EuclideanSpace3),
      ‖centerResponseOperator ν q-centerResponseOperator σ q‖ ≤ K*boundedLipschitzDistance ν σ := by
  choose K hK hb using pekarTranslationScore_first_BL_constant
  refine ⟨∑ j : Fin 3, ∑ i : Fin 3, K i j,
    Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun i _ => hK i j)),?_⟩
  intro ν σ hν hσ q
  let := hν
  let := hσ
  calc
    _ ≤ ∑ j : Fin 3, ∑ i : Fin 3, |(centerResponseOperator ν q-centerResponseOperator σ q) (momentumAxis j) i| :=
      spatialOperator_norm_le_sum_entries _
    _ ≤ ∑ j : Fin 3, ∑ i : Fin 3, K i j*boundedLipschitzDistance ν σ := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro i _
      change |centerResponseOperator ν q (momentumAxis j) i-centerResponseOperator σ q (momentumAxis j) i| ≤ _
      rw [centerResponseOperator_entry,centerResponseOperator_entry]
      exact hb i j ν σ q
    _ = _ := by simp only [Finset.sum_mul]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped NNReal
namespace Spatial.Analysis

theorem integrable_bounded_lipschitz_shift (g : Spatial.EuclideanSpace3 → ℝ)
    (A L : ℝ≥0) (hA : ∀ x, |g x| ≤ A) (hL : LipschitzWith L g)
    (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] (q : Spatial.EuclideanSpace3) :
    Integrable (fun y => g (y-q)) ν := by
  apply (integrable_const (A:ℝ)).mono'
    (hL.continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  filter_upwards [] with y
  rw [Real.norm_eq_abs]
  exact hA (y-q)

theorem integral_bounded_lipschitz_parameter_shift (g : Spatial.EuclideanSpace3 → ℝ)
    (A L : ℝ≥0) (hA : ∀ x, |g x| ≤ A) (hL : LipschitzWith L g)
    (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] (q r : Spatial.EuclideanSpace3) :
    |(∫ y, g (y-q) ∂ν)-(∫ y, g (y-r) ∂ν)| ≤ (L:ℝ)*ν.real Set.univ*dist q r := by
  rw [←integral_sub (integrable_bounded_lipschitz_shift g A L hA hL ν q)
    (integrable_bounded_lipschitz_shift g A L hA hL ν r)]
  have hp (y : Spatial.EuclideanSpace3) : ‖g (y-q)-g (y-r)‖ ≤ (L:ℝ)*dist q r := by
    rw [Real.norm_eq_abs]
    simpa only [Real.dist_eq,dist_sub_left] using hL.dist_le_mul (y-q) (y-r)
  have h := norm_integral_le_of_norm_le_const (μ := ν) (Eventually.of_forall hp)
  rw [Real.norm_eq_abs] at h
  exact h.trans_eq (by ring)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators
namespace Spatial.Analysis

theorem centerResponseOperator_parameter_constant :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
      (q r : Spatial.EuclideanSpace3),
      ‖centerResponseOperator ν q-centerResponseOperator ν r‖ ≤ K*ν.real Set.univ*dist q r := by
  choose A hA hAb using (fun i j : Fin 3 => pekarTranslationScore_word_bounded i [j] (by simp))
  choose L hL using exists_pekarTranslationScore_first_lipschitz
  refine ⟨∑ j : Fin 3, ∑ i : Fin 3, (L i j:ℝ),
    Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun i _ => (L i j).coe_nonneg)),?_⟩
  intro ν hν q r
  let := hν
  calc
    _ ≤ ∑ j : Fin 3, ∑ i : Fin 3, |(centerResponseOperator ν q-centerResponseOperator ν r) (momentumAxis j) i| :=
      spatialOperator_norm_le_sum_entries _
    _ ≤ ∑ j : Fin 3, ∑ i : Fin 3, (L i j:ℝ)*ν.real Set.univ*dist q r := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro i _
      change |centerResponseOperator ν q (momentumAxis j) i-centerResponseOperator ν r (momentumAxis j) i| ≤ _
      rw [centerResponseOperator_entry,centerResponseOperator_entry]
      exact integral_bounded_lipschitz_parameter_shift _ (⟨A i j,hA i j⟩:ℝ≥0) (L i j) (hAb i j) (hL i j) ν q r
    _ = _ := by simp only [Finset.sum_mul]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem centerResponseOperator_reference_translate (a : Spatial.EuclideanSpace3) :
    centerResponseOperator (translatedProbabilityMeasure a (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) a = 1 := by
  apply spatialOperator_ext_axes
  intro j
  ext i
  change centerResponseOperator (translatedProbabilityMeasure a (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) a
    (momentumAxis j) i = momentumAxis j i
  rw [centerResponseOperator_entry]
  change (∫ y, StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] (pekarTranslationScore i) (y-a) ∂Measure.map
    (fun y => y+a) (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) = momentumAxis j i
  have hm : Measurable (fun y : Spatial.EuclideanSpace3 => y+a) :=
    (continuous_id.add continuous_const).measurable
  have hf : AEStronglyMeasurable (fun y => StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] (pekarTranslationScore i) (y-a))
      (Measure.map (fun y => y+a) (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) :=
    ((coordinateWordDerivative_contDiff_infty _ (pekarTranslationScore_contDiff i) [j]).continuous.comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable
  rw [integral_map (μ := fieldDensityMeasure StrongCoupling.Pekar.centeredField) hm.aemeasurable hf]
  simp only [add_sub_cancel_right]
  rw [integral_pekarTranslationScore_first_reference]
  by_cases hij : i=j
  · subst j
    simp [momentumAxis]
  · simp [momentumAxis,hij]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

def oneBoundedLipschitzTest : BoundedLipschitzTest where
  toFun := fun _ => 1
  amplitude := 1
  slope := 0
  budget := by norm_num
  value_bound := by intro x; norm_num
  lipschitz := by intro x y; simp

theorem boundedLipschitzDistance_mass_finite (ν σ : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] [IsFiniteMeasure σ] :
    |ν.real Set.univ-σ.real Set.univ| ≤ boundedLipschitzDistance ν σ := by
  have h := boundedLipschitzDistance_test_le_finite ν σ oneBoundedLipschitzTest
  change |(∫ _ : Spatial.EuclideanSpace3, (1:ℝ) ∂ν)-(∫ _ : Spatial.EuclideanSpace3, (1:ℝ) ∂σ)| ≤ _ at h
  simpa only [integral_const,smul_eq_mul,mul_one] using h

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis

theorem translatedProbabilityMeasure_real_univ (ν : Measure Spatial.EuclideanSpace3)
    (q : Spatial.EuclideanSpace3) : (translatedProbabilityMeasure q ν).real Set.univ=ν.real Set.univ := by
  change ((Measure.map (fun y => y+q) ν) Set.univ).toReal=(ν Set.univ).toReal
  have hm : Measurable (fun y : Spatial.EuclideanSpace3 => y+q) :=
    (continuous_id.add continuous_const).measurable
  rw [Measure.map_apply hm MeasurableSet.univ]
  rfl

theorem centerResponseOperator_near_reference_constant :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
      (q₀ q : Spatial.EuclideanSpace3) (δ : ℝ), 0 < δ → δ ≤ 1 →
      boundedLipschitzDistance ν (translatedProbabilityMeasure q₀ (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) < 2*δ →
      ‖centerResponseOperator ν q-1‖ ≤ C*(δ+dist q q₀) := by
  obtain ⟨K,hK,hBL⟩ := centerResponseOperator_BL_constant
  obtain ⟨L,hL,hparam⟩ := centerResponseOperator_parameter_constant
  let M : ℝ := ‖StrongCoupling.Pekar.centeredField‖^2
  have hM : 0 ≤ M := sq_nonneg _
  let B : ℝ := L*(M+2)
  have hB : 0 ≤ B := mul_nonneg hL (by linarith only [hM])
  refine ⟨B+2*K+1,by positivity,?_⟩
  intro ν hν q₀ q δ hδ hδone hclose
  let := hν
  let σ := translatedProbabilityMeasure q₀ (fieldDensityMeasure StrongCoupling.Pekar.centeredField)
  change boundedLipschitzDistance ν σ < 2*δ at hclose
  have hmref : σ.real Set.univ=M := by
    change (translatedProbabilityMeasure q₀ (fieldDensityMeasure StrongCoupling.Pekar.centeredField)).real Set.univ=M
    rw [translatedProbabilityMeasure_real_univ,fieldDensityMeasure_mass]
  have hmν : ν.real Set.univ ≤ M+2 := by
    have hh := (abs_le.mp (boundedLipschitzDistance_mass_finite ν σ)).2
    rw [hmref] at hh
    change boundedLipschitzDistance ν σ < 2*δ at hclose
    linarith only [hh,hclose,hδone]
  have hp := hparam ν q q₀
  have hb := hBL ν σ q₀
  change ‖centerResponseOperator ν q₀-centerResponseOperator
    (translatedProbabilityMeasure q₀ (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) q₀‖ ≤
    K*boundedLipschitzDistance ν σ at hb
  rw [centerResponseOperator_reference_translate] at hb
  have ht : ‖centerResponseOperator ν q-1‖ ≤
      L*ν.real Set.univ*dist q q₀+K*boundedLipschitzDistance ν σ := by
    calc
      _ = ‖(centerResponseOperator ν q-centerResponseOperator ν q₀)+
          (centerResponseOperator ν q₀-1)‖ := by congr 1; abel
      _ ≤ ‖centerResponseOperator ν q-centerResponseOperator ν q₀‖+
          ‖centerResponseOperator ν q₀-1‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hp hb
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmν hL) (dist_nonneg (x := q) (y := q₀))
  have hc := mul_le_mul_of_nonneg_left hclose.le hK
  have hs : ‖centerResponseOperator ν q-1‖ ≤ B*dist q q₀+2*K*δ := by
    dsimp only [B]
    nlinarith only [ht,hm,hc]
  nlinarith only [hs,mul_nonneg hB hδ.le,mul_nonneg hK (dist_nonneg (x := q) (y := q₀)),hδ.le,dist_nonneg (x := q) (y := q₀)]

theorem centerScoreMap_jacobian_near_reference_constant :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
      (q₀ q : Spatial.EuclideanSpace3) (δ : ℝ), 0 < δ → δ ≤ 1 →
      boundedLipschitzDistance ν (translatedProbabilityMeasure q₀ (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) < 2*δ →
      ‖fderiv ℝ (centerScoreMap ν) q+1‖ ≤ C*(δ+dist q q₀) := by
  obtain ⟨C,hC,hb⟩ := centerResponseOperator_near_reference_constant
  refine ⟨C,hC,?_⟩
  intro ν hν q₀ q δ hδ hδone hclose
  let := hν
  rw [centerScoreMap_fderiv]
  have he : -centerResponseOperator ν q+1=-(centerResponseOperator ν q-1) := by abel
  rw [he,norm_neg]
  exact hb ν q₀ q δ hδ hδone hclose

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

theorem exists_center_contraction_parameters (C₀ C₁ : ℝ) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) :
    ∃ r δ₀ : ℝ, 0 < r ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      C₁*r ≤ 1/8 ∧ C₁*δ₀ ≤ 1/8 ∧ 2*C₀*δ₀ < r/4 := by
  let r : ℝ := 1/(16*(C₁+1))
  have hr : 0 < r := by dsimp only [r]; positivity
  have hden : 0 < 16*(C₁+1) := by positivity
  have he : (16*(C₁+1))*r=1 := by dsimp only [r]; field_simp
  have hCr : C₁*r ≤ 1/8 := by nlinarith only [he,hr]
  let t : ℝ := r/(16*(C₀+1))
  have ht : 0 < t := by dsimp only [t]; positivity
  let m : ℝ := min r (min 1 t)
  have hm : 0 < m := lt_min hr (lt_min zero_lt_one ht)
  let δ₀ : ℝ := m/2
  have hδ : 0 < δ₀ := half_pos hm
  have hδm : δ₀ ≤ m := half_le_self hm.le
  have hδr : δ₀ ≤ r := hδm.trans (min_le_left _ _)
  have hδone : δ₀ ≤ 1 := hδm.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδt : δ₀ ≤ t := hδm.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hmult : δ₀*(16*(C₀+1)) ≤ r := (le_div_iff₀ (by positivity : 0 < 16*(C₀+1))).mp hδt
  refine ⟨r,δ₀,hr,hδ,hδone,hCr,(mul_le_mul_of_nonneg_left hδr hC₁).trans hCr,?_⟩
  nlinarith only [hmult,hδ,hr]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

/-- The source fixed-point map, without assuming any contraction estimate. -/
def centerFixedPointMap (ν : Measure Spatial.EuclideanSpace3) (q : Spatial.EuclideanSpace3) :
    Spatial.EuclideanSpace3 := q+centerScoreMap ν q

theorem centerFixedPointMap_hasFDerivAt (ν : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ν] (q : Spatial.EuclideanSpace3) :
    HasFDerivAt (centerFixedPointMap ν) (1-centerResponseOperator ν q) q := by
  have h := (hasFDerivAt_id q).add (centerScoreMap_hasFDerivAt ν q)
  have he : ContinuousLinearMap.id ℝ Spatial.EuclideanSpace3+(-centerResponseOperator ν q)=
      1-centerResponseOperator ν q := by
    change (1 : Spatial.EuclideanSpace3 →L[ℝ] Spatial.EuclideanSpace3)+(-centerResponseOperator ν q)=1-centerResponseOperator ν q
    rw [sub_eq_add_neg]
  rw [he] at h
  convert h using 1; rfl

theorem centerFixedPointMap_fixed_iff (ν : Measure Spatial.EuclideanSpace3) (q : Spatial.EuclideanSpace3) :
    centerFixedPointMap ν q=q ↔ centerScoreMap ν q=0 := by
  simp only [centerFixedPointMap,add_eq_left]

end Spatial.Analysis

end
end
