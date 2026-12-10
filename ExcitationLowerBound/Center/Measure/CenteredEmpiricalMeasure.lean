import ExcitationLowerBound.Center.Geometry.CollectiveCenterCovariance
import ExcitationLowerBound.Center.Measure.CenterLiftObservableTonelli
import ExcitationLowerBound.Center.Measure.CenterResponseCovariance
import ExcitationLowerBound.Center.Measure.JointConfigurationIntegrals
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Basic

/-!
# Centered Empirical Measure
-/

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

def centeredEmpiricalConfigurationMeasure {n : ℕ} (α : ℝ) (Y : Coordinates n) : Measure Spatial.EuclideanSpace3 :=
  translatedProbabilityMeasure (-collectiveCenter (scaledEmpiricalConfigurationMeasure α Y))
    (scaledEmpiricalConfigurationMeasure α Y)

instance centeredEmpiricalConfigurationMeasure_finite {n : ℕ} (α : ℝ) (Y : Coordinates n) :
    IsFiniteMeasure (centeredEmpiricalConfigurationMeasure α Y) := by
  unfold centeredEmpiricalConfigurationMeasure
  let : IsFiniteMeasure (scaledEmpiricalConfigurationMeasure α Y) := by
    unfold scaledEmpiricalConfigurationMeasure
    infer_instance
  infer_instance

theorem centeredEmpiricalConfigurationMeasure_mass_bound {n : ℕ} (α δ : ℝ) (Y : Coordinates n)
    (hδ : δ ≤ centerLiftTubeRadius)
    (hY : Y ∈ empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) δ) :
    (centeredEmpiricalConfigurationMeasure α Y).real Set.univ ≤ ‖StrongCoupling.Pekar.centeredField‖^2+centerLiftTubeRadius := by
  rw [centeredEmpiricalConfigurationMeasure,translatedProbabilityMeasure_real_univ,scaledEmpiricalConfigurationMeasure_mass]
  have h := (abs_lt.mp (empiricalCenterTube_mass_error α δ n Y hY)).2
  linarith only [h,hδ]

theorem centeredEmpiricalConfigurationMeasure_score_zero {n : ℕ} (α δ : ℝ) (Y : Coordinates n)
    (hδ : δ ≤ centerLiftTubeRadius)
    (hY : Y ∈ empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) δ) :
    centerScoreMap (centeredEmpiricalConfigurationMeasure α Y) 0=0 := by
  let ν := scaledEmpiricalConfigurationMeasure α Y
  let : IsFiniteMeasure ν := by unfold ν scaledEmpiricalConfigurationMeasure; infer_instance
  have hTube : ν ∈ collectiveCenterTube := ⟨inferInstance,lt_of_lt_of_le hY (hδ.trans centerLiftTubeRadius_le_full)⟩
  have hz := collectiveCenter_score_zero ν hTube
  have ht := centerScoreMap_translate ν (-collectiveCenter ν) (collectiveCenter ν)
  change centerScoreMap (translatedProbabilityMeasure (-collectiveCenter ν) ν) 0=0
  simpa only [add_neg_cancel,hz] using ht

theorem centeredEmpiricalConfigurationMeasure_response {n : ℕ} (α : ℝ) (Y : Coordinates n) :
    centerResponseOperator (centeredEmpiricalConfigurationMeasure α Y) 0 =
      centerResponseOperator (scaledEmpiricalConfigurationMeasure α Y)
        (collectiveCenter (scaledEmpiricalConfigurationMeasure α Y)) := by
  let ν := scaledEmpiricalConfigurationMeasure α Y
  let : IsFiniteMeasure ν := by unfold ν scaledEmpiricalConfigurationMeasure; infer_instance
  have h := centerResponseOperator_translate ν (-collectiveCenter ν) (collectiveCenter ν)
  change centerResponseOperator (translatedProbabilityMeasure (-collectiveCenter ν) ν) 0=
    centerResponseOperator ν (collectiveCenter ν)
  simpa only [add_neg_cancel] using h

theorem centeredEmpiricalConfigurationMeasure_translated_score {n : ℕ} (α : ℝ) (Y : Coordinates n)
    (q : Spatial.EuclideanSpace3) :
    centerScoreMap (translatedProbabilityMeasure q (centeredEmpiricalConfigurationMeasure α Y)) 0 =
      centerScoreMap (scaledEmpiricalConfigurationMeasure α Y)
        (collectiveCenter (scaledEmpiricalConfigurationMeasure α Y)-q) := by
  let ν := scaledEmpiricalConfigurationMeasure α Y
  let : IsFiniteMeasure ν := by unfold ν scaledEmpiricalConfigurationMeasure; infer_instance
  unfold centeredEmpiricalConfigurationMeasure
  rw [translatedProbabilityMeasure_comp,centerScoreMap_translate_origin]
  congr 1
  abel

end Spatial.Analysis

end
end
