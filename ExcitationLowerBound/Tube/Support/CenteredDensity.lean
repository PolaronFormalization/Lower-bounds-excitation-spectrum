import ExcitationLowerBound.Center.Geometry.CollectiveCenterCenteredBound
import ExcitationLowerBound.Center.Measure.CenterResponseCovariance
import ExcitationLowerBound.Center.Measure.CenteredEmpiricalMeasure
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Basic

/-!
# Centered Density
-/

section

/-!
# Centered empirical density with a fixed extension

The reference density off the strict tube makes the bounds valid pointwise
even at configurations with no particles. The tube carries the measurable
structure induced by evaluation of measures on Borel sets.
-/

noncomputable section
open MeasureTheory
open scoped Classical ENNReal NNReal
namespace Spatial.Analysis
open Spatial.Bosons

/-- The centered density of the revised Gaussian averaging lemma. -/
def centeredTubeDensity {n : ℕ} (α δ : ℝ) (Z : Coordinates n) :
    Measure Spatial.EuclideanSpace3 :=
  if Z ∈ empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) δ then
    centeredEmpiricalConfigurationMeasure α Z
  else fieldDensityMeasure StrongCoupling.Pekar.centeredField

/-- The constant works simultaneously in every sector and at every width. -/
theorem centeredTubeDensity_spec :
    ∃ C : ℝ, 0 < C ∧ ∀ (α δ : ℝ), 0 < δ → δ ≤ centerLiftTubeRadius →
      ∀ (n : ℕ) (Z : Coordinates n),
        centeredTubeDensity α δ Z ∈ collectiveCenterTube ∧
        collectiveCenter (centeredTubeDensity α δ Z) = 0 ∧
        boundedLipschitzDistance (centeredTubeDensity α δ Z)
          (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ≤ C * δ := by
  obtain ⟨C, hC, hb⟩ := collectiveCenter_centered_BL_constant
  refine ⟨C, hC, ?_⟩
  intro α δ hδ hr n Z
  have hδ' := hr.trans centerLiftTubeRadius_le_full
  let ν := empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) Z
  unfold centeredTubeDensity
  split
  next hZ =>
    have h : boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν < δ := hZ
    have hm : ν ∈ collectiveCenterTube := ⟨inferInstance, h.trans_le hδ'⟩
    refine ⟨collectiveCenterTube_translate ν hm (-collectiveCenter ν), ?_, hb ν δ hδ hδ' h⟩
    exact (collectiveCenter_translate ν hm (-collectiveCenter ν)).trans (add_neg_cancel _)
  next =>
    have he := collectiveCenter_reference_translate 0
    rw [translatedProbabilityMeasure_zero] at he
    refine ⟨⟨inferInstance, ?_⟩, he, ?_⟩
    · have h := boundedLipschitzOrbitDistance_reference_translate_zero
        (fieldDensityMeasure StrongCoupling.Pekar.centeredField) 0
      rw [translatedProbabilityMeasure_zero] at h
      exact h.trans_lt collectiveCenter_choice_spec.2.2.1
    · rw [boundedLipschitzDistance_self]
      exact (mul_pos hC hδ).le

theorem centeredTubeDensity_translate {n : ℕ} (α δ : ℝ) (Z : Coordinates n)
    (hZ : Z ∈ empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) δ) (q : Spatial.EuclideanSpace3) :
    empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹))
      (fun i => Z i + (q - collectiveCenter
        (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) Z))) =
    translatedProbabilityMeasure q (centeredTubeDensity α δ Z) := by
  rw [centeredTubeDensity, ite_eq_left hZ, centeredEmpiricalConfigurationMeasure,
    scaledEmpiricalConfigurationMeasure, empiricalConfigurationMeasure_translation,
    translatedProbabilityMeasure_comp, sub_eq_add_neg]

theorem measurable_empiricalConfigurationMeasure (n : ℕ) (c : ℝ≥0) :
    Measurable (fun Y : Coordinates n => empiricalConfigurationMeasure c Y) := by
  have hm : Measurable (fun Y : Coordinates n => ∑ i : Fin n, Measure.dirac (Y i)) :=
    Finset.measurable_fun_sum _ (fun i _ => Measure.measurable_dirac.comp (measurable_pi_apply i))
  refine Measure.measurable_of_measurable_coe _ (fun S hS => ?_)
  simp only [empiricalConfigurationMeasure, smul_apply, ENNReal.smul_def, smul_eq_mul]
  exact measurable_const.mul ((Measure.measurable_coe hS).comp hm)

/-- Extend a tube observable by zero on the complement. -/
def tubeObservable {E : Type*} [Zero E] (A : collectiveCenterTube → E)
    (ν : Measure Spatial.EuclideanSpace3) : E :=
  if h : ν ∈ collectiveCenterTube then A ⟨ν, h⟩ else 0

theorem measurable_tubeObservable_empirical {E : Type*} [Zero E] [MeasurableSpace E]
    (A : collectiveCenterTube → E) (hA : Measurable A) (n : ℕ) (c : ℝ≥0) :
    Measurable (fun Y : Coordinates n =>
      tubeObservable A (empiricalConfigurationMeasure c Y)) := by
  let S := empiricalCenterTube n c collectiveCenterTubeRadius
  let g : S → collectiveCenterTube :=
    fun Y => ⟨empiricalConfigurationMeasure c Y.val, inferInstance, Y.property⟩
  have hg : Measurable g :=
    ((measurable_empiricalConfigurationMeasure n c).comp measurable_subtype_coe).subtype_mk
  have ht : MeasurableSet S := (isOpen_empiricalCenterTube n c _).measurableSet
  apply measurable_of_restrict_of_restrict_compl ht
  · convert hA.comp hg using 1
    funext Y
    exact dite_eq_left (g Y).property
  · have hzero : Measurable (fun _ : ↥(Sᶜ) => (0 : E)) := measurable_const
    convert hzero using 1
    funext Y
    exact dite_eq_right (fun h => Y.property h.2)

end Spatial.Analysis

end
end
