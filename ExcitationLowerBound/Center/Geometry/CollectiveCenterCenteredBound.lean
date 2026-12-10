import ExcitationLowerBound.Center.Geometry.CollectiveCenterCovariance
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Basic

/-!
# Collective Center Centered Bound
-/

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem collectiveCenter_centered_BL_constant :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
      (δ : ℝ), 0 < δ → δ ≤ collectiveCenterTubeRadius →
      boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν < δ →
      boundedLipschitzDistance (translatedProbabilityMeasure (-collectiveCenter ν) ν)
        (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ≤ C*δ := by
  let M : ℝ := ‖StrongCoupling.Pekar.centeredField‖^2
  have hM : 0 ≤ M := sq_nonneg _
  have hC₀ := collectiveCenter_choice_spec.1
  refine ⟨2+2*M*collectiveCenterConstant,by positivity,?_⟩
  intro ν hν δ hδ hδε horbit
  let := hν
  have hTube : ν ∈ collectiveCenterTube := ⟨inferInstance,horbit.trans_le hδε⟩
  obtain ⟨q₀,hclose⟩ := exists_near_translate_of_orbit_lt (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν δ hδ horbit
  have hb := collectiveCenter_near_approximate ν hTube q₀ δ hδ hδε hclose
  have he := boundedLipschitzDistance_translate_finite (translatedProbabilityMeasure (-collectiveCenter ν) ν)
    (fieldDensityMeasure StrongCoupling.Pekar.centeredField) (collectiveCenter ν)
  rw [translatedProbabilityMeasure_comp,add_neg_cancel,translatedProbabilityMeasure_zero] at he
  rw [←he]
  have ht := boundedLipschitzDistance_triangle_finite ν
    (translatedProbabilityMeasure q₀ (fieldDensityMeasure StrongCoupling.Pekar.centeredField))
    (translatedProbabilityMeasure (collectiveCenter ν) (fieldDensityMeasure StrongCoupling.Pekar.centeredField))
  have hs := boundedLipschitzDistance_translates_bound (fieldDensityMeasure StrongCoupling.Pekar.centeredField) q₀ (collectiveCenter ν)
  rw [fieldDensityMeasure_mass,dist_comm q₀ (collectiveCenter ν)] at hs
  have hm := mul_le_mul_of_nonneg_left hb hM
  change ‖StrongCoupling.Pekar.centeredField‖^2*dist (collectiveCenter ν) q₀ ≤ M*(2*collectiveCenterConstant*δ) at hm
  dsimp only [M] at hm ⊢
  nlinarith only [ht,hclose,hs,hm]

end Spatial.Analysis

end
end
