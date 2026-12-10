import StrongCoupling.Spatial.Analysis.MixedForms
import StrongCoupling.Spatial.Energy.EnergyWindowBounds

/-!
# Bounded Form Evaluation
-/

section

/-! The unit configuration weight gives exactly the original annihilator,
including its vacuum sector. This is the finite-cutoff compatibility needed
to reuse the existing electron localization identities. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
open Spatial.Analysis

private theorem unitConfigurationMultiplier_apply (n : ℕ) (u : AmbientSector (n+1)) :
    boundedMultiplier (unitConfigurationWeight n) (unitConfigurationWeight_measurable n)
      (unitConfigurationWeight_bound n) u = u := by
  apply Lp.ext
  filter_upwards [boundedMultiplier_ae (unitConfigurationWeight n)
    (unitConfigurationWeight_measurable n) (unitConfigurationWeight_bound n) u] with K hK
  simpa only [unitConfigurationWeight, one_smul] using hK.symm

theorem unitConfigurationContraction (g : OneBoson) (n : ℕ) :
    configurationWeightedContraction unitConfigurationWeight unitConfigurationWeight_measurable
      unitConfigurationWeight_bound g n = kernelAnnihilationRaw (ordinaryKernel g) n := by
  apply ContinuousLinearMap.ext
  intro u
  change kernelAnnihilationRaw (ordinaryKernel g) n
    (boundedMultiplier (unitConfigurationWeight n) (unitConfigurationWeight_measurable n)
      (unitConfigurationWeight_bound n) u) = _
  rw [unitConfigurationMultiplier_apply]

theorem unitConfigurationKernelAnnihilation (g : OneBoson) (n : ℕ) :
    configurationWeightedKernelAnnihilation unitConfigurationWeight unitConfigurationWeight_measurable
      unitConfigurationWeight_bound unitConfigurationWeight_permutation g n =
      kernelAnnihilation (ordinaryKernel g) n := by
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  change (Real.sqrt (n+1 : ℕ) : ℂ) •
    configurationWeightedContraction unitConfigurationWeight unitConfigurationWeight_measurable
      unitConfigurationWeight_bound g n u = _
  rw [unitConfigurationContraction]
  rfl

theorem unitConfigurationSectorAnnihilation (g : OneBoson) (n : ℕ) :
    configurationWeightedSectorAnnihilation unitConfigurationWeight unitConfigurationWeight_measurable
      unitConfigurationWeight_bound unitConfigurationWeight_permutation g n =
      sectorAnnihilation ordinarySectorKernel (ordinaryKernel g) n := by
  unfold configurationWeightedSectorAnnihilation sectorAnnihilation
  rw [unitConfigurationKernelAnnihilation]

theorem unitConfigurationAnnihilationHalfMap_apply (g : OneBoson) (u : PhononNumberFormGraph) :
    configurationWeightedAnnihilationHalfMap unitConfigurationWeight unitConfigurationWeight_measurable
      (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation g u =
      ordinaryAnnihilation g (ordinaryAnnihilationRootInput g (numberHalfWeightedInput u)) := by
  apply lp.ext
  funext n
  rw [configurationWeightedAnnihilationHalfMap_sector, ordinaryAnnihilation_apply,
    unitConfigurationSectorAnnihilation]
  rfl

end Spatial.Bosons

end
end

section

noncomputable section
namespace Spatial.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem boundedFormEvaluation_continuous (u v : E) :
    Continuous (fun B : BoundedForm E => B u v) := by
  have h : LipschitzWith (‖u‖₊*‖v‖₊) (fun B : BoundedForm E => B u v) := by
    apply LipschitzWith.of_dist_le_mul
    intro B C
    rw [dist_eq_norm,dist_eq_norm]
    change ‖B u v-C u v‖ ≤ (‖u‖*‖v‖)*‖B-C‖
    have he : ‖B u v-C u v‖ ≤ ‖B-C‖*‖u‖*‖v‖ := by
      simpa only [sub_apply] using form_bound (B-C) u v
    exact he.trans_eq (by ring)
  exact h.continuous

end Spatial.Analysis

end
end
