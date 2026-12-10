import ExcitationLowerBound.Tube.Partition.ConfigurationFiberNumberInputs
import ExcitationLowerBound.Tube.Partition.PhysicalFiberGraphWindowBound
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Spatial.Analysis.SmoothTestDensity

/-!
# Smooth Fiber Density Partition Energy
-/

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}

/-- The original fiber IMS defect of the fixed empirical tube is uniformly
O(alpha^-4) on the actual physical energy window. -/
theorem smoothFiberDensityPartitionInputs_energy_error (b : HilbertBasis J ℂ OneBoson)
    (δ D0 : ℝ) (hδ : 0 < δ) (hD0 : 0 < D0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (ha : 1 ≤ α)
      (u : (jointMomentumNumber b).domain), ‖u.val‖=1 →
      (zeroMomentumPhysicalForm b α ha u u).re ≤ StrongCoupling.Pekar.massEnergy 1+D0*α⁻¹^2 →
      |(zeroMomentumPhysicalForm b α ha (smoothFiberDensityPartitionInnerInput b α δ u)
          (smoothFiberDensityPartitionInnerInput b α δ u)).re+
        (zeroMomentumPhysicalForm b α ha (smoothFiberDensityPartitionOuterInput b α δ u)
          (smoothFiberDensityPartitionOuterInput b α δ u)).re-
        (zeroMomentumPhysicalForm b α ha u u).re| ≤ C*α⁻¹^4 := by
  obtain ⟨L,hL,hinc⟩ := exists_smoothDensityPartition_increment
  let K := 2*weightedPhysicalFieldConstant (dilationAmplitude (2*Real.pi))*(L*δ⁻¹^2)
  let G := physicalFiberGraphWindowConstant b (StrongCoupling.Pekar.massEnergy 1+D0)
  have hK : 0 < K := by
    dsimp only [K]
    exact mul_pos (mul_pos (by norm_num) (weightedPhysicalFieldConstant_pos _))
      (mul_pos hL (sq_pos_of_pos (inv_pos.mpr hδ)))
  have hG : 0 < G := physicalFiberGraphWindowConstant_pos b _
  refine ⟨K*G,mul_pos hK hG,?_⟩
  intro α ha u hu he
  have hi : α⁻¹^2 ≤ 1 := by
    have h0 := inv_nonneg.mpr (zero_le_one.trans ha)
    have h1 := inv_le_one_of_one_le₀ ha
    nlinarith only [h0,h1]
  have he' : (zeroMomentumPhysicalForm b α ha u u).re ≤ StrongCoupling.Pekar.massEnergy 1+D0 :=
    he.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hi hD0.le).trans_eq (mul_one D0)))
  have hg := physicalFiberGraph_window_bound b (StrongCoupling.Pekar.massEnergy 1+D0) α ha u hu he'
  have h := configurationPartition_fiber_physical_error
    (smoothDensityPartitionInner α δ)
    (smoothDensityPartitionOuter α δ)
    (smoothDensityPartitionInner_measurable α δ) (smoothDensityPartitionOuter_measurable α δ)
    (smoothDensityPartition_identity α δ) (smoothDensityPartitionInner_permutation α δ)
    (smoothDensityPartitionOuter_permutation α δ) b (smoothDensityPartitionInner_shift α δ)
    (smoothDensityPartitionOuter_shift α δ) (L*δ⁻¹^2*α⁻¹^4) (by positivity)
    (fun n => ae_of_all _ (fun Y => hinc δ hδ α n Y)) α ha u
  change _ ≤ K*G*α⁻¹^4
  calc
    _ ≤ 2*weightedPhysicalFieldConstant (dilationAmplitude (2*Real.pi))*
      (L*δ⁻¹^2*α⁻¹^4)*‖fiberPhysicalGraphLift b α ha u‖^2 := h
    _ = (K*α⁻¹^4)*‖fiberPhysicalGraphLift b α ha u‖^2 := by dsimp only [K]; ring
    _ ≤ (K*α⁻¹^4)*G := mul_le_mul_of_nonneg_left hg (mul_nonneg hK.le (by positivity))
    _ = K*G*α⁻¹^4 := by ring

end Spatial.Analysis

end
end
