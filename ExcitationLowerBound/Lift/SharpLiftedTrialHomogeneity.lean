import ExcitationLowerBound.Lift.FiberLocalizedTrialPreparation
import StrongCoupling.Classical.Functional.Basic

/-!
# Sharp Lifted Trial Homogeneity
-/

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons

/-- The sharp lifted comparison holds homogeneously for the same original
linear map on the original tube/common graph. -/
theorem sharpLiftedTrialHomogeneity {J : Type*} (b : HilbertBasis J ℂ OneBoson) (D0 : ℝ) :
    ∃ ε A C : ℝ, 0 < ε ∧ ε ≤ centerLiftTubeRadius ∧ 1 ≤ A ∧ 0 < C ∧
      ∀ (α δ : ℝ) (ha : 1 ≤ α), A ≤ α → (hδt : δ ≤ centerLiftTubeRadius) → δ ≤ ε →
      let T := (shiftedGroundTrialLinearMap α).comp
        (gaussianLiftJointFormLinearMap b α δ (lt_of_lt_of_le zero_lt_one ha) hδt)
      ∀ u : CenterTubeJointDomain b α δ, u.val ≠ 0 →
      (zeroMomentumPhysicalForm b α ha ⟨u.val,u.property.1⟩ ⟨u.val,u.property.1⟩).re/‖u.val‖^2 ≤
        StrongCoupling.Pekar.massEnergy 1+D0*α⁻¹^2 →
      (1/2:ℝ)*‖u.val‖^2 ≤ ‖(T u).val‖^2 ∧
      SpatialVariational.energy pekarQuadraticForm (T u)/‖(T u).val‖^2 ≤
      α^2*((zeroMomentumPhysicalForm b α ha ⟨u.val,u.property.1⟩ ⟨u.val,u.property.1⟩).re/‖u.val‖^2-
        StrongCoupling.Pekar.massEnergy 1)+3/2+C*α^(-(1:ℝ)/58) := by
  obtain ⟨ε,A,C,hε,hεt,hA,hC,hbase⟩ := sharpLiftedComparisonTransport b D0
  refine ⟨ε,A,C,hε,hεt,hA,hC,?_⟩
  intro α δ ha hlarge hδt hδε T u hune hwindow
  let c : ℂ := ((‖u.val‖⁻¹:ℝ):ℂ)
  let u0 := c • u
  let v : (jointMomentumNumber b).domain := ⟨u.val,u.property.1⟩
  have hn : ‖u.val‖ ≠ 0 := norm_ne_zero_iff.mpr hune
  have hc : c ≠ 0 := by
    dsimp only [c]
    exact_mod_cast inv_ne_zero hn
  have hunit : ‖u0.val‖=1 := fiberFormDomain_normalized_val_norm b v hune
  have henergy : (zeroMomentumPhysicalForm b α ha ⟨u0.val,u0.property.1⟩ ⟨u0.val,u0.property.1⟩).re=
      (zeroMomentumPhysicalForm b α ha v v).re/‖u.val‖^2 :=
    zeroMomentumPhysicalForm_normalized_energy b α ha v
  obtain ⟨hm,hq⟩ := hbase α δ ha hlarge hδt hδε ⟨u0.val,u0.property.2⟩ u0.property.1 hunit
    (henergy.le.trans hwindow)
  change 1/2 ≤ ‖(T (c • u)).val‖^2 at hm
  change SpatialVariational.energy pekarQuadraticForm (T (c • u))/‖(T (c • u)).val‖^2 ≤ _ at hq
  rw [map_smul] at hm hq
  have hqq := SpatialVariational.rayleighQuotient_smul pekarQuadraticForm c hc (T u)
  change SpatialVariational.energy pekarQuadraticForm (c • T u)/‖(c • T u).val‖^2=_ at hqq
  rw [hqq,henergy] at hq
  have hm0 : 1/2 ≤ (‖u.val‖⁻¹)^2*‖(T u).val‖^2 := by
    simpa only [c,Submodule.coe_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),mul_pow] using hm
  have hscaled := mul_le_mul_of_nonneg_left hm0 (sq_nonneg ‖u.val‖)
  have he : ‖u.val‖^2*((‖u.val‖⁻¹)^2*‖(T u).val‖^2)=‖(T u).val‖^2 := by field_simp [hn]
  rw [he] at hscaled
  exact ⟨by simpa only [mul_comm] using hscaled,hq⟩

end Spatial.Analysis

end
end
