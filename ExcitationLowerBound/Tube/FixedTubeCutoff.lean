import ExcitationLowerBound.Ground.Comparison.FiberGroundLowerBound
import ExcitationLowerBound.Ground.Preparation.InverseFourthThreshold
import ExcitationLowerBound.Tube.Gap.FiberExteriorGap
import ExcitationLowerBound.Tube.Partition.ConfigurationFiberNumberInputs
import ExcitationLowerBound.Tube.Partition.SmoothFiberDensityPartitionEnergy
import StrongCoupling.Classical.Functional.Basic

/-!
# Fixed Tube Cutoff
-/

section

noncomputable section
open Filter
open scoped Topology
namespace Spatial.Analysis

/-- Scalar rate bookkeeping for the source fixed-tube localization step. -/
theorem fixedTubeLocalization_rates (Cg Ci D g : ℝ)
    (hCg : 0 < Cg) (hCi : 0 < Ci) (hD : 0 < D) (hg : 0 < g) :
    ∃ C A : ℝ, 0 < C ∧ 1 ≤ A ∧ ∀ α : ℝ, A ≤ α →
      ∀ E β q qX qY : ℝ, 0 ≤ β →
      (E-Cg*α⁻¹^2)*(1-β) ≤ qX → (E+g)*β ≤ qY →
      q ≤ E+D*α⁻¹^2 → qX+qY ≤ q+Ci*α⁻¹^4 →
      β ≤ C*α⁻¹^2 ∧ 1/2 ≤ 1-β ∧ qX/(1-β) ≤ q+C*α⁻¹^4 := by
  let Cb := (Cg+D+Ci)/g
  let C := Cb+2*Ci
  have hCb : 0 < Cb := div_pos (by positivity) hg
  have hC : 0 < C := by dsimp only [C]; positivity
  have hinv : Tendsto (fun α : ℝ => α⁻¹^2) atTop (𝓝 0) := by
    have hi : Tendsto (fun α : ℝ => α⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using hi.pow 2
  have hb : ∀ᶠ α : ℝ in atTop, Cb*α⁻¹^2 < 1/2 := by
    have ht := (tendsto_const_nhds (x := Cb)).mul hinv
    have hz : Tendsto (fun α : ℝ => Cb*α⁻¹^2) atTop (𝓝 0) := by simpa using ht
    exact hz.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  have hd : ∀ᶠ α : ℝ in atTop, D*α⁻¹^2 < g := by
    have hz : Tendsto (fun α : ℝ => D*α⁻¹^2) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := D)).mul hinv
    exact hz.eventually (gt_mem_nhds hg)
  obtain ⟨A,hA⟩ := eventually_atTop.mp (hb.and hd)
  refine ⟨C,max 1 A,hC,le_max_left _ _,?_⟩
  intro α hlarge E β q qX qY hβ hX hY hq hloc
  have hα : 1 ≤ α := (le_max_left _ _).trans hlarge
  have hsmall := hA α ((le_max_right _ _).trans hlarge)
  have ht0 : 0 ≤ α⁻¹ := inv_nonneg.mpr (zero_le_one.trans hα)
  have ht1 : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hα
  have ht2 : α⁻¹^2 ≤ 1 := by nlinarith only [ht0,ht1]
  have ht4 : α⁻¹^4 ≤ α⁻¹^2 := by nlinarith only [sq_nonneg (α⁻¹^2),ht2,sq_nonneg α⁻¹]
  have hden : 0 < Cg*α⁻¹^2+g := add_pos_of_nonneg_of_pos (mul_nonneg hCg.le (sq_nonneg _)) hg
  have hm := Spatial.Forms.exterior_mass_le_of_localization
    (mul_nonneg hCg.le (sq_nonneg α⁻¹)) hg hX hY hq hloc
  have hm' := (le_div_iff₀ hden).mp hm
  have hnonneg := mul_nonneg hβ (mul_nonneg hCg.le (sq_nonneg α⁻¹))
  have herr := mul_le_mul_of_nonneg_left ht4 hCi.le
  have hmass : β ≤ Cb*α⁻¹^2 := by
    have htmp : β ≤ ((Cg+D+Ci)*α⁻¹^2)/g := by
      apply (le_div_iff₀ hg).mpr
      nlinarith only [hm',hnonneg,herr]
    simpa only [Cb,div_mul_eq_mul_div] using htmp
  have hhalf : 1/2 ≤ 1-β := by linarith only [hmass,hsmall.1]
  have hβlt : β < 1 := by linarith only [hhalf]
  have hqg : q ≤ E+g := by linarith only [hq,hsmall.2]
  have hret := Spatial.Forms.retained_energy_le_of_localization hβ hβlt hqg hY hloc
  have herror : Ci*α⁻¹^4/(1-β) ≤ 2*Ci*α⁻¹^4 := by
    apply (div_le_iff₀ (by linarith only [hhalf] : 0 < 1-β)).mpr
    have hp := mul_le_mul_of_nonneg_left hhalf (mul_nonneg (by positivity : 0 ≤ 2*Ci) (by positivity : 0 ≤ α⁻¹^4))
    nlinarith only [hp]
  have hCbC : Cb ≤ C := by dsimp only [C]; linarith only [hCi]
  have hCiC : 2*Ci ≤ C := by dsimp only [C]; linarith only [hCb]
  refine ⟨hmass.trans (mul_le_mul_of_nonneg_right hCbC (sq_nonneg _)),hhalf,?_⟩
  exact hret.trans (add_le_add le_rfl (herror.trans
    (mul_le_mul_of_nonneg_right hCiC (by positivity))))

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}

/-- source fixed-tube mass and normalized retained-energy estimates, with
one constant and threshold before all original admissible fiber states. -/
theorem fixedTubeCutoff (b : HilbertBasis J ℂ OneBoson)
    (δ C0 D0 : ℝ) (hδ : 0 < δ) (hC0 : 0 < C0) (hD0 : 0 < D0) :
    ∃ C A : ℝ, 0 < C ∧ 1 ≤ A ∧ ∀ (α : ℝ) (ha : 1 ≤ α), A ≤ α →
      ∀ u : (jointMomentumNumber b).domain, ‖u.val‖=1 →
      cutoff Sector ⌊C0*α^2⌋₊ u.val=u.val →
      (zeroMomentumPhysicalForm b α ha u u).re ≤ StrongCoupling.Pekar.massEnergy 1+D0*α⁻¹^2 →
      ‖(smoothFiberDensityPartitionOuterInput b α δ u).val‖^2 ≤ C*α⁻¹^2 ∧
      1/2 ≤ ‖(smoothFiberDensityPartitionInnerInput b α δ u).val‖^2 ∧
      (zeroMomentumPhysicalForm b α ha (smoothFiberDensityPartitionInnerInput b α δ u)
        (smoothFiberDensityPartitionInnerInput b α δ u)).re /
          ‖(smoothFiberDensityPartitionInnerInput b α δ u).val‖^2 ≤
        (zeroMomentumPhysicalForm b α ha u u).re+C*α⁻¹^4 := by
  obtain ⟨Cg,hCg,hglobal⟩ := zeroMomentumPhysicalForm_coarse_lower_bound b
  obtain ⟨Ci,hCi,hims⟩ := smoothFiberDensityPartitionInputs_energy_error b δ D0 hδ hD0
  obtain ⟨g,Ag,hg,hAg,hgap⟩ := fiberExteriorGap b C0 (δ/2) hC0 (by positivity)
  obtain ⟨C,A,hC,hA,hrates⟩ := fixedTubeLocalization_rates Cg Ci D0 g hCg hCi hD0 hg
  refine ⟨C,max Ag A,hC,hAg.trans (le_max_left _ _),?_⟩
  intro α ha hlarge u hu hcut he
  let v := smoothFiberDensityPartitionInnerInput b α δ u
  let w := smoothFiberDensityPartitionOuterInput b α δ u
  have hpart : ‖v.val‖^2+‖w.val‖^2=1 := by
    simpa only [hu,one_pow] using smoothFiberDensityPartitionInputs_norm b α δ u
  have hx : ‖v.val‖^2=1-‖w.val‖^2 := by linarith only [hpart]
  have hX := hglobal α ha v
  rw [hx] at hX
  have hY := hgap α ha ((le_max_left _ _).trans hlarge) w
    (smoothFiberDensityPartitionOuterInput_cutoff b α δ _ u hcut)
    (smoothFiberDensityPartitionOuterInput_supported b α δ hδ u)
  have herror := hims α ha u hu he
  have hloc : (zeroMomentumPhysicalForm b α ha v v).re+
      (zeroMomentumPhysicalForm b α ha w w).re ≤
      (zeroMomentumPhysicalForm b α ha u u).re+Ci*α⁻¹^4 := by
    have hupper := (abs_le.mp herror).2
    linarith only [hupper]
  have h := hrates α ((le_max_right _ _).trans hlarge) (StrongCoupling.Pekar.massEnergy 1)
    (‖w.val‖^2) (zeroMomentumPhysicalForm b α ha u u).re
    (zeroMomentumPhysicalForm b α ha v v).re (zeroMomentumPhysicalForm b α ha w w).re
    (sq_nonneg _) hX hY he hloc
  rw [← hx] at h
  exact h

end Spatial.Analysis

end
end
