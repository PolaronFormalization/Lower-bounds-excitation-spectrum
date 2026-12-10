import ExcitationLowerBound.Center.Measure.CollectiveCenterWorkingRadius
import ExcitationLowerBound.Ground.Preparation.InverseFourthThreshold
import ExcitationLowerBound.Ground.Preparation.PekarProductFormDomain
import ExcitationLowerBound.Tube.Gap.FiberExteriorGap
import ExcitationLowerBound.Tube.Partition.FiberConfigurationLaw
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Minimizers.Centered

/-!
# Approximate Ground State Preparation
-/

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

theorem exists_number_prepared_approximate_bottom :
    ∃ C₁ C A : ℝ, 0 < C₁ ∧ 0 < C ∧ 1 ≤ A ∧
      ∀ (α : ℝ) (hα : 1 ≤ α), A ≤ α → ∃ z : FreeFormDomain,
        ‖z.val‖=1 ∧
        (fullSpacePhysicalForm α hα (show freeFormOperator.domain from z)
          (show freeFormOperator.domain from z)).re ≤ fullSpacePhysicalBottom α hα+C*α⁻¹^4 ∧
        ∀ n : ℕ, C₁*α^2 < (n:ℝ) → bochnerCoordinate volume Sector n z.val=0 := by
  obtain ⟨K,hK,happrox⟩ := fullSpacePhysicalBottom_approximate_budget
  obtain ⟨C₀,hC₀,hgap⟩ := exists_physical_number_exterior_gap
  let F := physicalConfigurationIMSConstant*(Real.pi^2*C₀⁻¹^2)*(K+1)
  have hF : 0 ≤ F := by
    have hI := physicalConfigurationIMSConstant_pos
    dsimp only [F]
    positivity
  obtain ⟨A,hA,hrate⟩ := exists_inverseFourth_threshold (2*(1+F+1)) 1 zero_lt_one
  refine ⟨2*C₀,1+2*F,A,by positivity,by positivity,hA,?_⟩
  intro α hα hlarge
  have hαpos : 0 < α := by linarith only [hα]
  obtain ⟨u,hu,he,hbudget⟩ := happrox α hα
  let v := numberPartitionInnerFormInput C₀ α u
  let w := numberPartitionOuterFormInput C₀ α u
  let E := fullSpacePhysicalBottom α hα
  let τ := α⁻¹^4
  let β := ‖w.val‖^2
  let q := (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u) (show freeFormOperator.domain from u)).re
  let qX := (fullSpacePhysicalForm α hα (show freeFormOperator.domain from v) (show freeFormOperator.domain from v)).re
  let qY := (fullSpacePhysicalForm α hα (show freeFormOperator.domain from w) (show freeFormOperator.domain from w)).re
  have hτ : 0 ≤ τ := by dsimp only [τ]; positivity
  have hβ : 0 ≤ β := sq_nonneg _
  have hnorm := numberPartitionFormInputs_norm C₀ α u
  rw [hu,one_pow] at hnorm
  have hvnorm : ‖v.val‖^2=1-β := by dsimp only [v,β,w]; linarith only [hnorm]
  have hX : E*(1-β) ≤ qX := by
    have h := fullSpacePhysicalBottom_lower_bound α hα v
    rw [hvnorm] at h
    exact h
  have hY : (E+1)*β ≤ qY := by
    have hg := hgap α hα w (fun n hn => numberPartitionOuterFormInput_exterior C₀ α hC₀ hαpos u n hn)
    have hEY : E+1 ≤ StrongCoupling.Pekar.massEnergy 1+1 := by
      have h := fullSpacePhysicalBottom_le_ePek α hα
      dsimp only [E]
      linarith only [h]
    exact (mul_le_mul_of_nonneg_right hEY hβ).trans hg
  let κ := Real.pi^2*C₀⁻¹^2*α⁻¹^4
  have hκ : 0 ≤ κ := by dsimp only [κ]; positivity
  have herr := numberPartitionFormInputs_error C₀ α hC₀ hα u
  rw [hu,one_pow] at herr
  have hbudget' :
      ‖freeMomentumModulus ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖^2+
        α⁻¹^2*‖physicalNumberPower (1/2) (uniformRootInput u)‖^2+1 ≤ K+1 := by
    linarith only [hbudget]
  have hm := mul_le_mul_of_nonneg_left hbudget'
    (mul_nonneg physicalConfigurationIMSConstant_pos.le hκ)
  have hfactor : physicalConfigurationIMSConstant*κ*(K+1)=F*τ := by dsimp only [F,κ,τ]; ring
  have herr' : |qX+qY-q| ≤ F*τ := herr.trans (hm.trans_eq hfactor)
  have hloc : qX+qY ≤ q+F*τ := by
    have h := (abs_le.mp herr').2
    linarith only [h]
  have hq : q ≤ E+1*τ := by simpa only [one_mul] using he
  have hsmall : 2*(1+F+1)*τ ≤ 1 := hrate α hlarge
  obtain ⟨hhalf,henergy⟩ := exactBottomLocalization_rate (D := 1) zero_lt_one zero_le_one hF hτ hβ hsmall hX hY hq hloc
  have hv : v.val ≠ 0 := by
    intro hz
    have hn : ‖v.val‖^2=0 := by rw [hz,norm_zero]; norm_num
    nlinarith only [hvnorm,hn,hhalf]
  let z : FreeFormDomain := ((‖v.val‖⁻¹:ℝ):ℂ) • v
  have hz : ‖z.val‖=1 := freeFormDomain_normalized_val_norm v hv
  refine ⟨z,hz,?_,?_⟩
  · have hden : 0 < 1-β := by linarith only [hhalf]
    have hmul := (div_le_iff₀ hden).mp henergy
    have hnormform := fullSpacePhysicalForm_normalization α hα v hv
    rw [hvnorm] at hnormform
    apply (mul_le_mul_iff_right₀ hden).mp
    calc
      _ = qX := hnormform.symm
      _ ≤ (E+(1+2*F)*τ)*(1-β) := hmul
      _ = _ := mul_comm _ _
  · intro n hn
    change bochnerCoordinate volume Sector n (((‖v.val‖⁻¹:ℝ):ℂ) • v.val)=0
    have hvwin : bochnerCoordinate volume Sector n v.val=0 :=
      numberPartitionInnerFormInput_window C₀ α hC₀ hαpos u n hn
    rw [map_smul,hvwin,smul_zero]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis
open Spatial.Bosons

theorem densityPartition_increment (δ : ℝ) (hδ : 0 < δ) (c : ℝ≥0) (n : ℕ) (Y : Coordinates (n+1)) :
    |densityPartitionInner c δ (n+1) Y-densityPartitionInner c δ n (fun i => Y i.succ)|^2+
      |densityPartitionOuter c δ (n+1) Y-densityPartitionOuter c δ n (fun i => Y i.succ)|^2 ≤
      4*Real.pi^2*δ⁻¹^2*(c:ℝ)^2 := by
  have hd := empiricalOrbitDistance_increment n c (fieldDensityMeasure StrongCoupling.Pekar.centeredField) Y
  have he : densityPartitionParameter c δ (n+1) Y-densityPartitionParameter c δ n (fun i => Y i.succ)=
      (2/δ)*(boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField) (empiricalConfigurationMeasure c Y)-
        boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField) (empiricalConfigurationMeasure c (fun i => Y i.succ))) := by
    unfold densityPartitionParameter
    field_simp [ne_of_gt hδ]
    ring
  have hparameter : |densityPartitionParameter c δ (n+1) Y-densityPartitionParameter c δ n (fun i => Y i.succ)| ≤
      (2/δ)*(c:ℝ) := by
    rw [he,abs_mul,abs_of_pos (by positivity : 0 < 2/δ)]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hparameter 2
  have hb := mul_le_mul_of_nonneg_left hsq (sq_nonneg Real.pi)
  have hp := sinePartition_increment (densityPartitionParameter c δ (n+1) Y)
    (densityPartitionParameter c δ n (fun i => Y i.succ))
  calc
    _ ≤ Real.pi^2*|densityPartitionParameter c δ (n+1) Y-densityPartitionParameter c δ n (fun i => Y i.succ)|^2 := hp
    _ ≤ Real.pi^2*((2/δ)*(c:ℝ))^2 := hb
    _ = _ := by rw [div_eq_mul_inv]; ring

theorem densityPartition_scaled_increment (δ : ℝ) (hδ : 0 < δ) (α : ℝ) (n : ℕ) (Y : Coordinates (n+1)) :
    let c := Real.toNNReal ((α^2)⁻¹)
    |densityPartitionInner c δ (n+1) Y-densityPartitionInner c δ n (fun i => Y i.succ)|^2+
      |densityPartitionOuter c δ (n+1) Y-densityPartitionOuter c δ n (fun i => Y i.succ)|^2 ≤
      4*Real.pi^2*δ⁻¹^2*α⁻¹^4 := by
  have h := densityPartition_increment δ hδ (Real.toNNReal ((α^2)⁻¹)) n Y
  have he : ((Real.toNNReal ((α^2)⁻¹):ℝ))^2=α⁻¹^4 := by
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr (sq_nonneg α)),inv_pow]
    ring
  simpa only [he] using h

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

def densityPartitionInnerFormInput (α δ : ℝ) (u : FreeFormDomain) : FreeFormDomain :=
  realConfigurationFormInput (densityPartitionInner (Real.toNNReal ((α^2)⁻¹)) δ)
    (densityPartitionInner_measurable _ _)
    (fun n Y => (configuration_partition_component_bound _ _ (densityPartition_identity _ δ n Y)).1)
    (densityPartitionInner_permutation _ _) u

def densityPartitionOuterFormInput (α δ : ℝ) (u : FreeFormDomain) : FreeFormDomain :=
  realConfigurationFormInput (densityPartitionOuter (Real.toNNReal ((α^2)⁻¹)) δ)
    (densityPartitionOuter_measurable _ _)
    (fun n Y => (configuration_partition_component_bound _ _ (densityPartition_identity _ δ n Y)).2)
    (densityPartitionOuter_permutation _ _) u

theorem densityPartitionFormInputs_norm (α δ : ℝ) (u : FreeFormDomain) :
    ‖(densityPartitionInnerFormInput α δ u).val‖^2+
      ‖(densityPartitionOuterFormInput α δ u).val‖^2=‖u.val‖^2 :=
  (configurationPartition_full_free_norms
    (densityPartitionInner (Real.toNNReal ((α^2)⁻¹)) δ) (densityPartitionOuter (Real.toNNReal ((α^2)⁻¹)) δ)
    (densityPartitionInner_measurable _ _) (densityPartitionOuter_measurable _ _)
    (densityPartition_identity _ δ) (densityPartitionInner_permutation _ _) (densityPartitionOuter_permutation _ _) u).1

theorem densityPartitionInnerFormInput_supported (α δ : ℝ) (hδ : 0 < δ) (u : FreeFormDomain) :
    JointConfigurationSupported (densityPartitionInnerFormInput α δ u).val
      {x | empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) x < δ} := by
  apply realConfigurationMultiplier_supported
  intro n
  apply ae_of_all
  intro Y hnot
  have hd : δ ≤ boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField)
      (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) Y) := le_of_not_gt hnot
  exact densityPartitionInner_above _ δ hδ n Y hd

theorem densityPartitionOuterFormInput_supported (α δ : ℝ) (hδ : 0 < δ) (u : FreeFormDomain) :
    JointConfigurationSupported (densityPartitionOuterFormInput α δ u).val
      {x | δ/2 ≤ empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) x} := by
  apply realConfigurationMultiplier_supported
  intro n
  apply ae_of_all
  intro Y hnot
  have hd : boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField)
      (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) Y) ≤ δ/2 := (lt_of_not_ge hnot).le
  exact densityPartitionOuter_below _ δ hδ n Y hd

theorem densityPartitionInnerFormInput_preserves_window (α δ B : ℝ) (u : FreeFormDomain)
    (hs : ∀ n : ℕ, B < (n:ℝ) → bochnerCoordinate volume Sector n u.val=0) :
    ∀ n : ℕ, B < (n:ℝ) → bochnerCoordinate volume Sector n (densityPartitionInnerFormInput α δ u).val=0 := by
  intro n hn
  apply realConfigurationMultiplier_preserves_coordinate_zero
  exact hs n hn

theorem densityPartitionOuterFormInput_preserves_window (α δ B : ℝ) (u : FreeFormDomain)
    (hs : ∀ n : ℕ, B < (n:ℝ) → bochnerCoordinate volume Sector n u.val=0) :
    ∀ n : ℕ, B < (n:ℝ) → bochnerCoordinate volume Sector n (densityPartitionOuterFormInput α δ u).val=0 := by
  intro n hn
  apply realConfigurationMultiplier_preserves_coordinate_zero
  exact hs n hn

theorem densityPartitionFormInputs_error (α δ : ℝ) (hα : 1 ≤ α) (hδ : 0 < δ) (u : FreeFormDomain) :
    let v := densityPartitionInnerFormInput α δ u
    let w := densityPartitionOuterFormInput α δ u
    |(fullSpacePhysicalForm α hα (show freeFormOperator.domain from v) (show freeFormOperator.domain from v)).re+
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from w) (show freeFormOperator.domain from w)).re-
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u) (show freeFormOperator.domain from u)).re| ≤
      physicalConfigurationIMSConstant*(4*Real.pi^2*δ⁻¹^2*α⁻¹^4)*
        (‖freeMomentumModulus ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖^2+
          α⁻¹^2*‖physicalNumberPower (1/2) (uniformRootInput u)‖^2+‖u.val‖^2) := by
  exact physicalPointwiseConfigurationIMS_error
    (densityPartitionInner (Real.toNNReal ((α^2)⁻¹)) δ) (densityPartitionOuter (Real.toNNReal ((α^2)⁻¹)) δ)
    (densityPartitionInner_measurable _ _) (densityPartitionOuter_measurable _ _)
    (densityPartition_identity _ δ) (densityPartitionInner_permutation _ _) (densityPartitionOuter_permutation _ _)
    (4*Real.pi^2*δ⁻¹^2*α⁻¹^4) (by positivity)
    (fun n => ae_of_all _ (fun Y => densityPartition_scaled_increment δ hδ α n Y)) α hα u

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

theorem fullSpacePhysical_energy_budget (D : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (α : ℝ) (hα : 1 ≤ α) (u : FreeFormDomain),
      ‖u.val‖=1 →
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
        (show freeFormOperator.domain from u)).re ≤ StrongCoupling.Pekar.massEnergy 1+D →
      ‖freeMomentumModulus ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖^2+
        α⁻¹^2*‖physicalNumberPower (1/2) (uniformRootInput u)‖^2 ≤ K := by
  obtain ⟨ι,B,_⟩ := exists_hilbertBasis ℂ OneBoson
  obtain ⟨C,hC,hco⟩ := fullSpacePhysicalForm_uniform_coercivity B
  refine ⟨2*(|StrongCoupling.Pekar.massEnergy 1|+|D|+C+1),by positivity,?_⟩
  intro α hα u hu hE
  have hc := hco α hα u
  rw [hu,one_pow,mul_one] at hc
  have he := le_abs_self (StrongCoupling.Pekar.massEnergy 1)
  have hd := le_abs_self D
  linarith only [hc,hE,he,hd]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

theorem exists_approximateGroundStatePreparation :
    ∃ C₁ C A : ℝ, 0 < C₁ ∧ 0 < C ∧ 1 ≤ A ∧
      ∀ (α : ℝ) (hα : 1 ≤ α), A ≤ α → ∃ z : FreeFormDomain,
        ‖z.val‖=1 ∧
        (fullSpacePhysicalForm α hα (show freeFormOperator.domain from z)
          (show freeFormOperator.domain from z)).re ≤ fullSpacePhysicalBottom α hα+C*α⁻¹^4 ∧
        (∀ n : ℕ, C₁*α^2 < (n:ℝ) → bochnerCoordinate volume Sector n z.val=0) ∧
        JointConfigurationSupported z.val
          {x | empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) x < collectiveCenterWorkingRadius/8} := by
  obtain ⟨C₁,D,A₀,hC₁,hD,hA₀,hnumber⟩ := exists_number_prepared_approximate_bottom
  let δ := collectiveCenterWorkingRadius/8
  have hδ : 0 < δ := by dsimp only [δ]; exact div_pos collectiveCenterWorkingRadius_pos (by norm_num)
  obtain ⟨ι,B,_⟩ := exists_hilbertBasis ℂ OneBoson
  obtain ⟨Cg,hCg,hgap⟩ := fullSpaceExteriorGap B C₁ (δ/2) hC₁.le (by positivity)
  let g := exteriorGapSize Cg
  have hg : 0 < g := (exteriorGap_rates Cg hCg).1
  obtain ⟨K,hK,hbudgetAll⟩ := fullSpacePhysical_energy_budget D
  let F := physicalConfigurationIMSConstant*(4*Real.pi^2*δ⁻¹^2)*(K+1)
  have hF : 0 ≤ F := by
    have hI := physicalConfigurationIMSConstant_pos
    dsimp only [F]
    positivity
  obtain ⟨A₁,hA₁,hrate⟩ := exists_inverseFourth_threshold (2*(D+F+1)) g hg
  let A := max A₀ (max (exteriorGapThreshold Cg) A₁)
  have hA : 1 ≤ A := hA₀.trans (le_max_left _ _)
  refine ⟨C₁,D+2*F,A,hC₁,by positivity,hA,?_⟩
  intro α hα hlarge
  have hαpos : 0 < α := by linarith only [hα]
  have hlarge₀ : A₀ ≤ α := (le_max_left _ _).trans hlarge
  have hlargeg : exteriorGapThreshold Cg ≤ α :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hlarge
  have hlarge₁ : A₁ ≤ α := ((le_max_right _ _).trans (le_max_right _ _)).trans hlarge
  obtain ⟨u,hu,he,hwindow⟩ := hnumber α hα hlarge₀
  let v := densityPartitionInnerFormInput α δ u
  let w := densityPartitionOuterFormInput α δ u
  let E := fullSpacePhysicalBottom α hα
  let τ := α⁻¹^4
  let β := ‖w.val‖^2
  let q := (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u) (show freeFormOperator.domain from u)).re
  let qX := (fullSpacePhysicalForm α hα (show freeFormOperator.domain from v) (show freeFormOperator.domain from v)).re
  let qY := (fullSpacePhysicalForm α hα (show freeFormOperator.domain from w) (show freeFormOperator.domain from w)).re
  have hτ : 0 ≤ τ := by dsimp only [τ]; positivity
  have hτone : τ ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hαpos.le) ((inv_le_one₀ hαpos).mpr hα)
  have hβ : 0 ≤ β := sq_nonneg _
  have hEcap : q ≤ StrongCoupling.Pekar.massEnergy 1+D := by
    have hE := fullSpacePhysicalBottom_le_ePek α hα
    have hprod := mul_le_mul_of_nonneg_left hτone hD.le
    change q ≤ E+D*τ at he
    dsimp only [E] at he
    nlinarith only [he,hE,hprod]
  have hbudget := hbudgetAll α hα u hu hEcap
  have hnorm := densityPartitionFormInputs_norm α δ u
  rw [hu,one_pow] at hnorm
  have hvnorm : ‖v.val‖^2=1-β := by dsimp only [v,β,w]; linarith only [hnorm]
  have hX : E*(1-β) ≤ qX := by
    have h := fullSpacePhysicalBottom_lower_bound α hα v
    rw [hvnorm] at h
    exact h
  have hY : (E+g)*β ≤ qY := by
    have hg' := hgap α hα hlargeg w
      (densityPartitionOuterFormInput_preserves_window α δ (C₁*α^2) u hwindow)
      (densityPartitionOuterFormInput_supported α δ hδ u)
    have hEY : E+g ≤ StrongCoupling.Pekar.massEnergy 1+g := by
      have h := fullSpacePhysicalBottom_le_ePek α hα
      dsimp only [E]
      linarith only [h]
    exact (mul_le_mul_of_nonneg_right hEY hβ).trans hg'
  let κ := 4*Real.pi^2*δ⁻¹^2*α⁻¹^4
  have hκ : 0 ≤ κ := by dsimp only [κ]; positivity
  have herr := densityPartitionFormInputs_error α δ hα hδ u
  rw [hu,one_pow] at herr
  have hbudget' :
      ‖freeMomentumModulus ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖^2+
        α⁻¹^2*‖physicalNumberPower (1/2) (uniformRootInput u)‖^2+1 ≤ K+1 := by
    linarith only [hbudget]
  have hm := mul_le_mul_of_nonneg_left hbudget'
    (mul_nonneg physicalConfigurationIMSConstant_pos.le hκ)
  have hfactor : physicalConfigurationIMSConstant*κ*(K+1)=F*τ := by dsimp only [F,κ,τ]; ring
  have herr' : |qX+qY-q| ≤ F*τ := herr.trans (hm.trans_eq hfactor)
  have hloc : qX+qY ≤ q+F*τ := by
    have h := (abs_le.mp herr').2
    linarith only [h]
  have hq : q ≤ E+D*τ := he
  have hsmall : 2*(D+F+1)*τ ≤ g := hrate α hlarge₁
  obtain ⟨hhalf,henergy⟩ := exactBottomLocalization_rate hg hD.le hF hτ hβ hsmall hX hY hq hloc
  have hv : v.val ≠ 0 := by
    intro hz
    have hn : ‖v.val‖^2=0 := by rw [hz,norm_zero]; norm_num
    nlinarith only [hvnorm,hn,hhalf]
  let z : FreeFormDomain := ((‖v.val‖⁻¹:ℝ):ℂ) • v
  have hz : ‖z.val‖=1 := freeFormDomain_normalized_val_norm v hv
  refine ⟨z,hz,?_,?_,?_⟩
  · have hden : 0 < 1-β := by linarith only [hhalf]
    have hmul := (div_le_iff₀ hden).mp henergy
    have hnormform := fullSpacePhysicalForm_normalization α hα v hv
    rw [hvnorm] at hnormform
    apply (mul_le_mul_iff_right₀ hden).mp
    calc
      _ = qX := hnormform.symm
      _ ≤ (E+(D+2*F)*τ)*(1-β) := hmul
      _ = _ := mul_comm _ _
  · intro n hn
    have hvwin : bochnerCoordinate volume Sector n v.val=0 :=
      densityPartitionInnerFormInput_preserves_window α δ (C₁*α^2) u hwindow n hn
    change bochnerCoordinate volume Sector n (((‖v.val‖⁻¹:ℝ):ℂ) • v.val)=0
    rw [map_smul,hvwin,smul_zero]
  · exact jointConfigurationSupported_smul _ v.val _
      (densityPartitionInnerFormInput_supported α δ hδ u)

end Spatial.Analysis

end
end
