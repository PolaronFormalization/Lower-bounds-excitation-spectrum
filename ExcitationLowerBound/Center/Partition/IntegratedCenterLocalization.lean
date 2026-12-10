import ExcitationLowerBound.Center.Measure.CollectiveCenterWorkingRadius
import ExcitationLowerBound.Center.Partition.CenterPartitionFullPairingSlices
import ExcitationLowerBound.Center.Partition.FullSpaceTranslationSingularForm
import ExcitationLowerBound.Center.Partition.PhysicalKernelElectronTranslation
import ExcitationLowerBound.Electron.Cutoff.PhysicalNumberWindowCutoff
import ExcitationLowerBound.Ground.Preparation.ApproximateGroundStatePreparation
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Basic

/-!
# Integrated Center Localization
-/

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons

/-- The auxiliary mode basis used by the existing second quantization has
no effect on the actual simultaneous full-space spatial translation. -/
theorem fullSpaceTranslation_basis_independent {J K : Type*}
    (B : HilbertBasis J ℂ OneBoson) (C : HilbertBasis K ℂ OneBoson)
    (a : Spatial.EuclideanSpace3) (U : ElectronPhononSpace) :
    fullSpaceTranslation B a U=fullSpaceTranslation C a U := by
  apply jointConfigurationKernel_ext
  intro n
  exact (jointConfigurationKernel_fullTranslation B a U n).trans
    (jointConfigurationKernel_fullTranslation C a U n).symm

/-- The source kinetic and number norms are preserved separately. -/
theorem fullSpaceTranslationFormInput_physical_norms {J : Type*}
    (B : HilbertBasis J ℂ OneBoson) (a : Spatial.EuclideanSpace3) (u : FreeFormDomain) :
    ‖(fullSpaceTranslationFormInput B a u).val‖=‖u.val‖ ∧
    ‖freeMomentumModulus (freeFormMomentumModulusInput (fullSpaceTranslationFormInput B a u))‖=
      ‖freeMomentumModulus (freeFormMomentumModulusInput u)‖ ∧
    ‖physicalNumberPower (1/2) (SpatialInteraction.GrossTransform.uniformRootInput (fullSpaceTranslationFormInput B a u))‖=
      ‖physicalNumberPower (1/2) (SpatialInteraction.GrossTransform.uniformRootInput u)‖ := by
  refine ⟨(fullSpaceTranslation B a).norm_map _,?_,?_⟩
  · exact (congrArg norm (fullSpaceTranslationFormInput_momentum B a u)).trans
      ((fullSpaceTranslation B a).norm_map _)
  · exact (congrArg norm (fullSpaceTranslationFormInput_number B a u)).trans
      ((fullSpaceTranslation B a).norm_map _)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}

/-- Covariance of the actual canonical center on its original supporting tube. -/
theorem empiricalMeasure_center_translate (α δ : ℝ) (hδ : δ ≤ collectiveCenterTubeRadius)
    (a : Spatial.EuclideanSpace3) (c : JointConfiguration)
    (hc : empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c < δ) :
    collectiveCenter (empiricalMeasure α (jointConfigurationTranslate a c))=
      collectiveCenter (empiricalMeasure α c)+a := by
  have ht : empiricalMeasure α c ∈ collectiveCenterTube := by
    refine ⟨?_,lt_of_lt_of_le hc hδ⟩
    unfold empiricalMeasure scaledEmpiricalConfigurationMeasure
    infer_instance
  rw [empiricalMeasure_translate]
  exact collectiveCenter_translate _ ht a

/-- Translating a component centered near q by -q gives the literal
center-zero radius condition, with exactly the same inner tube. -/
theorem fullSpaceTranslation_centered_support (B : HilbertBasis J ℂ OneBoson)
    (α δ L : ℝ) (hδ : δ ≤ collectiveCenterTubeRadius) (q : Spatial.EuclideanSpace3)
    (U : ElectronPhononSpace)
    (hU : JointConfigurationSupported U {c |
      empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c < δ ∧
      ‖collectiveCenter (empiricalMeasure α c)-q‖ ≤ L}) :
    JointConfigurationSupported (fullSpaceTranslation B (-q) U) {c |
      empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c < δ ∧
      ‖collectiveCenter (empiricalMeasure α c)‖ ≤ L} := by
  have h := jointConfigurationSupported_fullTranslation B (-q) U _ hU
  have hs : {c : JointConfiguration | jointConfigurationTranslate q c ∈ {x |
      empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) x < δ ∧
      ‖collectiveCenter (empiricalMeasure α x)-q‖ ≤ L}} = {c |
      empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c < δ ∧
      ‖collectiveCenter (empiricalMeasure α c)‖ ≤ L} := by
    ext c
    change (empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) (jointConfigurationTranslate q c) < δ ∧
      ‖collectiveCenter (empiricalMeasure α (jointConfigurationTranslate q c))-q‖ ≤ L) ↔ _
    rw [empiricalOrbitDistance_translate]
    by_cases hc : empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c < δ
    · rw [empiricalMeasure_center_translate α δ hδ q c hc]
      simp only [add_sub_cancel_right,Set.mem_ofPred_eq]
    · simp only [Set.mem_ofPred_eq,hc,false_and]
  simp only [neg_neg,hs] at h
  exact h

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators SpatialInteraction.GrossTransform
variable {J : Type*}

/-- Actual normalized center-zero component at cost O(alpha^-2), uniformly
on a fixed physical energy sublevel and with the original cutoff and tube. -/
theorem exists_centered_component_cost (B : HilbertBasis J ℂ OneBoson) (D : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (hα : 1 ≤ α) (δ : ℝ),
    δ ≤ collectiveCenterWorkingRadius/4 → α⁻¹^2 < collectiveCenterWorkingRadius/4 →
    ∀ (N : ℕ) (u : FreeFormDomain), ‖u.val‖=1 →
    (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
      (show freeFormOperator.domain from u)).re ≤ StrongCoupling.Pekar.massEnergy 1+D →
    JointConfigurationSupported u.val
      {c | empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c < δ} →
    amplify (volume : Measure Spatial.EuclideanSpace3) (cutoff Sector N) u.val=u.val →
    ∃ z : FreeFormDomain, ‖z.val‖=1 ∧
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from z)
        (show freeFormOperator.domain from z)).re ≤
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
        (show freeFormOperator.domain from u)).re+C*α⁻¹^2 ∧
      amplify (volume : Measure Spatial.EuclideanSpace3) (cutoff Sector N) z.val=z.val ∧
      JointConfigurationSupported z.val {c |
        empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c < δ ∧
        ‖collectiveCenter (empiricalMeasure α c)‖ ≤ α⁻¹} := by
  obtain ⟨C,hC,hcost⟩ := exists_centerPartition_prepared_error_constant D
  refine ⟨C+1,by positivity,?_⟩
  intro α hα δ hδ hsmall N u hnorm hE hu hcut
  have ha : 0 < α := by linarith
  have hL : 0 < α⁻¹ := inv_pos.mpr ha
  have hη : 0 < α⁻¹^2 := sq_pos_of_pos hL
  obtain ⟨q,hq0,hwNorm,hwE⟩ := centerPartition_exists_normalized_component α hα δ α⁻¹ hL hδ hsmall N u hnorm hu hcut (α⁻¹^2) hη
  let v := centerPartitionFormInput α α⁻¹ q u
  let c : ℂ := ((‖v.val‖⁻¹:ℝ):ℂ)
  let w : FreeFormDomain := c • v
  let z := fullSpaceTranslationFormInput B (-q) w
  let E : FreeFormDomain → ℝ := fun t => (fullSpacePhysicalForm α hα
    (show freeFormOperator.domain from t) (show freeFormOperator.domain from t)).re
  let A := ∫ r : Spatial.EuclideanSpace3, E (centerPartitionFormInput α α⁻¹ r u)
  have hwN : ‖w.val‖=1 := hwNorm
  have hwEnergy : E w ≤ A+α⁻¹^2 := hwE
  have hav : |A-E u| ≤ C*α⁻¹^2 := hcost α hα δ hδ hsmall N u hnorm hE hu hcut
  have hzEnergy : E z=E w := fullSpacePhysicalForm_fullTranslation B α hα (-q) w
  have hloc := centerPartitionFormInput_supported α α⁻¹ hL q u _ hu
  have hwSupport : JointConfigurationSupported w.val {x |
      empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) x < δ ∧
      ‖collectiveCenter (empiricalMeasure α x)-q‖ ≤ α⁻¹} :=
    jointConfigurationSupported_smul c v.val _ hloc
  have hδtube : δ ≤ collectiveCenterTubeRadius := by
    have ht := collectiveCenterWorkingRadius_le_tube
    have hp := collectiveCenterWorkingRadius_pos
    linarith
  have hzSupport := fullSpaceTranslation_centered_support B α δ α⁻¹ hδtube q w.val hwSupport
  have hvCut := centerPartitionFormInput_cutoff α α⁻¹ q N u hcut
  have hwCut : amplify (volume : Measure Spatial.EuclideanSpace3) (cutoff Sector N) w.val=w.val := by
    change amplify (volume : Measure Spatial.EuclideanSpace3) (cutoff Sector N) (c • v.val)=c • v.val
    rw [map_smul,hvCut]
  refine ⟨z,((fullSpaceTranslation B (-q)).norm_map w.val).trans hwN,?_,
    fullSpaceTranslation_cutoff B (-q) N w.val hwCut,hzSupport⟩
  change E z ≤ E u+(C+1)*α⁻¹^2
  have hle := le_abs_self (A-E u)
  linarith only [hzEnergy,hwEnergy,hav,hle]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators SpatialInteraction.GrossTransform

/-- The integrated center localization on the original full space:
a normalized prepared state with the same hard number window and inner tube,
center radius alpha^-1 and physical energy at most bottom+C alpha^-2. -/
theorem exists_integratedCenterLocalization :
    ∃ C₁ C A : ℝ, 0 < C₁ ∧ 0 < C ∧ 1 ≤ A ∧
    ∀ (α : ℝ) (hα : 1 ≤ α), A ≤ α → ∃ z : FreeFormDomain,
      ‖z.val‖=1 ∧
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from z)
        (show freeFormOperator.domain from z)).re ≤ fullSpacePhysicalBottom α hα+C*α⁻¹^2 ∧
      (∀ n : ℕ, C₁*α^2 < (n:ℝ) → bochnerCoordinate volume Sector n z.val=0) ∧
      JointConfigurationSupported z.val {c |
        empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c < collectiveCenterWorkingRadius/8 ∧
        ‖collectiveCenter (scaledEmpiricalConfigurationMeasure α c.2)‖ ≤ α⁻¹} := by
  obtain ⟨C₁,D,A₀,hC₁,hD,hA₀,hprep⟩ := exists_approximateGroundStatePreparation
  obtain ⟨ι,B,_⟩ := exists_hilbertBasis ℂ OneBoson
  obtain ⟨C,hC,hcenter⟩ := exists_centered_component_cost B D
  let R := collectiveCenterWorkingRadius
  have hR : 0 < R := collectiveCenterWorkingRadius_pos
  let A := max A₀ (4/R+1)
  refine ⟨C₁,D+C,A,hC₁,add_pos hD hC,hA₀.trans (le_max_left _ _),?_⟩
  intro α hα hlarge
  have ha : 0 < α := by linarith
  have hi : 0 ≤ α⁻¹ := inv_nonneg.mpr ha.le
  have hi1 : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hα
  have hi2 : α⁻¹^2 ≤ 1 := pow_le_one₀ hi hi1
  have hi4 : α⁻¹^4 ≤ 1 := pow_le_one₀ hi hi1
  have hsmall : α⁻¹^2 < collectiveCenterWorkingRadius/4 := by
    have hlargeR : 4/R+1 ≤ α := (le_max_right _ _).trans hlarge
    have hc : (R/4)*(4/R)=1 := by field_simp
    have hm := mul_le_mul_of_nonneg_left hlargeR (div_pos hR (by norm_num : (0:ℝ)<4)).le
    have ht : 1 < (R/4)*α := by nlinarith
    have hinv : α⁻¹ < R/4 := (inv_lt_iff_one_lt_mul₀ ha).mpr ht
    have hisq : α⁻¹^2 ≤ α⁻¹ := by nlinarith [mul_nonneg hi (sub_nonneg.mpr hi1)]
    exact hisq.trans_lt hinv
  obtain ⟨u,hu,hEu,hwindow,hsupport⟩ := hprep α hα ((le_max_left _ _).trans hlarge)
  have hcap : (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
      (show freeFormOperator.domain from u)).re ≤ StrongCoupling.Pekar.massEnergy 1+D := by
    have he := fullSpacePhysicalBottom_le_ePek α hα
    have hd := mul_le_mul_of_nonneg_left hi4 hD.le
    linarith only [hEu,he,hd]
  have hB : 0 ≤ C₁*α^2 := mul_nonneg hC₁.le (sq_nonneg _)
  have hcut := cutoff_of_physicalSectorWindow (C₁*α^2) hB u.val hwindow
  have hδ : collectiveCenterWorkingRadius/8 ≤ collectiveCenterWorkingRadius/4 := by linarith only [collectiveCenterWorkingRadius_pos]
  obtain ⟨z,hz,hEz,hzCut,hzSupport⟩ := hcenter α hα (collectiveCenterWorkingRadius/8) hδ hsmall
    ⌊C₁*α^2⌋₊ u hu hcap hsupport hcut
  refine ⟨z,hz,?_,(physicalSectorWindow_iff_cutoff (C₁*α^2) hB z.val).mpr hzCut,hzSupport⟩
  have hrate : α⁻¹^4 ≤ α⁻¹^2 := by
    nlinarith [mul_nonneg (sq_nonneg α⁻¹) (sub_nonneg.mpr hi2)]
  have hd := mul_le_mul_of_nonneg_left hrate hD.le
  linarith only [hEu,hEz,hd]

end Spatial.Analysis

end
end
