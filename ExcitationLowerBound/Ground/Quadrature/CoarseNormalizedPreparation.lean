import ExcitationLowerBound.Ground.Displacement.CoarseShiftedPreparation
import ExcitationLowerBound.Ground.Quadrature.CoarseCutoffRates
import ExcitationLowerBound.Ground.Quadrature.RelativeBottomCutoffEnergy
import ExcitationLowerBound.Tube.Partition.ConfigurationFiberNumberInputs
import StrongCoupling.Classical.Minimizers.Centered

/-!
# Coarse Normalized Preparation
-/

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

private lemma coarse_retained_error (Ce Ci α M β : ℝ) (hCe : 0 ≤ Ce) (hCi : 0 ≤ Ci)
    (hβ : β ≤ 1/2) (hscale : M⁻¹^2 ≤ α⁻¹^2) :
    (Ce*α⁻¹^2+Ci/M^2)/(1-β) ≤ (2*(Ce+Ci))*α⁻¹^2 := by
  have hd : 0 < 1-β := by linarith only [hβ]
  have hM := mul_le_mul_of_nonneg_left hscale hCi
  have hM' : Ci/M^2 ≤ Ci*α⁻¹^2 := by
    simpa only [div_eq_mul_inv,inv_pow] using hM
  have hnum : Ce*α⁻¹^2+Ci/M^2 ≤ (Ce+Ci)*α⁻¹^2 := by
    nlinarith only [hM']
  apply (div_le_iff₀ hd).mpr
  have hm := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ 1-β by linarith only [hβ])
    (show 0 ≤ (2*(Ce+Ci))*α⁻¹^2 by positivity)
  nlinarith only [hnum,hm]

/-- source normalized cutoff state with BOTH the relative-bottom energy
estimate and the actual coarse translation quadrature bound. All original
operators/domains are retained; the cutoff acts on the same displaced state. -/
theorem exists_coarseNormalizedPreparation :
    ∃ D Ce A : ℝ, 0 < D ∧ 0 < Ce ∧ 1 ≤ A ∧
      ∀ (α : ℝ) (ha : 1 ≤ α), A ≤ α → ∃ z : FreeFormDomain,
        ‖z.val‖=1 ∧
        (cutoff Sector ⌊sharpQuadratureCutoffFraction α*α^2⌋₊).compLp z.val=z.val ∧
        (1/4:ℝ)*pekarTranslationFieldForm (uniformRootInput z) ≤
          D+D*Real.sqrt (sharpQuadratureCutoffFraction α)*
            ‖physicalNumberPower (1/2) (uniformRootInput z)‖^2 ∧
        constantWeylPhysicalEnergy α ha ((α:ℂ) • StrongCoupling.Pekar.centeredField) z ≤
          fullSpacePhysicalBottom α ha+Ce*α⁻¹^2 := by
  obtain ⟨B,Dstar,Ce,A0,hB,hDstar,hCe,hA0,hprep⟩ := exists_coarseShiftedPreparation
  obtain ⟨Lχ,Lη,hLχ,hLη⟩ := exists_smoothNumberPartition_lipschitz
  let χ := smoothNumberPartitionFirst
  let η := smoothNumberPartitionSecond
  let hχ := smoothNumberPartitionFirst_abs_le
  let hη := smoothNumberPartitionSecond_abs_le
  have hone : ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 → χ t=1 := fun t _ ht => (smoothNumberPartition_below t ht).1
  have hzero : ∀ t : ℝ, 1 ≤ t → χ t=0 := smoothNumberPartition_above
  have hηzero : ∀ t : ℝ, t ≤ 1/2 → η t=0 := fun t ht => (smoothNumberPartition_below t ht).2
  obtain ⟨Ci,hCi,hims⟩ := exactBottomCutoffEnergy χ η hχ hη smoothNumberPartition_identity
    Lχ Lη hLχ hLη hηzero B hB
  obtain ⟨Aq,D,hAq,hD,hquad⟩ := coarseTranslationQuadrature χ hχ smoothNumberPartitionFirst_nonneg
    Lχ hLχ hone hzero B Dstar
  obtain ⟨Aβ,hAβ,hβsmall⟩ := exists_sharpQuadrature_mass_threshold (2*B)
  let A := max A0 (max Aq Aβ)
  have hA : 1 ≤ A := hA0.trans (le_max_left _ _)
  refine ⟨D,2*(Ce+Ci),A,hD,by positivity,hA,?_⟩
  intro α ha hlarge
  have hp : 0 < α := lt_of_lt_of_le zero_lt_one ha
  have hlarge0 : A0 ≤ α := (le_max_left _ _).trans hlarge
  have hlargeq : Aq ≤ α := ((le_max_left _ _).trans (le_max_right _ _)).trans hlarge
  have hlargeβ : Aβ ≤ α := ((le_max_right _ _).trans (le_max_right _ _)).trans hlarge
  obtain ⟨w,U,hUw,hwnorm,hkin,hfree,hmean,hRN,hDensity,hE⟩ := hprep α ha hlarge0
  have hUnorm : ‖U.val‖=1 := (congrArg norm hUw).trans hwnorm
  let M := sharpQuadratureNumberScale α
  have hM : 1 ≤ M := sharpQuadratureNumberScale_one α ha
  have hMp : 0 < M := lt_of_lt_of_le zero_lt_one hM
  let X := numberProfileFormInput χ hχ M w
  let Y := numberProfileFormInput η hη M w
  let z := normalizedNumberProfileFormInput χ hχ M w
  let Z := normalizedPhysicalNumberProfileInput χ hχ M U
  let β := ‖Y.val‖^2
  have hXvalue : X.val=(physicalNumberProfileInput χ hχ M U).val :=
    congrArg (amplify volume (numberProfileMultiplier χ hχ M)) hUw.symm
  have hpart : β=1-‖X.val‖^2 :=
    (numberProfile_retained_mass χ η hχ hη smoothNumberPartition_identity M hM hηzero w hwnorm).1
  have hret := translationQuadrature_retained_mass χ hχ hone B α ha U hUnorm hmean
  have hhalf : 1-‖X.val‖^2 ≤ (1/2:ℝ) := by
    rw [hXvalue]
    exact hret.2.trans (hβsmall α hlargeβ)
  have hβ : β ≤ 1/2 := hpart.le.trans hhalf
  have hβlt : β < 1 := by linarith only [hβ]
  have hxnorm : ‖X.val‖^2=1-β := by linarith only [hpart]
  have henergy := hims α ha M hM w hwnorm hkin hfree hβlt (Ce*α⁻¹^2) hE
  have herr := coarse_retained_error Ce Ci α M β hCe.le hCi.le hβ
    (coarseCutoff_number_scale_bounds α ha).2
  have hnormEnergy := normalizedNumberProfileFormInput_energy α ha ((α:ℂ) • StrongCoupling.Pekar.centeredField) χ hχ M w
  have hden : ‖(numberProfileFormInput χ hχ M w).val‖^2=1-β := hxnorm
  rw [hden] at hnormEnergy
  have henergyZ : constantWeylPhysicalEnergy α ha ((α:ℂ) • StrongCoupling.Pekar.centeredField) z ≤
      fullSpacePhysicalBottom α ha+(2*(Ce+Ci))*α⁻¹^2 :=
    hnormEnergy.le.trans (henergy.trans (add_le_add le_rfl herr))
  obtain ⟨hZnorm,hZquad⟩ := hquad α hlargeq U hUnorm hRN hmean hDensity
  have hzvalue : z.val=Z.val := normalizedNumberProfileFormInput_value χ hχ M w U hUw.symm
  have hznorm : ‖z.val‖=1 := (congrArg norm hzvalue).trans hZnorm
  have hZcut := normalizedPhysicalNumberProfileInput_cutoff χ hχ M hMp hzero U
  have hzcut : (cutoff Sector ⌊sharpQuadratureCutoffFraction α*α^2⌋₊).compLp z.val=z.val := by
    change (cutoff Sector ⌊M⌋₊).compLp z.val=z.val
    rw [hzvalue]
    exact hZcut
  have hroot : fiberPhysicalNumberRootInput Z=uniformRootInput z := by
    apply Subtype.ext
    rw [fiberPhysicalNumberRootInput_value,uniformRootInput_val,freeFormDomainInclusion_apply]
    exact hzvalue.symm
  have hquadZ : (1/4:ℝ)*pekarTranslationFieldForm (uniformRootInput z) ≤
      D+D*Real.sqrt (sharpQuadratureCutoffFraction α)*
        ‖physicalNumberPower (1/2) (uniformRootInput z)‖^2 := by
    rw [← hroot]
    exact hZquad
  exact ⟨z,hznorm,hzcut,hquadZ,henergyZ⟩

end Spatial.Analysis

end
end
