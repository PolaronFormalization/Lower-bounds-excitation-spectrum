import ExcitationLowerBound.Ground.Displacement.CenteringDensityObservable
import ExcitationLowerBound.Ground.Displacement.InverseFourthSpatialTail
import ExcitationLowerBound.Ground.Displacement.UnshiftedCenteredSupport
import ExcitationLowerBound.Ground.Displacement.GaussianLiftScoreObservable
import ExcitationLowerBound.Ground.Displacement.PekarTranslationDensityMoment
import ExcitationLowerBound.Ground.Displacement.PhysicalNumberProfileGraphs
import ExcitationLowerBound.Ground.Preparation.ApproximateGroundStatePreparation
import ExcitationLowerBound.Ground.Preparation.NumberCutoffFormLift
import StrongCoupling.Analysis.Spectral.DiagonalTrace
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Hessian.Covariance
import StrongCoupling.Classical.Hessian.SquareRoot
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Occupation.OccupationBasis

/-!
# Coarse Shifted Preparation
-/

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis
open Spatial.Bosons

/-- The original Born score-square integral is the sum of the three actual
scaled density-vector norms, on the original strong number domain. -/
theorem jointConfigurationScoreSquared_integral (α : ℝ) (N : ℕ)
    (U : physicalNumberOperator.domain) (hcut : (cutoff Sector N).compLp U.val=U.val) :
    (∫ c, jointConfigurationScoreSquared α c ∂jointConfigurationMeasure U.val)=
      ∑ j : Fin 3, ‖((α⁻¹^2:ℝ):ℂ) • physicalBoundedDensityOnNumber
        (pekarTranslationScore j) (pekarTranslationScore_measurable j)
        pekarTranslationScoreNormBound pekarTranslationScoreNormBound_nonneg
        (pekarTranslationScore_abs_le j) U‖^2 := by
  have hcoord (j : Fin 3) := empiricalDensity_variance_norm
    (pekarTranslationScore j) (pekarTranslationScore_measurable j)
    pekarTranslationScoreNormBound pekarTranslationScoreNormBound_nonneg
    (pekarTranslationScore_abs_le j) α 0 N U hcut
  have hpoint (c : JointConfiguration) : jointConfigurationScoreSquared α c=
      ∑ j : Fin 3, |(∫ y, pekarTranslationScore j y ∂scaledEmpiricalConfigurationMeasure α c.2)-0|^2 := by
    let : IsFiniteMeasure (scaledEmpiricalConfigurationMeasure α c.2) := by
      unfold scaledEmpiricalConfigurationMeasure
      infer_instance
    unfold jointConfigurationScoreSquared
    rw [PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro j _
    rw [Real.norm_eq_abs,centerScoreMap_apply]
    simp only [sub_zero]
  calc
    _ = ∫ c, ∑ j : Fin 3,
        |(∫ y, pekarTranslationScore j y ∂scaledEmpiricalConfigurationMeasure α c.2)-0|^2
          ∂jointConfigurationMeasure U.val := integral_congr_ae (ae_of_all _ hpoint)
    _ = ∑ j : Fin 3, ∫ c,
        |(∫ y, pekarTranslationScore j y ∂scaledEmpiricalConfigurationMeasure α c.2)-0|^2
          ∂jointConfigurationMeasure U.val := integral_finsetSum _ (fun j _ => (hcoord j).1)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      simpa only [Complex.ofReal_zero,zero_smul,sub_zero] using (hcoord j).2

/-- Source D_rho is literally G alpha² times the same original Born
score-square expectation on the original Weyl image. -/
theorem pekarTranslationDensityMoment_born (α : ℝ) (N : ℕ)
    (U : physicalNumberOperator.domain)
    (hcut : (cutoff Sector N).compLp (constantWeylNumberInput ((α:ℂ) • StrongCoupling.Pekar.centeredField) U).val=
      (constantWeylNumberInput ((α:ℂ) • StrongCoupling.Pekar.centeredField) U).val) :
    pekarTranslationDensityMoment α U=StrongCoupling.Pekar.fieldTranslationGramConstant*α^2*
      ∫ c, jointConfigurationScoreSquared α c
        ∂jointConfigurationMeasure (constantWeylNumberInput ((α:ℂ) • StrongCoupling.Pekar.centeredField) U).val := by
  rw [jointConfigurationScoreSquared_integral α N _ hcut]
  rfl

/-- Exact source nonsharp density budget from the centered original state. -/
theorem pekarTranslationDensityMoment_le_of_score (α C : ℝ) (ha : 1 ≤ α) (N : ℕ)
    (U : physicalNumberOperator.domain)
    (hcut : (cutoff Sector N).compLp (constantWeylNumberInput ((α:ℂ) • StrongCoupling.Pekar.centeredField) U).val=
      (constantWeylNumberInput ((α:ℂ) • StrongCoupling.Pekar.centeredField) U).val)
    (hscore : (∫ c, jointConfigurationScoreSquared α c
      ∂jointConfigurationMeasure (constantWeylNumberInput ((α:ℂ) • StrongCoupling.Pekar.centeredField) U).val) ≤ C*α⁻¹^2) :
    pekarTranslationDensityMoment α U ≤ StrongCoupling.Pekar.fieldTranslationGramConstant*C := by
  rw [pekarTranslationDensityMoment_born α N U hcut]
  have h := mul_le_mul_of_nonneg_left hscore
    (mul_nonneg StrongCoupling.Pekar.fieldTranslationGramConstant_pos.le (sq_nonneg α))
  have hn : α ≠ 0 := by linarith only [ha]
  exact h.trans_eq (by field_simp [hn])

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

private lemma momentum_norm_le_of_physical_budget (α K : ℝ) (hK : 0 ≤ K) (Ψ : FreeFormDomain)
    (hb : ‖freeMomentumModulus ⟨Ψ.val,freeForm_momentum_mem
      (show freeFormOperator.domain from Ψ)⟩‖^2+
      α⁻¹^2*‖physicalNumberPower (1/2) (uniformRootInput Ψ)‖^2 ≤ K) :
    ‖freeMomentumModulus ⟨Ψ.val,freeForm_momentum_mem
      (show freeFormOperator.domain from Ψ)⟩‖ ≤ Real.sqrt K := by
  apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg K)).mp
  rw [Real.sq_sqrt hK]
  nlinarith only [hb,mul_nonneg (sq_nonneg α⁻¹)
    (sq_nonneg ‖physicalNumberPower (1/2) (uniformRootInput Ψ)‖)]

/-- Source relative-bottom displaced preparation on the original joint form
and strong number domains. Every uniform budget is derived from the same
prepared physical state, before the small number cutoff. -/
theorem exists_coarseShiftedPreparation :
    ∃ B Dstar Ce A : ℝ, 0 < B ∧ 0 < Dstar ∧ 0 < Ce ∧ 1 ≤ A ∧
      ∀ (α : ℝ) (ha : 1 ≤ α), A ≤ α →
      ∃ (w : FreeFormDomain) (U : physicalNumberOperator.domain), U.val=w.val ∧ ‖w.val‖=1 ∧
        ‖freeMomentumModulus ⟨w.val,freeForm_momentum_mem
          (show freeFormOperator.domain from w)⟩‖+‖w.val‖ ≤ B ∧
        ‖freeFormNumberMap w‖ ≤ B*α ∧
        α⁻¹^2*‖physicalNumberPower (1/2) (fiberPhysicalNumberRootInput U)‖^2 ≤
          B*densityObservableRate α ∧
        ‖physicalStrongNumberHalfFamily U‖ ≤ B*α ∧
        pekarTranslationDensityMoment α U ≤ Dstar ∧
        constantWeylPhysicalEnergy α ha ((α:ℂ) • StrongCoupling.Pekar.centeredField) w ≤
          fullSpacePhysicalBottom α ha+Ce*α⁻¹^2 := by
  obtain ⟨C0,D,C,A,hC0,hD,hC,hA,hprep⟩ := exists_centeredCondensedApproximateBottom
  obtain ⟨K,hK,hbudget⟩ := fullSpacePhysical_energy_budget D
  let B := K+C+Real.sqrt (C+1)+Real.sqrt K+3
  have hB : 0 < B := by dsimp only [B]; positivity
  have hCB : C ≤ B := by dsimp only [B]; linarith [Real.sqrt_nonneg (C+1),Real.sqrt_nonneg K]
  have hRN : Real.sqrt (C+1) ≤ B := by dsimp only [B]; linarith [Real.sqrt_nonneg K]
  have hkinB : Real.sqrt K+1 ≤ B := by dsimp only [B]; linarith [Real.sqrt_nonneg (C+1)]
  refine ⟨B,StrongCoupling.Pekar.fieldTranslationGramConstant*D,D,A,hB,
    mul_pos StrongCoupling.Pekar.fieldTranslationGramConstant_pos hD,hD,hA,?_⟩
  intro α ha hlarge
  have hp : 0 < α := lt_of_lt_of_le zero_lt_one ha
  obtain ⟨Ψ,hΨ,hcut,hE,hscore,hcond⟩ :=
    hprep (occupationFockHilbertBasis StrongCoupling.Pekar.hessianComplexBasis) α ha hlarge
  let w := pekarDisplacedFormInput α Ψ
  obtain ⟨U,hU,hpair,hrel,hsecond,hscaled⟩ := hcond.2.2
  have hUw : U.val=w.val := hU
  have hwnorm : ‖w.val‖=1 := (pekarDisplacedFormInput_norm α Ψ).trans hΨ
  have hUnorm : ‖U.val‖=1 := (congrArg norm hUw).trans hwnorm
  have hmean : α⁻¹^2*‖physicalNumberPower (1/2) (fiberPhysicalNumberRootInput U)‖^2 ≤
      C*densityObservableRate α := by
    rw [densityObservable_numberRoot_value w U hUw]
    exact hcond.1
  have hRNbound := physicalStrongNumberHalfFamily_le_of_condensation C α hC.le ha U hUnorm hmean
  have hRNboundB : ‖physicalStrongNumberHalfFamily U‖ ≤ B*α :=
    hRNbound.trans (mul_le_mul_of_nonneg_right hRN hp.le)
  have hfree : ‖freeFormNumberMap w‖ ≤ B*α := by
    rw [← physicalStrongNumberHalfFamily_norm_eq_freeFormNumberMap w U hUw]
    exact hRNboundB
  have hrate : 0 ≤ densityObservableRate α := Real.rpow_nonneg hp.le _
  have hmeanB := hmean.trans (mul_le_mul_of_nonneg_right hCB hrate)
  have hi : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
  have hi2 : α⁻¹^2 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hp.le) hi
  have hEcap : (fullSpacePhysicalForm α ha (show freeFormOperator.domain from Ψ)
      (show freeFormOperator.domain from Ψ)).re ≤ StrongCoupling.Pekar.massEnergy 1+D := by
    have hd := mul_le_mul_of_nonneg_left hi2 hD.le
    have htrial := fullSpacePhysicalBottom_le_ePek α ha
    nlinarith only [hE,hd,htrial]
  have hbudgetΨ := hbudget α ha Ψ hΨ hEcap
  have hpΨ := momentum_norm_le_of_physical_budget α K hK.le Ψ hbudgetΨ
  have hkin : ‖freeMomentumModulus ⟨w.val,freeForm_momentum_mem
      (show freeFormOperator.domain from w)⟩‖+‖w.val‖ ≤ B := by
    have he := congrArg₂ (fun x y : ℝ => x+y)
      (pekarDisplacedFormInput_momentum_norm α Ψ) hwnorm
    exact he.le.trans ((add_le_add hpΨ le_rfl).trans hkinB)
  have hImage : (constantWeylNumberInput ((α:ℂ) • StrongCoupling.Pekar.centeredField) U).val=Ψ.val := by
    change fiberWeylUnitary (fun _ => (α:ℂ) • StrongCoupling.Pekar.centeredField) stronglyMeasurable_const U.val=Ψ.val
    rw [hUw]
    change (constantWeylFormInput ((α:ℂ) • StrongCoupling.Pekar.centeredField) (pekarDisplacedFormInput α Ψ)).val=Ψ.val
    rw [pekarDisplacedFormInput_inverse]
  have hcutU : (cutoff Sector ⌊C0*α^2⌋₊).compLp
      (constantWeylNumberInput ((α:ℂ) • StrongCoupling.Pekar.centeredField) U).val=
      (constantWeylNumberInput ((α:ℂ) • StrongCoupling.Pekar.centeredField) U).val := by rw [hImage]; exact hcut
  have hscoreU : (∫ c, jointConfigurationScoreSquared α c
      ∂jointConfigurationMeasure (constantWeylNumberInput ((α:ℂ) • StrongCoupling.Pekar.centeredField) U).val) ≤ D*α⁻¹^2 := by
    rw [hImage]
    exact hscore
  have hDensity := pekarTranslationDensityMoment_le_of_score α D ha ⌊C0*α^2⌋₊ U hcutU hscoreU
  have hshift : constantWeylPhysicalEnergy α ha ((α:ℂ) • StrongCoupling.Pekar.centeredField) w=
      (fullSpacePhysicalForm α ha (show freeFormOperator.domain from Ψ)
        (show freeFormOperator.domain from Ψ)).re := by
    unfold constantWeylPhysicalEnergy
    rw [show constantWeylFormInput ((α:ℂ) • StrongCoupling.Pekar.centeredField) w=Ψ from pekarDisplacedFormInput_inverse α Ψ]
  exact ⟨w,U,hUw,hwnorm,hkin,hfree,hmeanB,hRNboundB,hDensity,hshift.le.trans hE⟩

end Spatial.Analysis

end
end
