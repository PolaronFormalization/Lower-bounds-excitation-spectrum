import ExcitationLowerBound.Center.Partition.CenterPartitionGraphContinuity
import ExcitationLowerBound.Ground.Displacement.FreeFormRadialNumberGraph
import ExcitationLowerBound.Ground.Displacement.LinfDensityCondensationVariance
import ExcitationLowerBound.Tube.Partition.ConfigurationFiberNumberInputs
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Basic

/-!
# Number Profile Multiplier
-/

section

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- Original full-state observable variance: strong N membership is derived
from the actual original Weyl image cutoff inside this theorem. -/
theorem densityObservable_form_variance (C₀ C₁ α : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 ≤ C₁)
    (ha : 1 ≤ α) (φ : OneBoson) (u : FreeFormDomain) (hunit : ‖u.val‖ ^ 2 = 1)
    (hcut : (cutoff Sector ⌊C₀ * α ^ 2⌋₊).compLp (constantWeylFormInput ((α : ℂ) • φ) u).val =
      (constantWeylFormInput ((α : ℂ) • φ) u).val)
    (hmean : α⁻¹ ^ 2 * ‖physicalNumberPower (1 / 2) (uniformRootInput u)‖ ^ 2 ≤ C₁ * densityObservableRate α)
    (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g) (B : ℝ) (hB : 0 ≤ B) (hb : ∀ y, |g y| ≤ B) :
    Integrable (fun cfg : JointConfiguration =>
      |(∫ y, g y ∂scaledEmpiricalConfigurationMeasure α cfg.2) - (∫ y, g y ∂fieldDensityMeasure φ)| ^ 2)
      (jointConfigurationMeasure (constantWeylFormInput ((α : ℂ) • φ) u).val) ∧
    (∫ cfg : JointConfiguration,
      |(∫ y, g y ∂scaledEmpiricalConfigurationMeasure α cfg.2) - (∫ y, g y ∂fieldDensityMeasure φ)| ^ 2
      ∂jointConfigurationMeasure (constantWeylFormInput ((α : ℂ) • φ) u).val) ≤
      B ^ 2 * densityCondensationVarianceConstant C₀ C₁ φ * densityObservableRate α := by
  obtain ⟨U, hU, _⟩ := densityObservable_exists_numberInput C₀ C₁ α hC₀ ha φ u hcut hmean
  have hi : (constantWeylNumberInput ((α : ℂ) • φ) U).val =
      (constantWeylFormInput ((α : ℂ) • φ) u).val := by
    change fiberWeylUnitary (fun _ => (α : ℂ) • φ) stronglyMeasurable_const U.val =
      fiberWeylUnitary (fun _ => (α : ℂ) • φ) stronglyMeasurable_const u.val
    rw [hU]
  have hu : ‖U.val‖ ^ 2 = 1 := by rw [hU, hunit]
  have hc : (cutoff Sector ⌊C₀ * α ^ 2⌋₊).compLp (constantWeylNumberInput ((α : ℂ) • φ) U).val =
      (constantWeylNumberInput ((α : ℂ) • φ) U).val := by rw [hi]; exact hcut
  have hm : α⁻¹ ^ 2 * ‖physicalNumberPower (1 / 2) (fiberPhysicalNumberRootInput U)‖ ^ 2 ≤
      C₁ * densityObservableRate α := by
    rw [densityObservable_numberRoot_value u U hU]
    exact hmean
  have h := unshiftedDensity_condensation_variance C₀ C₁ hC₀ hC₁ φ α ha U hu hc hm g hg B hB hb
  rw [hi] at h
  exact h

/-- Exact L-infinity class norm, for every bounded Borel representative, on
the original physical form state and its same cutoff. -/
theorem densityObservable_form_variance_linf (C₀ C₁ α : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 ≤ C₁)
    (ha : 1 ≤ α) (φ : OneBoson) (u : FreeFormDomain) (hunit : ‖u.val‖ ^ 2 = 1)
    (hcut : (cutoff Sector ⌊C₀ * α ^ 2⌋₊).compLp (constantWeylFormInput ((α : ℂ) • φ) u).val =
      (constantWeylFormInput ((α : ℂ) • φ) u).val)
    (hmean : α⁻¹ ^ 2 * ‖physicalNumberPower (1 / 2) (uniformRootInput u)‖ ^ 2 ≤ C₁ * densityObservableRate α)
    (F : Lp ℝ ∞ (volume : Measure Spatial.EuclideanSpace3))
    (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ y, |g y| ≤ B) (hclass : g =ᵐ[volume] F) :
    Integrable (fun cfg : JointConfiguration =>
      |(∫ y, g y ∂scaledEmpiricalConfigurationMeasure α cfg.2) - (∫ y, g y ∂fieldDensityMeasure φ)| ^ 2)
      (jointConfigurationMeasure (constantWeylFormInput ((α : ℂ) • φ) u).val) ∧
    (∫ cfg : JointConfiguration,
      |(∫ y, g y ∂scaledEmpiricalConfigurationMeasure α cfg.2) - (∫ y, g y ∂fieldDensityMeasure φ)| ^ 2
      ∂jointConfigurationMeasure (constantWeylFormInput ((α : ℂ) • φ) u).val) ≤
      ‖F‖ ^ 2 * densityCondensationVarianceConstant C₀ C₁ φ * densityObservableRate α := by
  obtain ⟨U, hU, _⟩ := densityObservable_exists_numberInput C₀ C₁ α hC₀ ha φ u hcut hmean
  have hi : (constantWeylNumberInput ((α : ℂ) • φ) U).val =
      (constantWeylFormInput ((α : ℂ) • φ) u).val := by
    change fiberWeylUnitary (fun _ => (α : ℂ) • φ) stronglyMeasurable_const U.val =
      fiberWeylUnitary (fun _ => (α : ℂ) • φ) stronglyMeasurable_const u.val
    rw [hU]
  have hu : ‖U.val‖ ^ 2 = 1 := by rw [hU, hunit]
  have hc : (cutoff Sector ⌊C₀ * α ^ 2⌋₊).compLp (constantWeylNumberInput ((α : ℂ) • φ) U).val =
      (constantWeylNumberInput ((α : ℂ) • φ) U).val := by rw [hi]; exact hcut
  have hm : α⁻¹ ^ 2 * ‖physicalNumberPower (1 / 2) (fiberPhysicalNumberRootInput U)‖ ^ 2 ≤
      C₁ * densityObservableRate α := by
    rw [densityObservable_numberRoot_value u U hU]
    exact hmean
  have h := unshiftedDensity_condensation_variance_linf C₀ C₁ hC₀ hC₁ φ α ha U hu hc hm F g hg B hB hb hclass
  rw [hi] at h
  exact h

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons

/-- ONE source constant before alpha, state, residual basis, and test. -/
def densityObservableUniformConstant (C₀ C₁ D : ℝ) : ℝ :=
  1 + |physicalEnergyWindowKineticConstant (StrongCoupling.Pekar.massEnergy 1) D| +
    |physicalElectronExcitationDecayConstant D C₁| + |physicalElectronProjectionDecayConstant D C₁| +
    |displacedNumberMomentConstant C₀ StrongCoupling.Pekar.centeredField * C₁| +
    |densityCondensationVarianceConstant C₀ C₁ StrongCoupling.Pekar.centeredField|

theorem densityObservableUniformConstant_bounds (C₀ C₁ D : ℝ) :
    0 < densityObservableUniformConstant C₀ C₁ D ∧
    physicalEnergyWindowKineticConstant (StrongCoupling.Pekar.massEnergy 1) D ≤ densityObservableUniformConstant C₀ C₁ D ∧
    physicalElectronExcitationDecayConstant D C₁ ≤ densityObservableUniformConstant C₀ C₁ D ∧
    physicalElectronProjectionDecayConstant D C₁ ≤ densityObservableUniformConstant C₀ C₁ D ∧
    displacedNumberMomentConstant C₀ StrongCoupling.Pekar.centeredField * C₁ ≤ densityObservableUniformConstant C₀ C₁ D ∧
    densityCondensationVarianceConstant C₀ C₁ StrongCoupling.Pekar.centeredField ≤ densityObservableUniformConstant C₀ C₁ D := by
  unfold densityObservableUniformConstant
  have h1 := le_abs_self (physicalEnergyWindowKineticConstant (StrongCoupling.Pekar.massEnergy 1) D)
  have h2 := le_abs_self (physicalElectronExcitationDecayConstant D C₁)
  have h3 := le_abs_self (physicalElectronProjectionDecayConstant D C₁)
  have h4 := le_abs_self (displacedNumberMomentConstant C₀ StrongCoupling.Pekar.centeredField * C₁)
  have h5 := le_abs_self (densityCondensationVarianceConstant C₀ C₁ StrongCoupling.Pekar.centeredField)
  have h1' := abs_nonneg (physicalEnergyWindowKineticConstant (StrongCoupling.Pekar.massEnergy 1) D)
  have h2' := abs_nonneg (physicalElectronExcitationDecayConstant D C₁)
  have h3' := abs_nonneg (physicalElectronProjectionDecayConstant D C₁)
  have h4' := abs_nonneg (displacedNumberMomentConstant C₀ StrongCoupling.Pekar.centeredField * C₁)
  have h5' := abs_nonneg (densityCondensationVarianceConstant C₀ C₁ StrongCoupling.Pekar.centeredField)
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Source w=W_alpha^* Psi, in the original common physical form domain. -/
def pekarDisplacedFormInput (α : ℝ) (Ψ : FreeFormDomain) : FreeFormDomain :=
  constantWeylFormInput (-((α : ℂ) • StrongCoupling.Pekar.centeredField)) Ψ

theorem pekarDisplacedFormInput_value (α : ℝ) (Ψ : FreeFormDomain) :
    (pekarDisplacedFormInput α Ψ).val =
      (fiberWeylUnitary (fun _ => (α : ℂ) • StrongCoupling.Pekar.centeredField) stronglyMeasurable_const).symm Ψ.val :=
  (fiberWeylUnitary_symm_apply (fun _ => (α : ℂ) • StrongCoupling.Pekar.centeredField)
    stronglyMeasurable_const Ψ.val).symm

theorem pekarDisplacedFormInput_inverse (α : ℝ) (Ψ : FreeFormDomain) :
    constantWeylFormInput ((α : ℂ) • StrongCoupling.Pekar.centeredField) (pekarDisplacedFormInput α Ψ) = Ψ := by
  apply Subtype.ext
  change fiberWeylUnitary (fun _ => (α : ℂ) • StrongCoupling.Pekar.centeredField) stronglyMeasurable_const
    (pekarDisplacedFormInput α Ψ).val = Ψ.val
  rw [pekarDisplacedFormInput_value, LinearIsometryEquiv.apply_symm_apply]

theorem pekarDisplacedFormInput_norm (α : ℝ) (Ψ : FreeFormDomain) :
    ‖(pekarDisplacedFormInput α Ψ).val‖ = ‖Ψ.val‖ := by
  rw [pekarDisplacedFormInput_value, LinearIsometryEquiv.norm_map]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- The source quantum conclusions, with ONE uniform constant before alpha,
state and residual basis. The displaced graph and D(N) are constructed from
the actual original state; neither is assumed as an analytic packet. -/
theorem densityObservable_quantum_bounds (C₀ C₁ D : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 ≤ C₁) :
    let C := densityObservableUniformConstant C₀ C₁ D
    0 < C ∧ ∀ {I : Type*} [Countable I]
      (b : HilbertBasis I ℂ BosonicFockSpace) (α : ℝ) (ha : 1 ≤ α) (Ψ : FreeFormDomain),
      ‖Ψ.val‖ ^ 2 = 1 →
      (cutoff Sector ⌊C₀ * α ^ 2⌋₊).compLp Ψ.val = Ψ.val →
      (fullSpacePhysicalForm α ha (show freeFormOperator.domain from Ψ)
        (show freeFormOperator.domain from Ψ)).re ≤ StrongCoupling.Pekar.massEnergy 1 + D * α⁻¹ ^ 2 →
      α⁻¹ ^ 2 * ‖physicalNumberPower (1 / 2) (uniformRootInput (pekarDisplacedFormInput α Ψ))‖ ^ 2 ≤
        C₁ * densityObservableRate α →
      ∃ G : ResidualElectronSobolevSpace BosonicFockSpace,
        G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) = (pekarDisplacedFormInput α Ψ).val ∧
        residualElectronGradientNorm G ≤ C ∧
        pekarPhysicalElectronForm b StrongCoupling.Pekar.centeredMinimizer G ≤ C * α ^ (-(1 : ℝ) / 29) ∧
        ‖physicalElectronExcitationProjection (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
          (pekarDisplacedFormInput α Ψ).val‖ ≤ C * α ^ (-(1 : ℝ) / 58) ∧
        ∃ U : physicalNumberOperator.domain, U.val = (pekarDisplacedFormInput α Ψ).val ∧
          α⁻¹ ^ 4 * ‖physicalNumberOperator U‖ ^ 2 ≤ C * densityObservableRate α := by
  let C := densityObservableUniformConstant C₀ C₁ D
  obtain ⟨hC, hK, hA, hQ, hN, _⟩ := densityObservableUniformConstant_bounds C₀ C₁ D
  refine ⟨hC, ?_⟩
  intro I _ b α ha Ψ hunit hcut henergy hmean
  let w := pekarDisplacedFormInput α Ψ
  obtain ⟨G, hG, hgrad⟩ := exists_freeForm_electronGradient w
  have hwunit : ‖w.val‖ ^ 2 = 1 := by
    change ‖(pekarDisplacedFormInput α Ψ).val‖ ^ 2 = 1
    rw [pekarDisplacedFormInput_norm, hunit]
  have he : (fullSpacePhysicalForm α ha
      (show freeFormOperator.domain from constantWeylFormInput ((α : ℂ) • StrongCoupling.Pekar.centeredField) w)
      (show freeFormOperator.domain from constantWeylFormInput ((α : ℂ) • StrongCoupling.Pekar.centeredField) w)).re ≤
      StrongCoupling.Pekar.massEnergy 1 + D * α⁻¹ ^ 2 := by
    change (fullSpacePhysicalForm α ha
      (show freeFormOperator.domain from constantWeylFormInput ((α : ℂ) • StrongCoupling.Pekar.centeredField) (pekarDisplacedFormInput α Ψ))
      (show freeFormOperator.domain from constantWeylFormInput ((α : ℂ) • StrongCoupling.Pekar.centeredField) (pekarDisplacedFormInput α Ψ))).re ≤ _
    rw [pekarDisplacedFormInput_inverse]
    exact henergy
  have hc : (cutoff Sector ⌊C₀ * α ^ 2⌋₊).compLp (constantWeylFormInput ((α : ℂ) • StrongCoupling.Pekar.centeredField) w).val =
      (constantWeylFormInput ((α : ℂ) • StrongCoupling.Pekar.centeredField) w).val := by
    change (cutoff Sector ⌊C₀ * α ^ 2⌋₊).compLp
      (constantWeylFormInput ((α : ℂ) • StrongCoupling.Pekar.centeredField) (pekarDisplacedFormInput α Ψ)).val = _
    rw [pekarDisplacedFormInput_inverse]
    exact hcut
  have hg : residualElectronGradientNorm G ≤ C := by
    rw [hgrad]
    have hweyl := constantWeylFreeInput_momentum_norm (-((α : ℂ) • StrongCoupling.Pekar.centeredField)) Ψ
    change ‖freeMomentumModulus ⟨w.val, freeForm_momentum_mem (show freeFormOperator.domain from w)⟩‖ =
      ‖freeMomentumModulus ⟨Ψ.val, freeForm_momentum_mem (show freeFormOperator.domain from Ψ)⟩‖ at hweyl
    exact hweyl.trans_le ((physicalEnergyWindow_kinetic (StrongCoupling.Pekar.massEnergy 1) D α ha Ψ hunit henergy).trans hK)
  have hAf := physicalElectronExcitation_decay b D C₁ α hC₁ ha w hwunit G hG hgrad he hmean
  have hQf := physicalElectronProjection_decay b D C₁ α hC₁ ha w hwunit G hG hgrad he hmean
  obtain ⟨U, hU, hUf⟩ := densityObservable_exists_numberInput C₀ C₁ α hC₀ ha StrongCoupling.Pekar.centeredField w hc hmean
  refine ⟨G, hG, hg, hAf.trans ?_, hQf.trans ?_, U, hU, hUf.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right hA (Real.rpow_nonneg (by linarith) _)
  · exact mul_le_mul_of_nonneg_right hQ (Real.rpow_nonneg (by linarith) _)
  · exact mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg (by linarith) _)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- Source variance on original Psi, with the same uniform quantum constant. -/
theorem densityObservable_original_variance (C₀ C₁ D α : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 ≤ C₁)
    (ha : 1 ≤ α) (Ψ : FreeFormDomain) (hunit : ‖Ψ.val‖ ^ 2 = 1)
    (hcut : (cutoff Sector ⌊C₀ * α ^ 2⌋₊).compLp Ψ.val = Ψ.val)
    (hmean : α⁻¹ ^ 2 * ‖physicalNumberPower (1 / 2) (uniformRootInput (pekarDisplacedFormInput α Ψ))‖ ^ 2 ≤
      C₁ * densityObservableRate α)
    (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g) (B : ℝ) (hB : 0 ≤ B) (hb : ∀ y, |g y| ≤ B) :
    Integrable (fun cfg : JointConfiguration =>
      |(∫ y, g y ∂scaledEmpiricalConfigurationMeasure α cfg.2) - (∫ y, g y ∂fieldDensityMeasure StrongCoupling.Pekar.centeredField)| ^ 2)
      (jointConfigurationMeasure Ψ.val) ∧
    (∫ cfg : JointConfiguration,
      |(∫ y, g y ∂scaledEmpiricalConfigurationMeasure α cfg.2) - (∫ y, g y ∂fieldDensityMeasure StrongCoupling.Pekar.centeredField)| ^ 2
      ∂jointConfigurationMeasure Ψ.val) ≤
      B ^ 2 * densityObservableUniformConstant C₀ C₁ D * densityObservableRate α := by
  have hu : ‖(pekarDisplacedFormInput α Ψ).val‖ ^ 2 = 1 := by
    rw [pekarDisplacedFormInput_norm, hunit]
  have hc : (cutoff Sector ⌊C₀ * α ^ 2⌋₊).compLp
      (constantWeylFormInput ((α : ℂ) • StrongCoupling.Pekar.centeredField) (pekarDisplacedFormInput α Ψ)).val =
      (constantWeylFormInput ((α : ℂ) • StrongCoupling.Pekar.centeredField) (pekarDisplacedFormInput α Ψ)).val := by
    rw [pekarDisplacedFormInput_inverse]
    exact hcut
  have h := densityObservable_form_variance C₀ C₁ α hC₀ hC₁ ha StrongCoupling.Pekar.centeredField
    (pekarDisplacedFormInput α Ψ) hu hc hmean g hg B hB hb
  rw [pekarDisplacedFormInput_inverse] at h
  have ho := (densityObservableUniformConstant_bounds C₀ C₁ D).2.2.2.2.2
  refine ⟨h.1, h.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ho (sq_nonneg _))
    (Real.rpow_nonneg (by linarith) _)

/-- Every bounded Borel version of every L-infinity class, with its exact
norm, on the same original Psi Born law and unnormalized Pekar field density. -/
theorem densityObservable_original_variance_linf (C₀ C₁ D α : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 ≤ C₁)
    (ha : 1 ≤ α) (Ψ : FreeFormDomain) (hunit : ‖Ψ.val‖ ^ 2 = 1)
    (hcut : (cutoff Sector ⌊C₀ * α ^ 2⌋₊).compLp Ψ.val = Ψ.val)
    (hmean : α⁻¹ ^ 2 * ‖physicalNumberPower (1 / 2) (uniformRootInput (pekarDisplacedFormInput α Ψ))‖ ^ 2 ≤
      C₁ * densityObservableRate α)
    (F : Lp ℝ ∞ (volume : Measure Spatial.EuclideanSpace3))
    (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ y, |g y| ≤ B) (hclass : g =ᵐ[volume] F) :
    Integrable (fun cfg : JointConfiguration =>
      |(∫ y, g y ∂scaledEmpiricalConfigurationMeasure α cfg.2) - (∫ y, g y ∂fieldDensityMeasure StrongCoupling.Pekar.centeredField)| ^ 2)
      (jointConfigurationMeasure Ψ.val) ∧
    (∫ cfg : JointConfiguration,
      |(∫ y, g y ∂scaledEmpiricalConfigurationMeasure α cfg.2) - (∫ y, g y ∂fieldDensityMeasure StrongCoupling.Pekar.centeredField)| ^ 2
      ∂jointConfigurationMeasure Ψ.val) ≤
      ‖F‖ ^ 2 * densityObservableUniformConstant C₀ C₁ D * densityObservableRate α := by
  have hu : ‖(pekarDisplacedFormInput α Ψ).val‖ ^ 2 = 1 := by
    rw [pekarDisplacedFormInput_norm, hunit]
  have hc : (cutoff Sector ⌊C₀ * α ^ 2⌋₊).compLp
      (constantWeylFormInput ((α : ℂ) • StrongCoupling.Pekar.centeredField) (pekarDisplacedFormInput α Ψ)).val =
      (constantWeylFormInput ((α : ℂ) • StrongCoupling.Pekar.centeredField) (pekarDisplacedFormInput α Ψ)).val := by
    rw [pekarDisplacedFormInput_inverse]
    exact hcut
  have h := densityObservable_form_variance_linf C₀ C₁ α hC₀ hC₁ ha StrongCoupling.Pekar.centeredField
    (pekarDisplacedFormInput α Ψ) hu hc hmean F g hg B hB hb hclass
  rw [pekarDisplacedFormInput_inverse] at h
  have ho := (densityObservableUniformConstant_bounds C₀ C₁ D).2.2.2.2.2
  refine ⟨h.1, h.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ho (sq_nonneg _))
    (Real.rpow_nonneg (by linarith) _)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- Literal source quantum conclusions on w=W_alpha^* Psi. Both the actual
weak gradient graph and the original strong-number input are conclusions. -/
def DensityObservableQuantumConclusion {I : Type*} [Countable I]
    (b : HilbertBasis I ℂ BosonicFockSpace) (C α : ℝ) (Ψ : FreeFormDomain) : Prop :=
  ∃ G : ResidualElectronSobolevSpace BosonicFockSpace,
    G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) = (pekarDisplacedFormInput α Ψ).val ∧
    residualElectronGradientNorm G ≤ C ∧
    pekarPhysicalElectronForm b StrongCoupling.Pekar.centeredMinimizer G ≤ C * α ^ (-(1 : ℝ) / 29) ∧
    ‖physicalElectronExcitationProjection (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
      (pekarDisplacedFormInput α Ψ).val‖ ≤ C * α ^ (-(1 : ℝ) / 58) ∧
    ∃ U : physicalNumberOperator.domain, U.val = (pekarDisplacedFormInput α Ψ).val ∧
      α⁻¹ ^ 4 * ‖physicalNumberOperator U‖ ^ 2 ≤ C * densityObservableRate α

/-- Original correlated-state Born law, literal scaled empirical measure,
all repeated indices, vacuum, and the original unnormalized field density. -/
def DensityObservableVarianceConclusion (C α : ℝ) (Ψ : FreeFormDomain) : Prop :=
  ∀ (g : Spatial.EuclideanSpace3 → ℝ), Measurable g → ∀ B : ℝ, 0 ≤ B →
    (∀ y, |g y| ≤ B) →
    Integrable (fun cfg : JointConfiguration =>
      |(∫ y, g y ∂scaledEmpiricalConfigurationMeasure α cfg.2) -
        (∫ y, g y ∂fieldDensityMeasure StrongCoupling.Pekar.centeredField)| ^ 2)
      (jointConfigurationMeasure Ψ.val) ∧
    (∫ cfg : JointConfiguration,
      |(∫ y, g y ∂scaledEmpiricalConfigurationMeasure α cfg.2) -
        (∫ y, g y ∂fieldDensityMeasure StrongCoupling.Pekar.centeredField)| ^ 2
      ∂jointConfigurationMeasure Ψ.val) ≤ B ^ 2 * C * densityObservableRate α

/-- Exact essential norm and independence of every bounded Borel version. -/
def DensityObservableLinfConclusion (C α : ℝ) (Ψ : FreeFormDomain) : Prop :=
  ∀ (F : Lp ℝ ∞ (volume : Measure Spatial.EuclideanSpace3))
    (g : Spatial.EuclideanSpace3 → ℝ), Measurable g → ∀ B : ℝ, 0 ≤ B →
    (∀ y, |g y| ≤ B) → g =ᵐ[volume] F →
    Integrable (fun cfg : JointConfiguration =>
      |(∫ y, g y ∂scaledEmpiricalConfigurationMeasure α cfg.2) -
        (∫ y, g y ∂fieldDensityMeasure StrongCoupling.Pekar.centeredField)| ^ 2)
      (jointConfigurationMeasure Ψ.val) ∧
    (∫ cfg : JointConfiguration,
      |(∫ y, g y ∂scaledEmpiricalConfigurationMeasure α cfg.2) -
        (∫ y, g y ∂fieldDensityMeasure StrongCoupling.Pekar.centeredField)| ^ 2
      ∂jointConfigurationMeasure Ψ.val) ≤ ‖F‖ ^ 2 * C * densityObservableRate α

/-- The same bound holds for every coupling, normalized cutoff state,
residual basis and bounded density observable in the specified range. -/
theorem densityObservableBounds (C₀ C₁ D : ℝ) (hC₀ : 0 < C₀) (hC₁ : 0 ≤ C₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Type*} [Countable I]
      (b : HilbertBasis I ℂ BosonicFockSpace) (α : ℝ) (ha : 1 ≤ α) (Ψ : FreeFormDomain),
      ‖Ψ.val‖ ^ 2 = 1 →
      (cutoff Sector ⌊C₀ * α ^ 2⌋₊).compLp Ψ.val = Ψ.val →
      (fullSpacePhysicalForm α ha (show freeFormOperator.domain from Ψ)
        (show freeFormOperator.domain from Ψ)).re ≤ StrongCoupling.Pekar.massEnergy 1 + D * α⁻¹ ^ 2 →
      α⁻¹ ^ 2 * ‖physicalNumberPower (1 / 2) (uniformRootInput (pekarDisplacedFormInput α Ψ))‖ ^ 2 ≤
        C₁ * densityObservableRate α →
      DensityObservableQuantumConclusion b C α Ψ ∧
        DensityObservableVarianceConclusion C α Ψ ∧ DensityObservableLinfConclusion C α Ψ := by
  refine ⟨densityObservableUniformConstant C₀ C₁ D,
    (densityObservableUniformConstant_bounds C₀ C₁ D).1, ?_⟩
  intro I _ b α ha Ψ hunit hcut henergy hmean
  refine ⟨(densityObservable_quantum_bounds C₀ C₁ D hC₀ hC₁).2 b α ha Ψ hunit hcut henergy hmean, ?_, ?_⟩
  · intro g hg B hB hb
    exact densityObservable_original_variance C₀ C₁ D α hC₀ hC₁ ha Ψ hunit hcut hmean g hg B hB hb
  · intro F g hg B hB hb hc
    exact densityObservable_original_variance_linf C₀ C₁ D α hC₀ hC₁ ha Ψ hunit hcut hmean F g hg B hB hb hc

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Bosons
open Spatial.Analysis
variable (χ : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1) (M : ℝ)

/-- The source chi(N/M), acting by the literal scalar on every original
sector, including the original scalar vacuum. -/
def numberProfileMultiplier : BosonicFockSpace →L[ℂ] BosonicFockSpace :=
  realConfigurationMultiplier (fun n _ => χ ((n:ℝ)/M)) (fun _ => measurable_const)
    (fun n _ => hχ _) (fun _ _ _ => rfl)

theorem numberProfileMultiplier_norm : ‖numberProfileMultiplier χ hχ M‖ ≤ 1 :=
  realConfigurationMultiplier_norm _ _ _ _

theorem numberProfileMultiplier_sector (u : BosonicFockSpace) (n : ℕ) :
    numberProfileMultiplier χ hχ M u n=(χ ((n:ℝ)/M) : ℂ) • u n := by
  apply (SpatialInteraction.physicalSector n).injective
  rw [map_smul]
  apply Lp.ext
  filter_upwards [realConfigurationMultiplier_kernel (fun n _ => χ ((n:ℝ)/M))
    (fun _ => measurable_const) (fun n _ => hχ _) (fun _ _ _ => rfl) u n,
    Lp.coeFn_smul (χ ((n:ℝ)/M) : ℂ) (SpatialInteraction.physicalSector n (u n))] with Y hx hy
  exact hx.trans hy.symm

/-- Preservation and exact commutation on every original maximal scalar
number domain; this includes both E_N and strong D(N). -/
theorem numberProfileMultiplier_scalarDiagonal (c : ℕ → ℝ)
    (u : (scalarDiagonal Sector c).domain) :
    ∃ hX : numberProfileMultiplier χ hχ M u.val ∈ (scalarDiagonal Sector c).domain,
      scalarDiagonal Sector c ⟨numberProfileMultiplier χ hχ M u.val,hX⟩=
        numberProfileMultiplier χ hχ M (scalarDiagonal Sector c u) :=
  realConfigurationMultiplier_scalarDiagonal _ _ _ _ c u

/-- The same sector multiplier preserves the original full physical form
input; the electron derivatives commute by the retained amplification graph. -/
def numberProfileFormInput (u : FreeFormDomain) : FreeFormDomain :=
  configurationMultiplierFormInput (fun n _ => (χ ((n:ℝ)/M) : ℂ))
    (fun _ => measurable_const) 1 (by norm_num)
    (fun n _ => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hχ ((n:ℝ)/M))
    (fun _ _ _ => rfl) u

theorem numberProfileFormInput_val (u : FreeFormDomain) :
    (numberProfileFormInput χ hχ M u).val=amplify volume (numberProfileMultiplier χ hχ M) u.val := rfl

end Spatial.Bosons

end
end
