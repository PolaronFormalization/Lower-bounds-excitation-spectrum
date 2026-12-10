import ExcitationLowerBound.Electron.Cutoff.PhysicalNumberWindowCutoff
import ExcitationLowerBound.Envelope.BroadEnvelopeLowerTransfer
import ExcitationLowerBound.Ground.Comparison.ElectronGroundProjectionNaturality
import ExcitationLowerBound.Ground.Comparison.PhysicalConstantFieldProducts
import ExcitationLowerBound.Ground.Displacement.PekarResidualElectronGap
import ExcitationLowerBound.Ground.Preparation.NumberHalfGraphNorm
import ExcitationLowerBound.Projection.NormalizedGroundCoefficientBounds
import ExcitationLowerBound.Projection.ResidualElectronH1ReconstructionNorm
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Classical.Hessian.SquareRoot
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Energy.WeightedPhysicalFieldBounds

/-!
# Energy Hilbert Square Completion
-/

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- The actual original ground coefficient inherits the original number cutoff. -/
theorem pekarGroundNumberCoefficient_cutoff (N : ℕ) (U : FreeFormDomain)
    (hc : (cutoff Sector N).compLp U.val=U.val) :
    cutoff Sector N (numberDomainEmbedding (1/2) (by norm_num) (pekarGroundNumberCoefficient U))=
      numberDomainEmbedding (1/2) (by norm_num) (pekarGroundNumberCoefficient U) := by
  rw [pekarGroundNumberCoefficient_embedding]
  exact (electronGroundProductLift_adjoint_naturality
    (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) (cutoff Sector N) U.val).trans
      (congrArg (electronGroundProductLift (R := BosonicFockSpace)
        (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))).adjoint hc)

/-- Q preserves the same original number sector cutoff on actual form states. -/
theorem pekarExcitedFormProjection_cutoff (N : ℕ) (U : FreeFormDomain)
    (hc : (cutoff Sector N).compLp U.val=U.val) :
    (cutoff Sector N).compLp (pekarExcitedFormProjection U).val=(pekarExcitedFormProjection U).val := by
  rw [pekarExcitedFormProjection_value]
  exact (physicalElectronExcitationProjection_naturality
    (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) (cutoff Sector N) U.val).symm.trans
      (congrArg (physicalElectronExcitationProjection
        (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) hc)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform
local notation "ψ" => StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)

lemma unshiftedNumberGraphFamily_groundProjection (U : FreeFormDomain) :
    unshiftedNumberGraphFamily (pekarGroundFormProjection U)=
      electronGroundProductLift (R := PhononNumberFormGraph) ψ (pekarGroundNumberCoefficient U) := by
  change unshiftedNumberGraphFamily (pekarProductFormInput StrongCoupling.Pekar.centeredMinimizer (pekarGroundNumberCoefficient U))=_
  apply Lp.ext
  exact (unshiftedNumberGraphFamily_product_ae StrongCoupling.Pekar.centeredMinimizer (pekarGroundNumberCoefficient U)).trans
    (residualElectronBasisLift_ae (pekarGroundNumberCoefficient U) ψ).symm

lemma unshiftedNumberGraphFamily_excitedProjection (U : FreeFormDomain) :
    unshiftedNumberGraphFamily (pekarExcitedFormProjection U)=
      physicalElectronExcitationProjection ψ (unshiftedNumberGraphFamily U) := by
  change unshiftedNumberGraphFamilyCLM (U-pekarGroundFormProjection U)=_
  rw [map_sub]
  change unshiftedNumberGraphFamily U-unshiftedNumberGraphFamily (pekarGroundFormProjection U)=_
  rw [unshiftedNumberGraphFamily_groundProjection]
  rfl

/-- Original shifted-number graph energy splits orthogonally under the
actual original electron P/Q form maps. -/
theorem pekarProjection_numberGraph_norm_sq (U : FreeFormDomain) :
    ‖freeFormNumberMap U‖^2=‖pekarGroundNumberCoefficient U‖^2+
      ‖freeFormNumberMap (pekarExcitedFormProjection U)‖^2 := by
  have h := electronGroundProjection_norm_decomposition ψ StrongCoupling.Pekar.centeredMinimizer_mass
    (unshiftedNumberGraphFamily U)
  change ‖unshiftedNumberGraphFamily U‖^2=‖pekarGroundNumberCoefficient U‖^2+_
    at h
  rw [←unshiftedNumberGraphFamily_excitedProjection,
    unshiftedNumberGraphFamily_norm,unshiftedNumberGraphFamily_norm] at h
  exact h

/-- The same original ambient mass splits under the same P/Q maps. -/
theorem pekarProjection_mass_norm_sq (U : FreeFormDomain) :
    ‖U.val‖^2=‖numberDomainEmbedding (1/2) (by norm_num) (pekarGroundNumberCoefficient U)‖^2+
      ‖(pekarExcitedFormProjection U).val‖^2 := by
  have h := electronGroundProjection_norm_decomposition ψ StrongCoupling.Pekar.centeredMinimizer_mass U.val
  rw [←pekarGroundNumberCoefficient_embedding,←pekarExcitedFormProjection_value] at h
  exact h

/-- source exact unscaled Nhalf energy decomposition on all original
form states, derived from native graph and mass Pythagoras. -/
theorem pekarProjection_numberHalf_norm_sq (U : FreeFormDomain) :
    ‖physicalNumberPower (1/2) (uniformRootInput U)‖^2=
      ‖numberHalfMap (pekarGroundNumberCoefficient U)‖^2+
      ‖physicalNumberPower (1/2) (uniformRootInput (pekarExcitedFormProjection U))‖^2 := by
  have hgraph := pekarProjection_numberGraph_norm_sq U
  have hmass := pekarProjection_mass_norm_sq U
  rw [freeFormNumberMap_norm_sq U,freeFormNumberMap_norm_sq (pekarExcitedFormProjection U),
    numberHalfGraph_norm_sq] at hgraph
  linarith

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- original shifted number norm on the actual Q form state, inherited
from the same original real number window of the original state. -/
theorem pekarExcited_numberGraph_norm_sq_bound (M : ℝ) (hM : 0 ≤ M) (U : FreeFormDomain)
    (hc : (cutoff Sector ⌊M⌋₊).compLp U.val=U.val) :
    ‖freeFormNumberMap (pekarExcitedFormProjection U)‖^2 ≤
      (M+1)*‖(pekarExcitedFormProjection U).val‖^2 := by
  have hcut := pekarExcitedFormProjection_cutoff ⌊M⌋₊ U hc
  have hwindow := physicalSectorWindow_of_cutoff M ⌊M⌋₊ (Nat.floor_le hM)
    (pekarExcitedFormProjection U).val hcut
  have hN := physicalNumberHalf_norm_sq_le_of_sectorWindow M hM
    (uniformRootInput (pekarExcitedFormProjection U)) hwindow
  rw [uniformRootInput_val,freeFormDomainInclusion_apply] at hN
  rw [freeFormNumberMap_norm_sq]
  nlinarith

lemma scaledNumberWindow_ge_one (α θ : ℝ) (ha : 1 ≤ α) (ht : α⁻¹^2 ≤ θ) : 1 ≤ θ*α^2 := by
  have h := mul_le_mul_of_nonneg_right ht (sq_nonneg α)
  have hn : α ≠ 0 := by linarith
  rw [←mul_pow,inv_mul_cancel₀ hn,one_pow] at h
  exact h

/-- source sqrt(2) alpha sqrt(theta) bound; neither an energy upper bound
nor a coarse ground estimate appears among its hypotheses. -/
theorem pekarExcited_numberGraph_smallWindow_bound (α θ : ℝ) (ha : 1 ≤ α) (ht : α⁻¹^2 ≤ θ)
    (U : FreeFormDomain) (hc : (cutoff Sector ⌊θ*α^2⌋₊).compLp U.val=U.val) :
    ‖freeFormNumberMap (pekarExcitedFormProjection U)‖ ≤
      Real.sqrt 2*α*Real.sqrt θ*‖(pekarExcitedFormProjection U).val‖ := by
  have ht0 : 0 ≤ θ := (sq_nonneg α⁻¹).trans ht
  have hM : 1 ≤ θ*α^2 := scaledNumberWindow_ge_one α θ ha ht
  have hb := pekarExcited_numberGraph_norm_sq_bound (θ*α^2) (by positivity) U hc
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤
    Real.sqrt 2*α*Real.sqrt θ*‖(pekarExcitedFormProjection U).val‖)).mp
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sq_sqrt ht0]
  calc
    _ ≤ (θ*α^2+1)*‖(pekarExcitedFormProjection U).val‖^2 := hb
    _ ≤ (2*(θ*α^2))*‖(pekarExcitedFormProjection U).val‖^2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = _ := by ring

end Spatial.Analysis

end
end

section

namespace Spatial.Analysis

/-- Source shifted-field product estimate after the two native original
field bounds. This is only real scalar algebra and absolute-value control. -/
theorem shiftedField_scalar_product_bound (α f n a k s b w : ℝ)
    (ha : 1 ≤ α) (hf : 0 ≤ f) (hn : 0 ≤ n) (hk : 0 ≤ k)
    (hs : |s| ≤ w*(α⁻¹*n)*(k+a)) (hb : |b| ≤ a*(α*f*n)) :
    |-2*s+2*α⁻¹^2*b| ≤ 2*(w+f)*(α⁻¹*n)*(k+a) := by
  have hα : α ≠ 0 := by linarith
  have hα0 : 0 ≤ α⁻¹ := inv_nonneg.mpr (by linarith)
  have h2 : 0 ≤ 2*α⁻¹^2 := mul_nonneg (by norm_num) (sq_nonneg _)
  have hx : 0 ≤ 2*f*(α⁻¹*n)*k := by positivity
  calc
    _ ≤ |-2*s|+|2*α⁻¹^2*b| := abs_add_le _ _
    _ = 2*|s|+(2*α⁻¹^2)*|b| := by rw [abs_mul,abs_mul,abs_of_nonneg h2]; norm_num
    _ ≤ 2*(w*(α⁻¹*n)*(k+a))+(2*α⁻¹^2)*(a*(α*f*n)) :=
      add_le_add (mul_le_mul_of_nonneg_left hs (by norm_num)) (mul_le_mul_of_nonneg_left hb h2)
    _ = 2*w*(α⁻¹*n)*(k+a)+2*f*(α⁻¹*n)*a := by field_simp [hα]
    _ ≤ _ := by nlinarith

end Spatial.Analysis

end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators

/-- Native physical weighted-field bound on the original common form input. -/
theorem weightedFullSingular_original_physical_bound
    (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
    (r : ℝ) (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
      m n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m n K)
    (α : ℝ) (ha : 1 ≤ α) (c : ℝ) (u : FreeFormDomain) :
    let T := alphaFullFormGraphMap α (by linarith : α ≠ 0)
    ‖weightedFullAlphaSingularAnnihilationForm m hm hr hb hp α ha c (T u) (T u)‖ ≤
      weightedPhysicalFieldConstant c*r*(α⁻¹*‖freeFormNumberMap u‖)*
        (‖freeMomentumModulus ⟨u.val,freeForm_momentum_mem
          (show freeFormOperator.domain from u)⟩‖+‖u.val‖) := by
  let T := alphaFullFormGraphMap α (by linarith : α ≠ 0)
  have h := weightedFullSingularAnnihilationForm_physical_bound m hm hr hb hp α ha c (T u)
  have hN : alphaFullNumberMap α ha (T u)=freeFormNumberMap u := by
    change freeFormNumberMap (alphaFullToFreeForm α ha (T u))=freeFormNumberMap u
    rw [alphaFullToFreeForm_graphMap]
  have hU : alphaFullPhysicalInclusion α (T u)=u.val := by
    rw [← alphaFullToFreeForm_ambient α ha (T u),alphaFullToFreeForm_graphMap]
    exact freeFormDomainInclusion_apply u
  rw [hN,hU,alphaFullToFreeForm_graphMap] at h
  exact h

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform
local notation "cv" => dilationAmplitude (2*Real.pi)

def physicalShiftedFieldProductConstant (φ : OneBoson) : ℝ :=
  2*(weightedPhysicalFieldConstant cv+‖φ‖)

lemma physicalShiftedFieldProductConstant_pos (φ : OneBoson) : 0 < physicalShiftedFieldProductConstant φ := by
  unfold physicalShiftedFieldProductConstant weightedPhysicalFieldConstant
  positivity

/-- source unconditional original shifted-field product bound. No energy
upper bound, coarse ground theorem or cutoff-energy assumption is used. -/
theorem physicalShiftedInteraction_product_bound (α : ℝ) (ha : 1 ≤ α) (φ : OneBoson) (U : FreeFormDomain) :
    |physicalShiftedInteraction α ha φ U| ≤ physicalShiftedFieldProductConstant φ*
      (α⁻¹*‖freeFormNumberMap U‖)*
      (‖freeMomentumModulus ⟨U.val,freeForm_momentum_mem (show freeFormOperator.domain from U)⟩‖+‖U.val‖) := by
  let T := alphaFullFormGraphMap α (by linarith : α ≠ 0)
  let S := weightedFullAlphaSingularAnnihilationForm unitConfigurationWeight unitConfigurationWeight_measurable
    (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation α ha cv (T U) (T U)
  let A := (ordinaryAnnihilationHalfMap ((α:ℂ) • φ)).compLpL 2 volume (unshiftedNumberGraphFamily U)
  have hS : ‖S‖ ≤ weightedPhysicalFieldConstant cv*(α⁻¹*‖freeFormNumberMap U‖)*
      (‖freeMomentumModulus ⟨U.val,freeForm_momentum_mem (show freeFormOperator.domain from U)⟩‖+‖U.val‖) := by
    simpa only [mul_one] using weightedFullSingular_original_physical_bound unitConfigurationWeight
      unitConfigurationWeight_measurable 1 (by norm_num) unitConfigurationWeight_bound
      unitConfigurationWeight_permutation α ha cv U
  have hA := physicalConstantAnnihilation_norm ((α:ℂ) • φ) U
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ α)] at hA
  change ‖A‖ ≤ (α*‖φ‖)*‖freeFormNumberMap U‖ at hA
  have hB : ‖inner ℂ U.val A‖ ≤ ‖U.val‖*(α*‖φ‖*‖freeFormNumberMap U‖) :=
    (norm_inner_le_norm U.val A).trans (mul_le_mul_of_nonneg_left hA (norm_nonneg _))
  exact shiftedField_scalar_product_bound α ‖φ‖ ‖freeFormNumberMap U‖ ‖U.val‖
    ‖freeMomentumModulus ⟨U.val,freeForm_momentum_mem (show freeFormOperator.domain from U)⟩‖
    S.re (inner ℂ U.val A).re (weightedPhysicalFieldConstant cv) ha (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) ((Complex.abs_re_le_norm S).trans hS)
      ((Complex.abs_re_le_norm (inner ℂ U.val A)).trans hB)

end Spatial.Analysis

end
end

section

namespace Spatial.Analysis

/-- Source diagonal-field absorption from its actual product, cutoff,
and original energy-coercivity estimates. Only real scalar algebra. -/
theorem electronDiagonal_scalar_bound (α θ c w n a k e : ℝ)
    (ha : 1 ≤ α) (hc : 0 ≤ c) (hw : 0 ≤ w) (ha0 : 0 ≤ a) (hk : 0 ≤ k) (he : 0 ≤ e)
    (hN : n ≤ Real.sqrt 2*α*Real.sqrt θ*a) (hmass : a ≤ c*e) (hgrad : k+a ≤ 2*c*e) :
    w*(α⁻¹*n)*(k+a) ≤ (2*Real.sqrt 2*w*c^2)*Real.sqrt θ*e^2 := by
  have hα : α ≠ 0 := by linarith
  have hα0 : 0 ≤ α⁻¹ := inv_nonneg.mpr (by linarith)
  have hs : α⁻¹*n ≤ Real.sqrt 2*Real.sqrt θ*a := by
    calc
      _ ≤ α⁻¹*(Real.sqrt 2*α*Real.sqrt θ*a) := mul_le_mul_of_nonneg_left hN hα0
      _ = _ := by field_simp [hα]
  have hm : Real.sqrt 2*Real.sqrt θ*a ≤ Real.sqrt 2*Real.sqrt θ*(c*e) :=
    mul_le_mul_of_nonneg_left hmass (by positivity)
  calc
    _ ≤ (w*(Real.sqrt 2*Real.sqrt θ*a))*(k+a) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hw) (by positivity)
    _ ≤ (w*(Real.sqrt 2*Real.sqrt θ*(c*e)))*(2*c*e) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hm hw) hgrad (by positivity) (by positivity)
    _ = _ := by ring

end Spatial.Analysis

end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons
local notation "b" => occupationFockHilbertBasis StrongCoupling.Pekar.hessianComplexBasis

/-- Fixed original energy-to-H1 constant, before alpha, theta and states. -/
def pekarElectronComparisonSobolevConstant : ℝ :=
  ‖(pekarElectronFockEnergyH1Coordinates (J := ((Fin 3 ⊕ ℕ) →₀ ℕ)))‖+1

lemma pekarElectronComparisonSobolevConstant_pos : 0 < pekarElectronComparisonSobolevConstant := by
  unfold pekarElectronComparisonSobolevConstant
  positivity

/-- A fixed valid source diagonal-field constant, derived from the actual
original energy inclusion and unconditional original physical field bound. -/
def pekarElectronDiagonalFieldConstant : ℝ :=
  2*Real.sqrt 2*physicalShiftedFieldProductConstant StrongCoupling.Pekar.centeredField*pekarElectronComparisonSobolevConstant^2

lemma pekarElectronDiagonalFieldConstant_pos : 0 < pekarElectronDiagonalFieldConstant := by
  unfold pekarElectronDiagonalFieldConstant
  exact mul_pos (mul_pos (by positivity) (physicalShiftedFieldProductConstant_pos _))
    (sq_pos_of_pos pekarElectronComparisonSobolevConstant_pos)

lemma pekarExcited_energy_mass_gradient_bound (U : FreeFormDomain) :
    ‖(pekarExcitedFormProjection U).val‖ ≤ pekarElectronComparisonSobolevConstant*
      ‖fullFormElectronEnergyCoordinates b (pekarExcitedFormProjection U)‖ ∧
    ‖freeMomentumModulus ⟨(pekarExcitedFormProjection U).val,
      freeForm_momentum_mem (show freeFormOperator.domain from pekarExcitedFormProjection U)⟩‖+
      ‖(pekarExcitedFormProjection U).val‖ ≤ 2*pekarElectronComparisonSobolevConstant*
        ‖fullFormElectronEnergyCoordinates b (pekarExcitedFormProjection U)‖ := by
  have h := fullFormElectronSobolev_excited_norm_le b (pekarExcitedFormProjection U)
    (pekarExcitedFormProjection_fixed U)
  have hC : ‖fullFormElectronSobolev (pekarExcitedFormProjection U)‖ ≤
      pekarElectronComparisonSobolevConstant*‖fullFormElectronEnergyCoordinates b (pekarExcitedFormProjection U)‖ :=
    h.trans (mul_le_mul_of_nonneg_right (by unfold pekarElectronComparisonSobolevConstant; linarith) (norm_nonneg _))
  have hm := (fullFormElectronSobolev_mass_le (pekarExcitedFormProjection U)).trans hC
  have hk := (fullFormElectronSobolev_gradient_le (pekarExcitedFormProjection U)).trans hC
  exact ⟨hm,by linarith⟩

/-- source C0 sqrt(theta) a_F[Qz] bound on the original shifted diagonal
field. Only the original number window is assumed, with no energy bound. -/
theorem pekarExcited_shiftedInteraction_diagonal_bound
    (α θ : ℝ) (ha : 1 ≤ α) (ht : α⁻¹^2 ≤ θ) (U : FreeFormDomain)
    (hcut : (cutoff Sector ⌊θ*α^2⌋₊).compLp U.val=U.val) :
    |physicalShiftedInteraction α ha StrongCoupling.Pekar.centeredField (pekarExcitedFormProjection U)| ≤
      pekarElectronDiagonalFieldConstant*Real.sqrt θ*
        ‖fullFormElectronEnergyCoordinates b (pekarExcitedFormProjection U)‖^2 := by
  have hf := physicalShiftedInteraction_product_bound α ha StrongCoupling.Pekar.centeredField (pekarExcitedFormProjection U)
  have hN := pekarExcited_numberGraph_smallWindow_bound α θ ha ht U hcut
  obtain ⟨hm,hk⟩ := pekarExcited_energy_mass_gradient_bound U
  exact hf.trans (electronDiagonal_scalar_bound α θ pekarElectronComparisonSobolevConstant
    (physicalShiftedFieldProductConstant StrongCoupling.Pekar.centeredField)
    ‖freeFormNumberMap (pekarExcitedFormProjection U)‖ ‖(pekarExcitedFormProjection U).val‖
    ‖freeMomentumModulus ⟨(pekarExcitedFormProjection U).val,
      freeForm_momentum_mem (show freeFormOperator.domain from pekarExcitedFormProjection U)⟩‖
    ‖fullFormElectronEnergyCoordinates b (pekarExcitedFormProjection U)‖ ha
      pekarElectronComparisonSobolevConstant_pos.le (physicalShiftedFieldProductConstant_pos _).le
      (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hN hm hk)

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons

lemma fullFormElectronSobolev_projected_graph {J : Type*} [Countable J]
    (b : HilbertBasis J ℂ BosonicFockSpace) (U : FreeFormDomain) :
    fullFormElectronSobolev (pekarExcitedFormProjection U)=
      pekarPhysicalElectronProjectedGraph b StrongCoupling.Pekar.centeredMinimizer (fullFormElectronSobolev U) := by
  apply residualElectronSobolev_zeroth_injective b
  dsimp only
  have hright := (pekarPhysicalElectronProjectedGraph_value b StrongCoupling.Pekar.centeredMinimizer
    (fullFormElectronSobolev U)).trans (congrArg
      (physicalElectronExcitationProjection (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)))
      (fullFormElectronSobolev_value U))
  exact (fullFormElectronSobolev_value (pekarExcitedFormProjection U)).trans
    ((pekarExcitedFormProjection_value U).trans hright.symm)

/-- The actual Q projection removes exactly the original electron form's
null ground component. The specified source energy norms agree EXACTLY. -/
theorem fullFormElectronEnergyCoordinates_projected_norm_sq {J : Type*} [Countable J]
    (b : HilbertBasis J ℂ BosonicFockSpace) (U : FreeFormDomain) :
    ‖fullFormElectronEnergyCoordinates b (pekarExcitedFormProjection U)‖^2=
      ‖fullFormElectronEnergyCoordinates b U‖^2 :=
  (fullFormElectronEnergyCoordinates_norm_sq b (pekarExcitedFormProjection U)).trans
    ((congrArg (pekarPhysicalElectronForm b StrongCoupling.Pekar.centeredMinimizer)
      (fullFormElectronSobolev_projected_graph b U)).trans
      ((pekarPhysicalElectronProjectedGraph_form b StrongCoupling.Pekar.centeredMinimizer StrongCoupling.Pekar.centeredMinimizer_mass
        StrongCoupling.Pekar.centeredMinimizer_energy (fullFormElectronSobolev U)).trans
        (fullFormElectronEnergyCoordinates_norm_sq b U).symm))

end Spatial.Analysis

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace Spatial.Analysis
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The source electron square is completed in the genuine energy Hilbert
space. No strong Hamiltonian domain is required for either vector. -/
theorem energyHilbert_square_completion (d t : ℝ) (hd : 0 < d) (U R : H) :
    d*‖U‖^2-2*t*(inner ℂ U R).re=
      d*‖U-(((t/d:ℝ):ℂ) • R)‖^2-t^2/d*‖R‖^2 := by
  rw [norm_sub_sq (𝕜 := ℂ),inner_smul_right,norm_smul,mul_pow]
  simp only [RCLike.re_eq_complex_re,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  field_simp [hd.ne']
  ring

/-- Dropping the same nonnegative completed energy square. -/
theorem energyHilbert_cross_lower_bound (d t : ℝ) (hd : 0 < d) (U R : H) :
    -(t^2/d)*‖R‖^2 ≤ d*‖U‖^2-2*t*(inner ℂ U R).re := by
  rw [energyHilbert_square_completion d t hd U R]
  have h := mul_nonneg hd.le (sq_nonneg ‖U-(((t/d:ℝ):ℂ) • R)‖)
  nlinarith

end Spatial.Analysis

end
end
