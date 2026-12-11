import ExcitationLowerBound.Ground.Comparison.BoundedMultiplierLimits
import ExcitationLowerBound.Ground.Comparison.PekarTransitionCutoffPairing
import ExcitationLowerBound.Projection.FullFormEnergyCoordinates
import ExcitationLowerBound.Projection.HilbertSumBoundedForms
import ExcitationLowerBound.Projection.NormalizedGroundCoefficientBounds
import ExcitationLowerBound.Projection.PekarElectronEnergyFieldMap
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Classical.Electron.EnergySpace
import StrongCoupling.Classical.Hessian.Operator.Definition
import StrongCoupling.Classical.Hessian.Operator.Potential
import StrongCoupling.Classical.Hessian.Operator.RealFields
import StrongCoupling.Classical.Hessian.Operator.SpatialFactor
import StrongCoupling.Classical.Hessian.SquareRoot
import StrongCoupling.Classical.Hessian.Trace
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Energy.WeightedFullSpaceSingularLimit

/-!
# Full Alpha Annihilation Mixed Limit
-/

section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace Topology
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators
local notation "m" => unitConfigurationWeight
local notation "hm" => unitConfigurationWeight_measurable
local notation "hb" => unitConfigurationWeight_bound
local notation "hp" => unitConfigurationWeight_permutation
local notation "hr" => (by norm_num : (0:ℝ) ≤ 1)
local notation "cv" => dilationAmplitude (2*Real.pi)

/-- Exact mixed product pairing of the original singular annihilation form.
Both limits are proved: original operator/form UV limit, and original Riesz
smearing in L2. The source alpha inverse remains outside the field. -/
theorem pekarSingularTransition_annihilation_pairing
    (α : ℝ) (ha : 1 ≤ α) (h : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (s t : PhononNumberFormGraph) :
    weightedFullAlphaSingularAnnihilationForm m hm hr hb hp α ha cv
      (alphaFullFormGraphMap α (by linarith) (pekarProductFormInput h s))
      (alphaFullFormGraphMap α (by linarith) (pekarProductFormInput StrongCoupling.Pekar.centeredMinimizer t))=
      ((α⁻¹:ℝ):ℂ)*inner ℂ (numberDomainEmbedding (1/2) (by norm_num) s)
        (ordinaryAnnihilationHalfMap (pekarElectronOffDiagonalField h) t) := by
  let T := alphaFullFormGraphMap α (by linarith : α ≠ 0)
  let U := T (pekarProductFormInput h s)
  let W := T (pekarProductFormInput StrongCoupling.Pekar.centeredMinimizer t)
  have hc : Continuous (fun A : AlphaFullFormDomain α →L[ℂ] AlphaFullFormDomain α => inner ℂ U (A W)) :=
    continuous_const.inner (𝕜 := ℂ) (ContinuousLinearMap.apply ℂ (AlphaFullFormDomain α) W).continuous
  have hlim := (hc.tendsto _).comp
    (weightedFullAlphaSingularAnnihilationOperator_nat_tendsto m hm hr hb hp α ha cv)
  have ht : Tendsto (fun n : ℕ => (positiveNatCutoff n).val) atTop atTop := by
    change Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop
    exact tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hf := ((pekarTransition_cutoff_annihilation_tendsto h s t).comp ht).const_mul ((α⁻¹:ℝ):ℂ)
  have hU : alphaFullToFreeForm α ha U=pekarProductFormInput h s :=
    (alphaFullFormGraphEquiv α (by linarith)).symm_apply_apply _
  have hW : alphaFullToFreeForm α ha W=pekarProductFormInput StrongCoupling.Pekar.centeredMinimizer t :=
    (alphaFullFormGraphEquiv α (by linarith)).symm_apply_apply _
  have he (n : ℕ) :
      inner ℂ U (weightedFullAlphaCutoffOperator m hm hr hb hp α ha cv (positiveNatCutoff n) W)=
      ((α⁻¹:ℝ):ℂ)*inner ℂ (numberDomainEmbedding (1/2) (by norm_num) s)
        (ordinaryAnnihilationHalfMap (radialFourierCutoff (positiveNatCutoff n).val
          (pekarElectronOffDiagonalField h)) t) := by
    change weightedFullAlphaAnnihilationForm m hm hr hb hp α ha
      (physicalInverseNormCutoffSmearing cv (positiveNatCutoff n).val (positiveNatCutoff n).property) U W=_
    rw [weightedFullAlphaAnnihilationForm_transport,hU,hW,pekarTransition_cutoff_annihilation_pairing]
  exact tendsto_nhds_unique (hlim.congr' (Filter.Eventually.of_forall he)) hf

end Spatial.Analysis

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- source P-diagonal shifted-field cancellation on every original product
with the original Pekar ground factor and the whole original number graph. -/
theorem physicalShiftedInteraction_ground_product_zero
    (α : ℝ) (ha : 1 ≤ α) (s : PhononNumberFormGraph) :
    physicalShiftedInteraction α ha StrongCoupling.Pekar.centeredField (pekarProductFormInput StrongCoupling.Pekar.centeredMinimizer s)=0 := by
  have hS := (pekarSingularTransition_annihilation_pairing α ha StrongCoupling.Pekar.centeredMinimizer s s).trans
    (congrArg (fun f : OneBoson => ((α⁻¹:ℝ):ℂ)*inner ℂ
      (numberDomainEmbedding (1/2) (by norm_num) s) (ordinaryAnnihilationHalfMap f s))
      pekarElectronOffDiagonalField_ground)
  have hA := physicalConstantAnnihilationMap_scaled_ground_pairing α StrongCoupling.Pekar.centeredField s s
  exact (physicalShiftedInteraction_fieldMaps α ha StrongCoupling.Pekar.centeredField
    (pekarProductFormInput StrongCoupling.Pekar.centeredMinimizer s)).trans
      ((congrArg₂ (fun x y : ℂ => -2*x.re+2*α⁻¹^2*y.re) hS hA).trans
        (shiftedGround_pairing_scalar_cancel α ha _))

/-- source original P-diagonal is zero for the actual original form projection. -/
theorem physicalShiftedInteraction_ground_projection_zero (α : ℝ) (ha : 1 ≤ α) (U : FreeFormDomain) :
    physicalShiftedInteraction α ha StrongCoupling.Pekar.centeredField (pekarGroundFormProjection U)=0 :=
  physicalShiftedInteraction_ground_product_zero α ha (pekarGroundNumberCoefficient U)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons
local notation "E" => StrongCoupling.Pekar.electronOrthogonal StrongCoupling.Pekar.centeredMinimizer

private abbrev chosenElectronEnergyNorm :=
  StrongCoupling.Pekar.electronEnergyNormedGroup StrongCoupling.Pekar.centeredMinimizer StrongCoupling.Pekar.centeredMinimizer_mass
    StrongCoupling.Pekar.centeredMinimizer_energy StrongCoupling.Pekar.hessianRealProfile StrongCoupling.Pekar.hessianRealProfile_contDiff
    StrongCoupling.Pekar.hessianRealProfile_pos StrongCoupling.Pekar.hessianRealProfile_ae
private abbrev chosenElectronEnergyInner :=
  StrongCoupling.Pekar.electronEnergyInner StrongCoupling.Pekar.centeredMinimizer StrongCoupling.Pekar.centeredMinimizer_mass
    StrongCoupling.Pekar.centeredMinimizer_energy StrongCoupling.Pekar.hessianRealProfile StrongCoupling.Pekar.hessianRealProfile_contDiff
    StrongCoupling.Pekar.hessianRealProfile_pos StrongCoupling.Pekar.hessianRealProfile_ae
private local instance energySeriesNormedAddCommGroup : NormedAddCommGroup E := chosenElectronEnergyNorm
private local instance energySeriesSeminormedAddCommGroup : SeminormedAddCommGroup E := chosenElectronEnergyNorm.toSeminormedAddCommGroup
private local instance energySeriesNorm : Norm E := chosenElectronEnergyNorm.toNorm
private local instance energySeriesUniformSpace : UniformSpace E := chosenElectronEnergyNorm.toMetricSpace.toUniformSpace
private local instance energySeriesInner : Inner ℂ E := chosenElectronEnergyInner.toInner
private local instance energySeriesInnerProductSpace : InnerProductSpace ℂ E := chosenElectronEnergyInner
private local instance energySeriesCompleteSpace : CompleteSpace E :=
  StrongCoupling.Pekar.electronEnergy_complete StrongCoupling.Pekar.centeredMinimizer StrongCoupling.Pekar.centeredMinimizer_mass
    StrongCoupling.Pekar.centeredMinimizer_energy StrongCoupling.Pekar.hessianRealProfile StrongCoupling.Pekar.hessianRealProfile_contDiff
    StrongCoupling.Pekar.hessianRealProfile_pos StrongCoupling.Pekar.hessianRealProfile_ae

lemma pekarResponseTensorIsometry_weighted {J : Type*} (b : HilbertBasis J ℂ BosonicFockSpace)
    (i : Fin 3 ⊕ ℕ) (v : BosonicFockSpace) :
    pekarResponseTensorIsometry b i (((Real.sqrt (StrongCoupling.Pekar.responseEigenvalueWeight i):ℝ):ℂ) • v)=
      pekarElectronFockEnergyTensor b (pekarHessianResponseColumn i) v := by
  have hc : (((Real.sqrt (StrongCoupling.Pekar.responseEigenvalueWeight i))⁻¹:ℝ):ℂ)*
      ((Real.sqrt (StrongCoupling.Pekar.responseEigenvalueWeight i):ℝ):ℂ)=1 := by
    rw [←Complex.ofReal_mul,inv_mul_cancel₀ (Real.sqrt_pos.2 (pekarResponseEigenvalueWeight_pos i)).ne']
    rfl
  apply Subtype.ext
  funext ν
  change (((Real.sqrt (StrongCoupling.Pekar.responseEigenvalueWeight i))⁻¹:ℝ):ℂ) •
    ((b.repr (((Real.sqrt (StrongCoupling.Pekar.responseEigenvalueWeight i):ℝ):ℂ) • v) ν) • pekarHessianResponseColumn i)=
    (b.repr v ν) • pekarHessianResponseColumn i
  rw [map_smul]
  change (((Real.sqrt (StrongCoupling.Pekar.responseEigenvalueWeight i))⁻¹:ℝ):ℂ) •
    ((((Real.sqrt (StrongCoupling.Pekar.responseEigenvalueWeight i):ℝ):ℂ)*b.repr v ν) • pekarHessianResponseColumn i)=_
  rw [smul_smul,←mul_assoc,hc,one_mul]

private lemma pekarResponseEnergyEmbedding_fields_hasSum (u : PhononNumberFormGraph) :
    HasSum (fun i : Fin 3 ⊕ ℕ =>
      pekarElectronFockEnergyTensor (occupationFockHilbertBasis StrongCoupling.Pekar.hessianComplexBasis)
        (pekarHessianResponseColumn i) (ordinaryFieldHalfMap (StrongCoupling.Pekar.hessianComplexBasis i) u))
      (pekarResponseEnergyEmbedding (weightedFieldVector StrongCoupling.Pekar.hessianComplexBasis StrongCoupling.Pekar.responseEigenvalueWeight
        (fun i => (pekarResponseEigenvalueWeight_pos i).le) StrongCoupling.Pekar.responseEigenvalueWeight_hasSum.summable u)) := by
  let V := weightedFieldVector StrongCoupling.Pekar.hessianComplexBasis StrongCoupling.Pekar.responseEigenvalueWeight
    (fun i => (pekarResponseEigenvalueWeight_pos i).le) StrongCoupling.Pekar.responseEigenvalueWeight_hasSum.summable u
  have hs : HasSum (fun i => pekarResponseTensorIsometry
      (occupationFockHilbertBasis StrongCoupling.Pekar.hessianComplexBasis) i (V i))
      (pekarResponseEnergyEmbedding V) :=
    (pekarResponseTensorIsometry_orthogonal
      (occupationFockHilbertBasis StrongCoupling.Pekar.hessianComplexBasis)).hasSum_linearIsometry V
  exact hs.congr_fun (fun i =>
    (pekarResponseTensorIsometry_weighted (occupationFockHilbertBasis StrongCoupling.Pekar.hessianComplexBasis)
      i (ordinaryFieldHalfMap (StrongCoupling.Pekar.hessianComplexBasis i) u)).symm)

/-- The defining series is the literal original unnormalized response-column
series, with exact sign and factor, converging in the complete energy norm. -/
theorem pekarElectronEnergyFieldMap_hasSum (u : PhononNumberFormGraph) :
    HasSum (fun i : Fin 3 ⊕ ℕ => (-1/2:ℂ) •
      pekarElectronFockEnergyTensor (occupationFockHilbertBasis StrongCoupling.Pekar.hessianComplexBasis)
        (pekarHessianResponseColumn i) (ordinaryFieldHalfMap (StrongCoupling.Pekar.hessianComplexBasis i) u))
      (pekarElectronEnergyFieldMap u) :=
  HasSum.const_smul (-1/2:ℂ) (pekarResponseEnergyEmbedding_fields_hasSum u)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- Source coefficient expansion of the actual energy pairing with Rcal.
This precedes identification with the original singular offdiagonal form. -/
theorem pekarElectronEnergyFieldMap_tensor_pairing_hasSum
    (h : StrongCoupling.Pekar.electronOrthogonal StrongCoupling.Pekar.centeredMinimizer) (v : BosonicFockSpace)
    (u : PhononNumberFormGraph) :
    HasSum (fun i : Fin 3 ⊕ ℕ =>
      star (inner ℂ (StrongCoupling.Pekar.hessianComplexBasis i) (pekarElectronOffDiagonalField h.val))*
        inner ℂ v (ordinaryFieldHalfMap (StrongCoupling.Pekar.hessianComplexBasis i) u))
      (inner ℂ (pekarElectronFockEnergyTensor (occupationFockHilbertBasis StrongCoupling.Pekar.hessianComplexBasis) h v)
        (pekarElectronEnergyFieldMap u)) := by
  have hs := (pekarElectronEnergyFieldMap_hasSum u).mapL
    (innerSL ℂ (pekarElectronFockEnergyTensor (occupationFockHilbertBasis StrongCoupling.Pekar.hessianComplexBasis) h v))
  apply hs.congr_fun
  intro i
  change _=inner ℂ (pekarElectronFockEnergyTensor _ h v)
    ((-1/2:ℂ) • pekarElectronFockEnergyTensor _ (pekarHessianResponseColumn i)
      (ordinaryFieldHalfMap (StrongCoupling.Pekar.hessianComplexBasis i) u))
  rw [inner_smul_right,pekarElectronFockEnergyTensor_inner_form]
  change _=(-1/2:ℂ)*(StrongCoupling.Pekar.electronSesq _ _ _ h.val
    (StrongCoupling.Pekar.electronResponse (StrongCoupling.Pekar.hessianRealBasis i))*inner ℂ v _)
  rw [pekarElectronResponse_pairing]
  have he : StrongCoupling.Pekar.hessianRealFieldInclusion (StrongCoupling.Pekar.hessianRealBasis i)=StrongCoupling.Pekar.hessianComplexBasis i := by
    simp only [StrongCoupling.Pekar.hessianRealBasis_apply,StrongCoupling.Pekar.hessianComplexBasis_apply,StrongCoupling.Pekar.hessianComplexFamily]
  rw [he]
  ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

lemma sobolevL2Conjugation_complex_smul (c : ℂ) (f : OneBoson) :
    StrongCoupling.Analysis.Sobolev.l2Conjugation (c • f)=star c • StrongCoupling.Analysis.Sobolev.l2Conjugation f := by
  apply Lp.ext
  filter_upwards [StrongCoupling.Analysis.Sobolev.l2Conjugation_ae (c • f),Lp.coeFn_smul c f,
    Lp.coeFn_smul (star c) (StrongCoupling.Analysis.Sobolev.l2Conjugation f),StrongCoupling.Analysis.Sobolev.l2Conjugation_ae f] with x h1 h2 h3 h4
  rw [h1,h2,h3]
  simp only [Pi.smul_apply,smul_eq_mul,h4,star_mul]
  exact mul_comm _ _

/-- The source complex smearing combination in a REAL field basis. Annihilation
is conjugate-linear in f; creation acts on its actual conjugate. All series
converge as original Fock vectors on the whole original number graph. -/
theorem realBasisFieldSeries_hasSum {I : Type*} (b : HilbertBasis I ℂ OneBoson)
    (hreal : ∀ i, ∀ᵐ x ∂volume, (b i x).im=0) (f : OneBoson) (u : PhononNumberFormGraph) :
    HasSum (fun i => star (inner ℂ (b i) f) • ordinaryFieldHalfMap (b i) u)
      (ordinaryAnnihilationHalfMap f u+ordinaryCreationHalfMap (StrongCoupling.Analysis.Sobolev.l2Conjugation f) u) := by
  have ha := (b.hasSum_repr f).mapL (ordinaryAnnihilationParameterMap u)
  have ha' : HasSum (fun i => star (inner ℂ (b i) f) • ordinaryAnnihilationHalfMap (b i) u)
      (ordinaryAnnihilationHalfMap f u) := by
    simpa only [map_smulₛₗ,ordinaryAnnihilationParameterMap_apply,starRingEnd_apply,
      HilbertBasis.repr_apply_apply] using ha
  have hc := (b.hasSum_repr f).mapL StrongCoupling.Analysis.Sobolev.l2Conjugation
  have hc' : HasSum (fun i => star (inner ℂ (b i) f) • b i) (StrongCoupling.Analysis.Sobolev.l2Conjugation f) := by
    apply hc.congr_fun
    intro i
    rw [sobolevL2Conjugation_complex_smul,sobolevL2Conjugation_eq_self_of_real _ (hreal i)]
    rw [HilbertBasis.repr_apply_apply]
  have hk := hc'.mapL (ordinaryCreationParameterMap u)
  have hk' : HasSum (fun i => star (inner ℂ (b i) f) • ordinaryCreationHalfMap (b i) u)
      (ordinaryCreationHalfMap (StrongCoupling.Analysis.Sobolev.l2Conjugation f) u) := by
    simpa only [map_smul,ordinaryCreationParameterMap_apply] using hk
  apply (ha'.add hk').congr_fun
  intro i
  change star (inner ℂ (b i) f) •
    (ordinaryAnnihilationHalfMap (b i) u+ordinaryCreationHalfMap (b i) u)=_
  exact smul_add _ _ _

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

lemma pekarHessianComplexBasis_real (i : Fin 3 ⊕ ℕ) :
    ∀ᵐ x ∂volume, (StrongCoupling.Pekar.hessianComplexBasis i x).im=0 := by
  rw [StrongCoupling.Pekar.hessianComplexBasis_apply]
  change ∀ᵐ x ∂volume, (StrongCoupling.Pekar.hessianRealFieldInclusion (StrongCoupling.Pekar.hessianRealFamily i) x).im=0
  filter_upwards [StrongCoupling.Pekar.hessianRealFieldInclusion_ae (StrongCoupling.Pekar.hessianRealFamily i)] with x hx
  rw [hx]
  exact Complex.ofReal_im _

/-- Source complex tensor pairing with the original annihilator and creator,
including the necessary conjugation of the creation smearing. -/
theorem pekarElectronEnergyFieldMap_tensor_pairing
    (h : StrongCoupling.Pekar.electronOrthogonal StrongCoupling.Pekar.centeredMinimizer) (v : BosonicFockSpace)
    (u : PhononNumberFormGraph) :
    inner ℂ (pekarElectronFockEnergyTensor (occupationFockHilbertBasis StrongCoupling.Pekar.hessianComplexBasis) h v)
      (pekarElectronEnergyFieldMap u)=
      inner ℂ v (ordinaryAnnihilationHalfMap (pekarElectronOffDiagonalField h.val) u+
        ordinaryCreationHalfMap (StrongCoupling.Analysis.Sobolev.l2Conjugation (pekarElectronOffDiagonalField h.val)) u) := by
  have hs := (realBasisFieldSeries_hasSum StrongCoupling.Pekar.hessianComplexBasis pekarHessianComplexBasis_real
    (pekarElectronOffDiagonalField h.val) u).mapL (innerSL ℂ v)
  have hs' : HasSum (fun i : Fin 3 ⊕ ℕ =>
      star (inner ℂ (StrongCoupling.Pekar.hessianComplexBasis i) (pekarElectronOffDiagonalField h.val))*
        inner ℂ v (ordinaryFieldHalfMap (StrongCoupling.Pekar.hessianComplexBasis i) u))
      (inner ℂ v (ordinaryAnnihilationHalfMap (pekarElectronOffDiagonalField h.val) u+
        ordinaryCreationHalfMap (StrongCoupling.Analysis.Sobolev.l2Conjugation (pekarElectronOffDiagonalField h.val)) u)) := by
    simpa only [innerSL_apply_apply,inner_smul_right] using hs
  exact (pekarElectronEnergyFieldMap_tensor_pairing_hasSum h v u).unique hs'

/-- The source series also converges in the original physical Hilbert
space, through the proved genuine energy inclusion and literal tensors. -/
theorem pekarElectronEnergyFieldMap_physical_hasSum (u : PhononNumberFormGraph) :
    HasSum (fun i : Fin 3 ⊕ ℕ => (-1/2:ℂ) •
      tensorEmbedding volume ((pekarHessianResponseColumn i).val.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
        (ordinaryFieldHalfMap (StrongCoupling.Pekar.hessianComplexBasis i) u))
      (pekarElectronFockEnergyInclusion (occupationFockHilbertBasis StrongCoupling.Pekar.hessianComplexBasis)
        (pekarElectronEnergyFieldMap u)) := by
  have hs := (pekarElectronEnergyFieldMap_hasSum u).mapL
    (pekarElectronFockEnergyInclusion (occupationFockHilbertBasis StrongCoupling.Pekar.hessianComplexBasis))
  simpa only [map_smul,pekarElectronFockEnergyTensor_inclusion] using hs

/-- Actual weak H1 graph of Rcal u, with its same original physical value. -/
def pekarElectronEnergyFieldSobolev (u : PhononNumberFormGraph) :
    ResidualElectronSobolevSpace BosonicFockSpace :=
  pekarElectronFockEnergySobolev (occupationFockHilbertBasis StrongCoupling.Pekar.hessianComplexBasis)
    (pekarElectronEnergyFieldMap u)

lemma pekarElectronEnergyFieldSobolev_value (u : PhononNumberFormGraph) :
    (pekarElectronEnergyFieldSobolev u).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)=
      pekarElectronFockEnergyInclusion (occupationFockHilbertBasis StrongCoupling.Pekar.hessianComplexBasis)
        (pekarElectronEnergyFieldMap u) :=
  pekarElectronFockEnergySobolev_value _ _

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

/-- The actual adjoint transition field respects conjugation of the
original H1 coefficient, by its proved real kernel on the fixed real basis. -/
theorem pekarElectronOffDiagonalField_conjugation (h : StrongCoupling.Analysis.Sobolev.WeakSpace 1) :
    pekarElectronOffDiagonalField (sobolevConjugate h)=
      StrongCoupling.Analysis.Sobolev.l2Conjugation (pekarElectronOffDiagonalField h) := by
  apply StrongCoupling.Pekar.hessianComplexBasis.repr.injective
  apply Subtype.ext
  funext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply]
  let P := StrongCoupling.Pekar.hessianRieszProduct StrongCoupling.Pekar.centeredRepresentative StrongCoupling.Pekar.centeredRepresentative_memLp_three
  have he : StrongCoupling.Analysis.Sobolev.l2Conjugation (StrongCoupling.Pekar.hessianComplexBasis i)=StrongCoupling.Pekar.hessianComplexBasis i :=
    sobolevL2Conjugation_eq_self_of_real _ (pekarHessianComplexBasis_real i)
  have hp : StrongCoupling.Analysis.Sobolev.l2Conjugation (P (StrongCoupling.Pekar.hessianComplexBasis i))=P (StrongCoupling.Pekar.hessianComplexBasis i) := by
    apply sobolevL2Conjugation_eq_self_of_real
    filter_upwards [StrongCoupling.Pekar.hessianRieszProduct_ae StrongCoupling.Pekar.centeredRepresentative StrongCoupling.Pekar.centeredRepresentative_memLp_three
      (StrongCoupling.Pekar.hessianComplexBasis i),StrongCoupling.Pekar.sobolevOperator_realField_im_ae (StrongCoupling.Pekar.hessianRealBasis i)] with x hx hr
    have hei : StrongCoupling.Pekar.hessianRealFieldInclusion (StrongCoupling.Pekar.hessianRealBasis i)=StrongCoupling.Pekar.hessianComplexBasis i := by
      simp only [StrongCoupling.Pekar.hessianRealBasis_apply,StrongCoupling.Pekar.hessianComplexBasis_apply,StrongCoupling.Pekar.hessianComplexFamily]
    rw [hei] at hr
    change (P (StrongCoupling.Pekar.hessianComplexBasis i) x).im=0
    rw [hx]
    rw [Complex.mul_im,StrongCoupling.Pekar.centeredRepresentative_im,hr]
    ring
  have hR := sobolevL2Conjugation_inner (StrongCoupling.Pekar.hessianComplexBasis i) (pekarElectronOffDiagonalField h)
  rw [he] at hR
  rw [hR]
  unfold pekarElectronOffDiagonalField
  rw [ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right,
    sobolevConjugate_zeroth]
  have hL := sobolevL2Conjugation_inner (P (StrongCoupling.Pekar.hessianComplexBasis i))
    (h.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
  rw [hp] at hL
  exact hL

end Spatial.Analysis

end
end

section

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators

/-- Mixed evaluation of the original operator-norm ultraviolet limit. -/
theorem weightedFullAlphaAnnihilationForm_mixed_nat_tendsto
    (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
    (r : ℝ) (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
      m n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m n K)
    (α : ℝ) (ha : 1 ≤ α) (c : ℝ) (u v : AlphaFullFormDomain α) :
    Tendsto (fun n => weightedFullAlphaAnnihilationForm m hm hr hb hp α ha
      (physicalInverseNormCutoffSmearing c (positiveNatCutoff n).val (positiveNatCutoff n).property) u v)
      atTop (𝓝 (weightedFullAlphaSingularAnnihilationForm m hm hr hb hp α ha c u v)) := by
  have hc : Continuous (fun A : AlphaFullFormDomain α →L[ℂ] AlphaFullFormDomain α => inner ℂ u (A v)) :=
    continuous_const.inner (𝕜 := ℂ) (ContinuousLinearMap.apply ℂ (AlphaFullFormDomain α) v).continuous
  exact (hc.tendsto _).comp
    (weightedFullAlphaSingularAnnihilationOperator_nat_tendsto m hm hr hb hp α ha c)

end Spatial.Analysis

end
end
