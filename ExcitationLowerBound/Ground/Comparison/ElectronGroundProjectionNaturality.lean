import ExcitationLowerBound.Ground.Comparison.BoundedMultiplierLimits
import ExcitationLowerBound.Ground.Comparison.FullAlphaAnnihilationMixedLimit
import ExcitationLowerBound.Ground.Comparison.PekarProductEnergyDecomposition
import ExcitationLowerBound.Ground.Comparison.PhysicalConstantFieldProducts
import ExcitationLowerBound.Ground.Displacement.PekarResidualElectronGap
import ExcitationLowerBound.Ground.Preparation.PekarProductFormDomain
import ExcitationLowerBound.Projection.NormalizedGroundCoefficientBounds
import ExcitationLowerBound.Projection.ResidualElectronH1ReconstructionNorm
import StrongCoupling.Analysis.Sobolev.FirstOrder
import StrongCoupling.Analysis.Sobolev.Identities
import StrongCoupling.Analysis.Sobolev.Mollification
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Hessian.SquareRoot
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Analysis.TestFunctions
import StrongCoupling.Spatial.Energy.SmoothCompactProductCore

/-!
# Electron Ground Projection Naturality
-/

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons
local notation "b" => occupationFockHilbertBasis StrongCoupling.Pekar.hessianComplexBasis
local notation "cv" => dilationAmplitude (2*Real.pi)

def pekarSingularProductFunctional (α : ℝ) (ha : 1 ≤ α) (t : PhononNumberFormGraph) :
    FreeFormDomain →L⋆[ℂ] ℂ :=
  let T := alphaFullFormGraphMap α (by linarith : α ≠ 0)
  let B := weightedFullAlphaSingularHermitianForm unitConfigurationWeight unitConfigurationWeight_measurable
    (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation α ha cv
  (B.flip (T (pekarProductFormInput StrongCoupling.Pekar.centeredMinimizer t))).comp T

lemma pekarSingularProductFunctional_apply (α : ℝ) (ha : 1 ≤ α) (t : PhononNumberFormGraph) (U : FreeFormDomain) :
    pekarSingularProductFunctional α ha t U=
      weightedFullAlphaSingularHermitianForm unitConfigurationWeight unitConfigurationWeight_measurable
        (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation α ha cv
        (alphaFullFormGraphMap α (by linarith) U)
        (alphaFullFormGraphMap α (by linarith) (pekarProductFormInput StrongCoupling.Pekar.centeredMinimizer t)) := rfl

/-- Continuous energy and actual ground coefficient functional used only
for identifying the original singular form by its original graph core. -/
def pekarEnergyGroundFunctional (α : ℝ) (t : PhononNumberFormGraph) : FreeFormDomain →L⋆[ℂ] ℂ :=
  let Y := ordinaryAnnihilationHalfMap (pekarElectronOffDiagonalField StrongCoupling.Pekar.centeredMinimizer) t+
    ordinaryCreationHalfMap (StrongCoupling.Analysis.Sobolev.l2Conjugation (pekarElectronOffDiagonalField StrongCoupling.Pekar.centeredMinimizer)) t
  let G := (electronGroundProductLift (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))).adjoint.comp
    freeFormDomainInclusion
  ((α⁻¹:ℝ):ℂ) •
    (((innerSL ℂ).flip (pekarElectronEnergyFieldMap t)).comp (fullFormElectronEnergyCoordinates b)+
      ((innerSL ℂ).flip Y).comp G)

lemma pekarEnergyGroundFunctional_apply (α : ℝ) (t : PhononNumberFormGraph) (U : FreeFormDomain) :
    pekarEnergyGroundFunctional α t U=
      ((α⁻¹:ℝ):ℂ)*(inner ℂ (fullFormElectronEnergyCoordinates b U) (pekarElectronEnergyFieldMap t)+
        inner ℂ ((electronGroundProductLift (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))).adjoint U.val)
          (ordinaryAnnihilationHalfMap (pekarElectronOffDiagonalField StrongCoupling.Pekar.centeredMinimizer) t+
            ordinaryCreationHalfMap (StrongCoupling.Analysis.Sobolev.l2Conjugation (pekarElectronOffDiagonalField StrongCoupling.Pekar.centeredMinimizer)) t)) := by
  change ((α⁻¹:ℝ):ℂ)*(inner ℂ (fullFormElectronEnergyCoordinates b U) (pekarElectronEnergyFieldMap t)+
    inner ℂ ((electronGroundProductLift (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))).adjoint
      (freeFormDomainInclusion U)) _) = _
  exact congrArg (fun z : ElectronPhononSpace => ((α⁻¹:ℝ):ℂ)*
    (inner ℂ (fullFormElectronEnergyCoordinates b U) (pekarElectronEnergyFieldMap t)+
      inner ℂ ((electronGroundProductLift (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))).adjoint z)
        (ordinaryAnnihilationHalfMap (pekarElectronOffDiagonalField StrongCoupling.Pekar.centeredMinimizer) t+
          ordinaryCreationHalfMap (StrongCoupling.Analysis.Sobolev.l2Conjugation (pekarElectronOffDiagonalField StrongCoupling.Pekar.centeredMinimizer)) t)))
    (freeFormDomainInclusion_apply U)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis
open Spatial.Bosons

/-- The original form input underlying every old smooth compact product
core generator is a literal H1-by-number-graph product. -/
lemma smoothCompactProductFormInput_is_product (φ : SmoothScalarTest) (v : BosonicFockSpace)
    (hv : v ∈ finiteSectorDomain Sector) :
    ∃ (h : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (s : PhononNumberFormGraph),
      smoothProductGraphToFormMap (smoothProductSmoothInput φ v hv)=pekarProductFormInput h s := by
  let h := StrongCoupling.Analysis.Sobolev.ofTest 1 (StrongCoupling.Analysis.Sobolev.Test.ofSmoothScalarTest φ)
  let s : PhononNumberFormGraph := show (numberWeightedGraph Sector (1/2) (by norm_num)).domain from
    ⟨v,(finiteSectorDomain_le Sector (fun n => ((n:ℝ)+1)^(1/2:ℝ))) hv⟩
  refine ⟨h,s,?_⟩
  apply Subtype.ext
  rw [←freeFormDomainInclusion_apply (smoothProductGraphToFormMap (smoothProductSmoothInput φ v hv)),
    smoothProductGraphToForm_inclusion,smoothProductSmoothInput_ambient]
  change (ContinuousLinearMap.toSpanSingleton ℂ v).compLp φ.toL2=
    residualElectronBasisLift (numberDomainEmbedding (1/2) (by norm_num) s)
      (h.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
  have hs : numberDomainEmbedding (1/2) (by norm_num) s=v := by
    rw [numberDomainEmbedding_apply]
    rfl
  have hh : h.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)=φ.toL2 := by
    rw [StrongCoupling.Analysis.Sobolev.ofTest_zeroth,StrongCoupling.Analysis.Sobolev.Test.ofSmoothScalarTest_toLp_two]
  rw [hs,hh]
  rfl

/-- Literal finite H1-by-original-number-graph tensors are dense in the
original joint form graph. This is a refinement of the already verified
common smooth compact product core, with no changed number domain. -/
theorem unshiftedProductFormInputs_span_dense :
    Dense (Submodule.span ℂ {u : FreeFormDomain | ∃ (h : StrongCoupling.Analysis.Sobolev.WeakSpace 1)
      (s : PhononNumberFormGraph), u=pekarProductFormInput h s} : Set FreeFormDomain) := by
  let S : Submodule ℂ FreeFormDomain := Submodule.span ℂ
    {u : FreeFormDomain | ∃ (h : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (s : PhononNumberFormGraph), u=pekarProductFormInput h s}
  have hsub : smoothCompactProductFormCore ≤ S := by
    change smoothCompactProductGraphCore.map smoothProductGraphToFormMap.toLinearMap ≤ S
    rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro u ⟨φ,v,hv,hs,rfl⟩
    obtain ⟨h,s,he⟩ := smoothCompactProductFormInput_is_product φ v hv
    apply Submodule.subset_span
    exact ⟨h,s,he⟩
  intro u
  exact closure_mono hsub (smoothCompactProductFormCore_dense u)

end Spatial.Analysis

end
end

section

noncomputable section
open Set
namespace Spatial.Analysis
open Spatial.Bosons

/-- Original joint-graph continuity extends equality from literal products. -/
theorem unshiftedProductForm_antilinear_ext
    {F G : FreeFormDomain →L⋆[ℂ] ℂ}
    (hprod : ∀ (h : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (s : PhononNumberFormGraph),
      F (pekarProductFormInput h s)=G (pekarProductFormInput h s)) : F=G := by
  have hs : Submodule.span ℂ {u : FreeFormDomain | ∃ (h : StrongCoupling.Analysis.Sobolev.WeakSpace 1)
      (s : PhononNumberFormGraph), u=pekarProductFormInput h s} ≤ (F-G).ker := by
    apply Submodule.span_le.mpr
    rintro u ⟨h,s,rfl⟩
    exact sub_eq_zero.mpr (hprod h s)
  apply ContinuousLinearMap.ext
  intro U
  have hz : (F-G) U=0 := closure_minimal hs (F-G).isClosed_ker (unshiftedProductFormInputs_span_dense U)
  exact sub_eq_zero.mp hz

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons
local notation "m" => unitConfigurationWeight
local notation "hm" => unitConfigurationWeight_measurable
local notation "hb" => unitConfigurationWeight_bound
local notation "hp" => unitConfigurationWeight_permutation
local notation "hr" => (by norm_num : (0:ℝ) ≤ 1)
local notation "cv" => dilationAmplitude (2*Real.pi)
local notation "b" => occupationFockHilbertBasis StrongCoupling.Pekar.hessianComplexBasis

/-- Extension of the original singular pairing to the ENTIRE original
joint form graph. The energy coefficients represent the actual Q component;
the remaining term is the actual electron ground coefficient. -/
theorem pekarSingularHermitian_full_energy_decomposition
    (α : ℝ) (ha : 1 ≤ α) (U : FreeFormDomain) (t : PhononNumberFormGraph) :
    weightedFullAlphaSingularHermitianForm m hm hr hb hp α ha cv
      (alphaFullFormGraphMap α (by linarith) U)
      (alphaFullFormGraphMap α (by linarith) (pekarProductFormInput StrongCoupling.Pekar.centeredMinimizer t))=
      ((α⁻¹:ℝ):ℂ)*(inner ℂ (fullFormElectronEnergyCoordinates b U) (pekarElectronEnergyFieldMap t)+
        inner ℂ ((electronGroundProductLift (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))).adjoint U.val)
          (ordinaryAnnihilationHalfMap (pekarElectronOffDiagonalField StrongCoupling.Pekar.centeredMinimizer) t+
            ordinaryCreationHalfMap (StrongCoupling.Analysis.Sobolev.l2Conjugation (pekarElectronOffDiagonalField StrongCoupling.Pekar.centeredMinimizer)) t)) := by
  have he : pekarSingularProductFunctional α ha t=pekarEnergyGroundFunctional α t := by
    apply unshiftedProductForm_antilinear_ext
    intro h s
    exact (pekarSingularProductFunctional_apply α ha t (pekarProductFormInput h s)).trans
      ((pekarSingularHermitian_product_energy_decomposition α ha h s t).trans
        (pekarEnergyGroundFunctional_apply α t (pekarProductFormInput h s)).symm)
  exact (pekarSingularProductFunctional_apply α ha t U).symm.trans
    ((congrArg (fun L : FreeFormDomain →L⋆[ℂ] ℂ => L U) he).trans
      (pekarEnergyGroundFunctional_apply α t U))

/-- The original ground coefficient vanishes exactly on the original
physical Q range; the original full form-domain hypothesis is unchanged. -/
lemma electronGroundCoefficient_zero_of_excited (U : FreeFormDomain)
    (hQ : physicalElectronExcitationProjection
      (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) U.val=U.val) :
    (electronGroundProductLift (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))).adjoint U.val=0 := by
  let L := electronGroundProductLift (R := BosonicFockSpace)
    (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
  have h := congrArg L.adjoint hQ
  change L.adjoint (U.val-L (L.adjoint U.val))=L.adjoint U.val at h
  rw [map_sub,electronGroundProductLift_adjoint_lift _ StrongCoupling.Pekar.centeredMinimizer_mass] at h
  simpa only [sub_self] using h.symm

/-- source offdiagonal singular form identity on full original Q form
domain, with its specified energy representative and exact alpha scaling. -/
theorem pekarSingularHermitian_excited_energy_pairing
    (α : ℝ) (ha : 1 ≤ α) (U : FreeFormDomain) (t : PhononNumberFormGraph)
    (hQ : physicalElectronExcitationProjection
      (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) U.val=U.val) :
    weightedFullAlphaSingularHermitianForm m hm hr hb hp α ha cv
      (alphaFullFormGraphMap α (by linarith) U)
      (alphaFullFormGraphMap α (by linarith) (pekarProductFormInput StrongCoupling.Pekar.centeredMinimizer t))=
      ((α⁻¹:ℝ):ℂ)*inner ℂ (fullFormElectronEnergyCoordinates b U) (pekarElectronEnergyFieldMap t) := by
  have he := pekarSingularHermitian_full_energy_decomposition α ha U t
  let Y := ordinaryAnnihilationHalfMap (pekarElectronOffDiagonalField StrongCoupling.Pekar.centeredMinimizer) t+
    ordinaryCreationHalfMap (StrongCoupling.Analysis.Sobolev.l2Conjugation (pekarElectronOffDiagonalField StrongCoupling.Pekar.centeredMinimizer)) t
  have hg : inner ℂ ((electronGroundProductLift
      (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))).adjoint U.val) Y=0 := by
    rw [electronGroundCoefficient_zero_of_excited U hQ]
    exact inner_zero_left Y
  have hright := congrArg (fun z : ℂ => ((α⁻¹:ℝ):ℂ)*
    (inner ℂ (fullFormElectronEnergyCoordinates b U) (pekarElectronEnergyFieldMap t)+z)) hg
  exact he.trans (by simpa only [add_zero] using hright)

end Spatial.Analysis

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons
local notation "ψ" => StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)

/-- original regular-field annihilation has zero P/Q offdiagonal pairing. -/
theorem physicalConstantAnnihilation_excited_ground (f : OneBoson) (U : FreeFormDomain)
    (hQ : physicalElectronExcitationProjection ψ U.val=U.val) (t : PhononNumberFormGraph) :
    inner ℂ U.val (physicalConstantAnnihilationMap f (pekarProductFormInput StrongCoupling.Pekar.centeredMinimizer t))=0 := by
  have hprod := congrArg (fun V : ElectronPhononSpace => inner ℂ U.val V)
    (physicalConstantAnnihilationMap_product f StrongCoupling.Pekar.centeredMinimizer t)
  have hadj := ((electronGroundProductLift (R := BosonicFockSpace) ψ).adjoint_inner_left
    (ordinaryAnnihilationHalfMap f t) U.val).symm
  have hz := congrArg (fun v : BosonicFockSpace => inner ℂ v (ordinaryAnnihilationHalfMap f t))
    (electronGroundCoefficient_zero_of_excited U hQ)
  exact hprod.trans (hadj.trans (hz.trans (inner_zero_left _)))

/-- The reverse regular annihilation offdiagonal is zero on the same
original graph, by the native whole-graph creator adjoint identity. -/
theorem physicalConstantAnnihilation_ground_excited (f : OneBoson) (U : FreeFormDomain)
    (hQ : physicalElectronExcitationProjection ψ U.val=U.val) (t : PhononNumberFormGraph) :
    inner ℂ (pekarProductFormInput StrongCoupling.Pekar.centeredMinimizer t).val (physicalConstantAnnihilationMap f U)=0 := by
  have hprod := congrArg (fun V : ElectronPhononSpace => inner ℂ V U.val)
    (physicalConstantCreationMap_product f StrongCoupling.Pekar.centeredMinimizer t)
  have hadj := ((electronGroundProductLift (R := BosonicFockSpace) ψ).adjoint_inner_right
    (ordinaryCreationHalfMap f t) U.val).symm
  have hz := congrArg (fun v : BosonicFockSpace => inner ℂ (ordinaryCreationHalfMap f t) v)
    (electronGroundCoefficient_zero_of_excited U hQ)
  exact (physicalConstantCreation_annihilation_pairing f
    (pekarProductFormInput StrongCoupling.Pekar.centeredMinimizer t) U).symm.trans
      (hprod.trans (hadj.trans (hz.trans (inner_zero_right _))))

end Spatial.Analysis

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons
local notation "m" => unitConfigurationWeight
local notation "hm" => unitConfigurationWeight_measurable
local notation "hb" => unitConfigurationWeight_bound
local notation "hp" => unitConfigurationWeight_permutation
local notation "hr" => (by norm_num : (0:ℝ) ≤ 1)
local notation "cv" => dilationAmplitude (2*Real.pi)
local notation "b" => occupationFockHilbertBasis StrongCoupling.Pekar.hessianComplexBasis

/-- source original P/Q expansion of the actual shifted field, with the
actual ground cancellation and both regular offdiagonal pairings zero. -/
theorem physicalShiftedInteraction_projected_split (α : ℝ) (ha : 1 ≤ α) (U : FreeFormDomain) :
    physicalShiftedInteraction α ha StrongCoupling.Pekar.centeredField U=
      physicalShiftedInteraction α ha StrongCoupling.Pekar.centeredField (pekarExcitedFormProjection U)-
      2*(weightedFullAlphaSingularHermitianForm m hm hr hb hp α ha cv
        (alphaFullFormGraphMap α (by linarith) (pekarExcitedFormProjection U))
        (alphaFullFormGraphMap α (by linarith) (pekarGroundFormProjection U))).re := by
  let P := pekarGroundFormProjection U
  let Q := pekarExcitedFormProjection U
  let H := weightedFullAlphaSingularHermitianForm m hm hr hb hp α ha cv
    (alphaFullFormGraphMap α (by linarith) Q) (alphaFullFormGraphMap α (by linarith) P)
  have hs := (congrArg (physicalShiftedInteraction α ha StrongCoupling.Pekar.centeredField)
    (pekarGroundFormProjection_add_excited U)).symm.trans
      (physicalShiftedInteraction_add α ha StrongCoupling.Pekar.centeredField P Q)
  have hP := physicalShiftedInteraction_ground_projection_zero α ha U
  have hPQ := physicalConstantAnnihilation_ground_excited ((α:ℂ) • StrongCoupling.Pekar.centeredField) Q
    (pekarExcitedFormProjection_fixed U) (pekarGroundNumberCoefficient U)
  have hQP := physicalConstantAnnihilation_excited_ground ((α:ℂ) • StrongCoupling.Pekar.centeredField) Q
    (pekarExcitedFormProjection_fixed U) (pekarGroundNumberCoefficient U)
  have hreg := congrArg₂ (fun x y : ℂ => x+y) hPQ hQP
  have hc := congrArg₂ (fun p : ℝ => fun r : ℂ =>
    p+physicalShiftedInteraction α ha StrongCoupling.Pekar.centeredField Q-2*H.re+2*α⁻¹^2*r.re) hP hreg
  refine hs.trans (hc.trans ?_)
  simp only [zero_add,add_zero,Complex.zero_re,mul_zero]
  rfl

/-- source exact energy-space cross term in the original full shifted
interaction. It is the original singular form identity, not a new field. -/
theorem physicalShiftedInteraction_energy_cross (α : ℝ) (ha : 1 ≤ α) (U : FreeFormDomain) :
    physicalShiftedInteraction α ha StrongCoupling.Pekar.centeredField U=
      physicalShiftedInteraction α ha StrongCoupling.Pekar.centeredField (pekarExcitedFormProjection U)-
      2*α⁻¹*(inner ℂ (fullFormElectronEnergyCoordinates b (pekarExcitedFormProjection U))
        (pekarElectronEnergyFieldMap (pekarGroundNumberCoefficient U))).re := by
  have hE := pekarSingularHermitian_excited_energy_pairing α ha (pekarExcitedFormProjection U)
    (pekarGroundNumberCoefficient U) (pekarExcitedFormProjection_fixed U)
  have hc := congrArg (fun z : ℂ =>
    physicalShiftedInteraction α ha StrongCoupling.Pekar.centeredField (pekarExcitedFormProjection U)-2*z.re) hE
  refine (physicalShiftedInteraction_projected_split α ha U).trans (hc.trans ?_)
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

lemma fullFormElectronSobolev_gradient (U : FreeFormDomain) :
    residualElectronGradientNorm (fullFormElectronSobolev U)=
      ‖freeMomentumModulus ⟨U.val,freeForm_momentum_mem (show freeFormOperator.domain from U)⟩‖ :=
  (exists_freeForm_electronGradient U).choose_spec.2

/-- source shifted-energy identity on the ENTIRE original form graph,
with the actual Weyl displacement, actual Pekar field, unscaled number
operator, and specified actual Q-energy coefficient norm. -/
theorem pekarShiftedEnergy_identity {J : Type*} [Countable J]
    (b : HilbertBasis J ℂ BosonicFockSpace) (α : ℝ) (ha : 1 ≤ α) (U : FreeFormDomain) :
    (fullSpacePhysicalForm α ha
      (show freeFormOperator.domain from constantWeylFormInput ((α:ℂ) • StrongCoupling.Pekar.centeredField) U)
      (show freeFormOperator.domain from constantWeylFormInput ((α:ℂ) • StrongCoupling.Pekar.centeredField) U)).re-
      StrongCoupling.Pekar.massEnergy 1*‖U.val‖^2=
      ‖fullFormElectronEnergyCoordinates b U‖^2+
      α⁻¹^2*‖physicalNumberPower (1/2) (uniformRootInput U)‖^2+
      physicalShiftedInteraction α ha StrongCoupling.Pekar.centeredField U := by
  have h := fullSpacePhysicalForm_pekar_completion b α ha U (fullFormElectronSobolev U)
    (fullFormElectronSobolev_value U) (fullFormElectronSobolev_gradient U)
  exact h.trans (congrArg (fun x : ℝ => x+
    α⁻¹^2*‖physicalNumberPower (1/2) (uniformRootInput U)‖^2+
    physicalShiftedInteraction α ha StrongCoupling.Pekar.centeredField U) (fullFormElectronEnergyCoordinates_norm_sq b U).symm)

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons

lemma fullFormElectronSobolev_mass_le (U : FreeFormDomain) : ‖U.val‖ ≤ ‖fullFormElectronSobolev U‖ := by
  have h := PiLp.norm_apply_le (fullFormElectronSobolev U).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)
  change ‖(fullFormElectronSobolev U).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖ ≤ ‖fullFormElectronSobolev U‖ at h
  exact (congrArg (fun V : ElectronPhononSpace => ‖V‖) (fullFormElectronSobolev_value U)).symm.le.trans h

lemma fullFormElectronSobolev_gradient_le (U : FreeFormDomain) :
    ‖freeMomentumModulus ⟨U.val,freeForm_momentum_mem (show freeFormOperator.domain from U)⟩‖ ≤
      ‖fullFormElectronSobolev U‖ := by
  have hn := residualElectronSobolevSpace_norm_sq (fullFormElectronSobolev U)
  rw [StrongCoupling.Analysis.Sobolev.sum_firstOrderIndex] at hn
  have hg := congrArg (fun r : ℝ => r^2) (fullFormElectronSobolev_gradient U)
  unfold residualElectronGradientNorm at hg
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))] at hg
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  nlinarith [sq_nonneg ‖(fullFormElectronSobolev U).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
variable {R S : Type*} [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [CompleteSpace S]

lemma electronGroundProductLift_naturality (ψ : Spatial.OnePhonon) (T : R →L[ℂ] S) (v : R) :
    T.compLpL 2 volume (electronGroundProductLift ψ v)=electronGroundProductLift ψ (T v) := by
  apply Lp.ext
  filter_upwards [T.coeFn_compLpL (electronGroundProductLift ψ v),
    residualElectronBasisLift_ae v ψ,residualElectronBasisLift_ae (T v) ψ] with x ht hl hr
  change T.compLpL 2 volume (residualElectronBasisLift v ψ) x=residualElectronBasisLift (T v) ψ x
  simp only [electronGroundProductLift_apply] at ht
  rw [ht,hl,hr,map_smul]

/-- Original physical electron Q commutes with every bounded residual
operator, hence with each original phonon number cutoff. -/
theorem physicalElectronExcitationProjection_naturality (ψ : Spatial.OnePhonon)
    (T : R →L[ℂ] S) (U : Lp R 2 (volume : Measure Spatial.EuclideanSpace3)) :
    physicalElectronExcitationProjection ψ (T.compLpL 2 volume U)=
      T.compLpL 2 volume (physicalElectronExcitationProjection ψ U) := by
  rw [physicalElectronExcitationProjection_apply,physicalElectronExcitationProjection_apply,map_sub]
  exact congrArg (fun v : Lp S 2 (volume : Measure Spatial.EuclideanSpace3) => T.compLpL 2 volume U-v)
    ((congrArg (electronGroundProductLift (R := S) ψ)
      (electronGroundProductLift_adjoint_naturality ψ T U).symm).trans
        (electronGroundProductLift_naturality ψ T ((electronGroundProductLift (R := R) ψ).adjoint U)).symm)

end Spatial.Analysis

end
end
