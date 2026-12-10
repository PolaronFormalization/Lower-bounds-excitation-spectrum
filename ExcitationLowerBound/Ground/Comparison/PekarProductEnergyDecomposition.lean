import ExcitationLowerBound.Ground.Comparison.FullAlphaAnnihilationMixedLimit
import ExcitationLowerBound.Ground.Comparison.PhysicalConstantFieldProducts
import ExcitationLowerBound.Ground.Preparation.PekarBandApproximation
import ExcitationLowerBound.Ground.Preparation.PekarProductFormDomain
import ExcitationLowerBound.Projection.FullFormEnergyCoordinates
import ExcitationLowerBound.Projection.ResidualElectronH1ReconstructionNorm
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Classical.Electron.EnergySpace
import StrongCoupling.Classical.Hessian.Operator.Definition
import StrongCoupling.Classical.Hessian.SquareRoot
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Energy.UltravioletCutoffNorms

/-!
# Pekar Product Energy Decomposition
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

lemma pekarProduct_annihilation_swap_conjugation (h : StrongCoupling.Analysis.Sobolev.WeakSpace 1)
    (s t : PhononNumberFormGraph) (g : OneBoson) :
    weightedFullAnnihilationForm m hm hr hb hp g (pekarProductFormInput StrongCoupling.Pekar.centeredMinimizer s)
      (pekarProductFormInput h t)=
    weightedFullAnnihilationForm m hm hr hb hp g (pekarProductFormInput (sobolevConjugate h) s)
      (pekarProductFormInput StrongCoupling.Pekar.centeredMinimizer t) := by
  rw [pekarMixedProductFormInput_field_pairing,pekarMixedProductFormInput_field_pairing]
  apply integral_congr_ae
  filter_upwards [StrongCoupling.Pekar.centeredRepresentative_ae,sobolevConjugate_zeroth_ae h] with x hψ hc
  rw [hψ,hc,star_star]
  have hreal : star (StrongCoupling.Pekar.centeredRepresentative x)=StrongCoupling.Pekar.centeredRepresentative x := by
    apply Complex.ext <;> simp [StrongCoupling.Pekar.centeredRepresentative_im]
  rw [hreal,mul_comm (StrongCoupling.Pekar.centeredRepresentative x)]

/-- The swapped original singular product form supplies the creation
smearing, with its necessary actual complex conjugation. -/
theorem pekarSingularTransition_swapped_annihilation_pairing
    (α : ℝ) (ha : 1 ≤ α) (h : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (s t : PhononNumberFormGraph) :
    weightedFullAlphaSingularAnnihilationForm m hm hr hb hp α ha cv
      (alphaFullFormGraphMap α (by linarith) (pekarProductFormInput StrongCoupling.Pekar.centeredMinimizer s))
      (alphaFullFormGraphMap α (by linarith) (pekarProductFormInput h t))=
      ((α⁻¹:ℝ):ℂ)*inner ℂ (numberDomainEmbedding (1/2) (by norm_num) s)
        (ordinaryAnnihilationHalfMap (StrongCoupling.Analysis.Sobolev.l2Conjugation (pekarElectronOffDiagonalField h)) t) := by
  let T := alphaFullFormGraphMap α (by linarith : α ≠ 0)
  have hl := weightedFullAlphaAnnihilationForm_mixed_nat_tendsto m hm 1 hr hb hp α ha cv
    (T (pekarProductFormInput StrongCoupling.Pekar.centeredMinimizer s)) (T (pekarProductFormInput h t))
  have hright := weightedFullAlphaAnnihilationForm_mixed_nat_tendsto m hm 1 hr hb hp α ha cv
    (T (pekarProductFormInput (sobolevConjugate h) s)) (T (pekarProductFormInput StrongCoupling.Pekar.centeredMinimizer t))
  have he (n : ℕ) :
      weightedFullAlphaAnnihilationForm m hm (by norm_num : (0:ℝ) ≤ 1) hb hp α ha
        (physicalInverseNormCutoffSmearing cv (positiveNatCutoff n).val (positiveNatCutoff n).property)
        (T (pekarProductFormInput StrongCoupling.Pekar.centeredMinimizer s)) (T (pekarProductFormInput h t))=
      weightedFullAlphaAnnihilationForm m hm (by norm_num : (0:ℝ) ≤ 1) hb hp α ha
        (physicalInverseNormCutoffSmearing cv (positiveNatCutoff n).val (positiveNatCutoff n).property)
        (T (pekarProductFormInput (sobolevConjugate h) s)) (T (pekarProductFormInput StrongCoupling.Pekar.centeredMinimizer t)) := by
    have hT (u : FreeFormDomain) : alphaFullToFreeForm α ha (T u)=u :=
      (alphaFullFormGraphEquiv α (by linarith)).symm_apply_apply u
    rw [weightedFullAlphaAnnihilationForm_transport,weightedFullAlphaAnnihilationForm_transport,
      hT,hT,hT,hT,pekarProduct_annihilation_swap_conjugation]
  have hv := tendsto_nhds_unique (hl.congr' (Filter.Eventually.of_forall he)) hright
  refine hv.trans ?_
  rw [pekarSingularTransition_annihilation_pairing,pekarElectronOffDiagonalField_conjugation]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons
local notation "m" => unitConfigurationWeight
local notation "hm" => unitConfigurationWeight_measurable
local notation "hb" => unitConfigurationWeight_bound
local notation "hp" => unitConfigurationWeight_permutation
local notation "hr" => (by norm_num : (0:ℝ) ≤ 1)
local notation "cv" => dilationAmplitude (2*Real.pi)

/-- original singular Hermitian interaction on actual product form inputs,
identified with the source energy pairing. No replacement field form is defined. -/
theorem pekarSingularHermitian_energy_tensor_pairing
    (α : ℝ) (ha : 1 ≤ α) (h : StrongCoupling.Pekar.electronOrthogonal StrongCoupling.Pekar.centeredMinimizer)
    (s t : PhononNumberFormGraph) :
    weightedFullAlphaSingularHermitianForm m hm hr hb hp α ha cv
      (alphaFullFormGraphMap α (by linarith) (pekarProductFormInput h.val s))
      (alphaFullFormGraphMap α (by linarith) (pekarProductFormInput StrongCoupling.Pekar.centeredMinimizer t))=
      ((α⁻¹:ℝ):ℂ)*inner ℂ
        (pekarElectronFockEnergyTensor (occupationFockHilbertBasis StrongCoupling.Pekar.hessianComplexBasis) h
          (numberDomainEmbedding (1/2) (by norm_num) s)) (pekarElectronEnergyFieldMap t) := by
  have hsum := weightedFullAlphaSingularHermitianForm_apply_annihilation m hm hr hb hp α ha cv
    (alphaFullFormGraphMap α (by linarith) (pekarProductFormInput h.val s))
    (alphaFullFormGraphMap α (by linarith) (pekarProductFormInput StrongCoupling.Pekar.centeredMinimizer t))
  have hfirst := pekarSingularTransition_annihilation_pairing α ha h.val s t
  have hsecond := pekarSingularTransition_swapped_annihilation_pairing α ha h.val t s
  have he := hsum.trans (congrArg₂ (fun z w : ℂ => z+star w) hfirst hsecond)
  refine he.trans ?_
  rw [pekarElectronEnergyFieldMap_tensor_pairing]
  rw [star_mul]
  have hα : star ((α⁻¹:ℝ):ℂ)=((α⁻¹:ℝ):ℂ) := Complex.conj_ofReal _
  rw [hα]
  have hc := ordinaryCreationHalfMap_annihilation_pairing
    (StrongCoupling.Analysis.Sobolev.l2Conjugation (pekarElectronOffDiagonalField h.val)) t s
  have hcs := congrArg (fun z : ℂ => star z) hc
  simp only [←starRingEnd_apply] at hcs
  rw [inner_conj_symm] at hcs
  simp only [starRingEnd_apply] at hcs
  rw [←hcs,inner_add_right,mul_add]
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
local notation "m" => unitConfigurationWeight
local notation "hm" => unitConfigurationWeight_measurable
local notation "hb" => unitConfigurationWeight_bound
local notation "hp" => unitConfigurationWeight_permutation
local notation "hr" => (by norm_num : (0:ℝ) ≤ 1)
local notation "cv" => dilationAmplitude (2*Real.pi)

/-- The original singular Hermitian product form, with the literal native
annihilation and creation smearings, for every original H1 electron factor. -/
theorem pekarSingularHermitian_product_field_pairing
    (α : ℝ) (ha : 1 ≤ α) (h : StrongCoupling.Analysis.Sobolev.WeakSpace 1)
    (s t : PhononNumberFormGraph) :
    weightedFullAlphaSingularHermitianForm m hm hr hb hp α ha cv
      (alphaFullFormGraphMap α (by linarith) (pekarProductFormInput h s))
      (alphaFullFormGraphMap α (by linarith) (pekarProductFormInput StrongCoupling.Pekar.centeredMinimizer t))=
      ((α⁻¹:ℝ):ℂ)*inner ℂ (numberDomainEmbedding (1/2) (by norm_num) s)
        (ordinaryAnnihilationHalfMap (pekarElectronOffDiagonalField h) t+
          ordinaryCreationHalfMap (StrongCoupling.Analysis.Sobolev.l2Conjugation (pekarElectronOffDiagonalField h)) t) := by
  have hsum := weightedFullAlphaSingularHermitianForm_apply_annihilation m hm hr hb hp α ha cv
    (alphaFullFormGraphMap α (by linarith) (pekarProductFormInput h s))
    (alphaFullFormGraphMap α (by linarith) (pekarProductFormInput StrongCoupling.Pekar.centeredMinimizer t))
  have hfirst := pekarSingularTransition_annihilation_pairing α ha h s t
  have hsecond := pekarSingularTransition_swapped_annihilation_pairing α ha h t s
  have he := hsum.trans (congrArg₂ (fun z w : ℂ => z+star w) hfirst hsecond)
  refine he.trans ?_
  rw [star_mul]
  have hα : star ((α⁻¹:ℝ):ℂ)=((α⁻¹:ℝ):ℂ) := Complex.conj_ofReal _
  rw [hα]
  have hc := ordinaryCreationHalfMap_annihilation_pairing
    (StrongCoupling.Analysis.Sobolev.l2Conjugation (pekarElectronOffDiagonalField h)) t s
  have hcs := congrArg (fun z : ℂ => star z) hc
  simp only [←starRingEnd_apply] at hcs
  rw [inner_conj_symm] at hcs
  simp only [starRingEnd_apply] at hcs
  rw [←hcs,inner_add_right,mul_add]
  ring

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons

/-- The actual original product form input is complex-linear in its
H1 electron factor, with the original graph-domain witnesses retained. -/
def pekarProductFormElectronLinear (s : PhononNumberFormGraph) : StrongCoupling.Analysis.Sobolev.WeakSpace 1 →ₗ[ℂ] FreeFormDomain where
  toFun h := pekarProductFormInput h s
  map_add' h k := by
    apply Subtype.ext
    change residualElectronBasisLift (numberDomainEmbedding (1/2) (by norm_num) s)
      (h.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)+k.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))=_
    exact (residualElectronBasisLift (numberDomainEmbedding (1/2) (by norm_num) s)).map_add _ _
  map_smul' c h := by
    apply Subtype.ext
    change residualElectronBasisLift (numberDomainEmbedding (1/2) (by norm_num) s)
      (c • h.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))=_
    exact (residualElectronBasisLift (numberDomainEmbedding (1/2) (by norm_num) s)).map_smul c _

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

lemma residualElectronBasisCoefficient_product {R : Type*} [NormedAddCommGroup R]
    [InnerProductSpace ℂ R] [CompleteSpace R] (z w : R) (φ : Spatial.OnePhonon) :
    residualElectronBasisCoefficient z (residualElectronBasisLift w φ)=inner ℂ z w • φ := by
  apply Lp.ext
  filter_upwards [(innerSL ℂ z).coeFn_compLpL (residualElectronBasisLift w φ),
    residualElectronBasisLift_ae w φ,Lp.coeFn_smul (inner ℂ z w) φ] with x hc hl hs
  change residualElectronBasisCoefficient z (residualElectronBasisLift w φ) x=_ at hc ⊢
  rw [hc,hl,hs,Pi.smul_apply,innerSL_apply_apply,inner_smul_right]
  change φ x*inner ℂ z w=inner ℂ z w*φ x
  ring

/-- The original product form input has its literal H1 occupation
coefficients; this uses genuine weak-derivative uniqueness. -/
lemma fullFormElectronSobolev_product_coordinates {J : Type*} [Countable J]
    (b : HilbertBasis J ℂ BosonicFockSpace) (h : StrongCoupling.Analysis.Sobolev.WeakSpace 1)
    (s : PhononNumberFormGraph) (j : J) :
    residualElectronGraphCoordinates b (fullFormElectronSobolev (pekarProductFormInput h s)) j=
      inner ℂ (b j) (numberDomainEmbedding (1/2) (by norm_num) s) • h := by
  apply StrongCoupling.Analysis.Sobolev.weakSpace_zeroth_injective 1
  dsimp only
  rw [residualElectronGraphCoordinates_coordinate,fullFormElectronSobolev_value]
  change residualElectronBasisCoefficient (b j)
    (residualElectronBasisLift (numberDomainEmbedding (1/2) (by norm_num) s)
      (h.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)))=_
  rw [residualElectronBasisCoefficient_product]
  rfl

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
private local instance energyProductCoordinatesNormedAddCommGroup : NormedAddCommGroup E := chosenElectronEnergyNorm
private local instance energyProductCoordinatesSeminormedAddCommGroup : SeminormedAddCommGroup E := chosenElectronEnergyNorm.toSeminormedAddCommGroup
private local instance energyProductCoordinatesNorm : Norm E := chosenElectronEnergyNorm.toNorm
private local instance energyProductCoordinatesUniformSpace : UniformSpace E := chosenElectronEnergyNorm.toMetricSpace.toUniformSpace
private local instance energyProductCoordinatesInner : Inner ℂ E := chosenElectronEnergyInner.toInner
private local instance energyProductCoordinatesInnerProductSpace : InnerProductSpace ℂ E := chosenElectronEnergyInner
private local instance energyProductCoordinatesCompleteSpace : CompleteSpace E :=
  StrongCoupling.Pekar.electronEnergy_complete StrongCoupling.Pekar.centeredMinimizer StrongCoupling.Pekar.centeredMinimizer_mass
    StrongCoupling.Pekar.centeredMinimizer_energy StrongCoupling.Pekar.hessianRealProfile StrongCoupling.Pekar.hessianRealProfile_contDiff
    StrongCoupling.Pekar.hessianRealProfile_pos StrongCoupling.Pekar.hessianRealProfile_ae

/-- Original product form inputs map to the literal source energy tensor
of the actual bounded scalar excitation projection. -/
lemma fullFormElectronEnergyCoordinates_product {J : Type*} [Countable J]
    (b : HilbertBasis J ℂ BosonicFockSpace) (h : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (s : PhononNumberFormGraph) :
    fullFormElectronEnergyCoordinates b (pekarProductFormInput h s)=
      pekarElectronFockEnergyTensor b (pekarElectronEnergyProjection h)
        (numberDomainEmbedding (1/2) (by norm_num) s) := by
  apply Subtype.ext
  funext j
  change pekarElectronEnergyProjection
    (residualElectronGraphCoordinates b (fullFormElectronSobolev (pekarProductFormInput h s)) j)=
      (b.repr (numberDomainEmbedding (1/2) (by norm_num) s) j) • pekarElectronEnergyProjection h
  rw [fullFormElectronSobolev_product_coordinates,map_smul,HilbertBasis.repr_apply_apply]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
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

private lemma unshiftedProduct_excitation_decomposition
    (α : ℝ) (ha : 1 ≤ α) (h : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (s t : PhononNumberFormGraph) :
    let T := alphaFullFormGraphMap α (by linarith : α ≠ 0)
    let B := weightedFullAlphaSingularHermitianForm m hm hr hb hp α ha cv
    B (T (pekarProductFormInput h s)) (T (pekarProductFormInput StrongCoupling.Pekar.centeredMinimizer t))=
      B (T (pekarProductFormInput (pekarElectronEnergyProjection h).val s))
        (T (pekarProductFormInput StrongCoupling.Pekar.centeredMinimizer t))+
      star (inner ℂ (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
        (h.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)))*
        B (T (pekarProductFormInput StrongCoupling.Pekar.centeredMinimizer s))
          (T (pekarProductFormInput StrongCoupling.Pekar.centeredMinimizer t)) := by
  let q := pekarElectronEnergyProjection h
  let c := inner ℂ (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (h.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
  have hd : h=q.val+c • StrongCoupling.Pekar.centeredMinimizer := by
    change h=(h-c • StrongCoupling.Pekar.centeredMinimizer)+c • StrongCoupling.Pekar.centeredMinimizer
    exact (sub_add_cancel h (c • StrongCoupling.Pekar.centeredMinimizer)).symm
  let T := alphaFullFormGraphMap α (by linarith : α ≠ 0)
  let L := T.toLinearMap.comp (pekarProductFormElectronLinear s)
  let B := weightedFullAlphaSingularHermitianForm m hm hr hb hp α ha cv
  let W := T (pekarProductFormInput StrongCoupling.Pekar.centeredMinimizer t)
  have hL : L h=L q.val+c • L StrongCoupling.Pekar.centeredMinimizer := by
    rw [hd,L.map_add,L.map_smul]
  have he : B (L h) W=B (L q.val) W+star c*B (L StrongCoupling.Pekar.centeredMinimizer) W := by
    rw [hL]
    simp only [map_add,map_smulₛₗ,add_apply,smul_apply,
      starRingEnd_apply,smul_eq_mul]
  exact he

private lemma unshiftedProduct_energy_ground_sum
    (α : ℝ) (ha : 1 ≤ α) (h : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (s t : PhononNumberFormGraph) :
    weightedFullAlphaSingularHermitianForm m hm hr hb hp α ha cv
      (alphaFullFormGraphMap α (by linarith) (pekarProductFormInput h s))
      (alphaFullFormGraphMap α (by linarith) (pekarProductFormInput StrongCoupling.Pekar.centeredMinimizer t))=
      ((α⁻¹:ℝ):ℂ)*(inner ℂ
        (pekarElectronFockEnergyTensor b (pekarElectronEnergyProjection h)
          (numberDomainEmbedding (1/2) (by norm_num) s)) (pekarElectronEnergyFieldMap t)+
        star (inner ℂ (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
          (h.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)))*
        inner ℂ (numberDomainEmbedding (1/2) (by norm_num) s)
          (ordinaryAnnihilationHalfMap (pekarElectronOffDiagonalField StrongCoupling.Pekar.centeredMinimizer) t+
            ordinaryCreationHalfMap (StrongCoupling.Analysis.Sobolev.l2Conjugation (pekarElectronOffDiagonalField StrongCoupling.Pekar.centeredMinimizer)) t)) := by
  have he := unshiftedProduct_excitation_decomposition α ha h s t
  have hQ := pekarSingularHermitian_energy_tensor_pairing α ha (pekarElectronEnergyProjection h) s t
  have hP := pekarSingularHermitian_product_field_pairing α ha StrongCoupling.Pekar.centeredMinimizer s t
  have hsum := congrArg₂ (fun z w : ℂ => z+star (inner ℂ
    (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) (h.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)))*w) hQ hP
  refine (he.trans hsum).trans ?_
  ring

/-- Original product-form pairing split into the actual Q-energy tensor
and original ground coefficient. This identity is used for graph density. -/
theorem pekarSingularHermitian_product_energy_decomposition
    (α : ℝ) (ha : 1 ≤ α) (h : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (s t : PhononNumberFormGraph) :
    weightedFullAlphaSingularHermitianForm m hm hr hb hp α ha cv
      (alphaFullFormGraphMap α (by linarith) (pekarProductFormInput h s))
      (alphaFullFormGraphMap α (by linarith) (pekarProductFormInput StrongCoupling.Pekar.centeredMinimizer t))=
      ((α⁻¹:ℝ):ℂ)*(inner ℂ
        (fullFormElectronEnergyCoordinates b (pekarProductFormInput h s)) (pekarElectronEnergyFieldMap t)+
        inner ℂ ((electronGroundProductLift (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))).adjoint
          (pekarProductFormInput h s).val)
          (ordinaryAnnihilationHalfMap (pekarElectronOffDiagonalField StrongCoupling.Pekar.centeredMinimizer) t+
            ordinaryCreationHalfMap (StrongCoupling.Analysis.Sobolev.l2Conjugation (pekarElectronOffDiagonalField StrongCoupling.Pekar.centeredMinimizer)) t)) := by
  have he := unshiftedProduct_energy_ground_sum α ha h s t
  refine he.trans ?_
  have henergy := congrArg
    (fun V : PekarElectronFockEnergySpace ((Fin 3 ⊕ ℕ) →₀ ℕ) => inner ℂ V (pekarElectronEnergyFieldMap t))
    (fullFormElectronEnergyCoordinates_product b h s)
  have hcoeff : (electronGroundProductLift (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))).adjoint
      (pekarProductFormInput h s).val=
      inner ℂ (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) (h.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) •
        numberDomainEmbedding (1/2) (by norm_num) s :=
    electronGroundProductLift_adjoint_product _ _ _
  let Y := ordinaryAnnihilationHalfMap (pekarElectronOffDiagonalField StrongCoupling.Pekar.centeredMinimizer) t+
    ordinaryCreationHalfMap (StrongCoupling.Analysis.Sobolev.l2Conjugation (pekarElectronOffDiagonalField StrongCoupling.Pekar.centeredMinimizer)) t
  have hground : inner ℂ ((electronGroundProductLift
      (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))).adjoint (pekarProductFormInput h s).val) Y=
      star (inner ℂ (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) (h.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)))*
        inner ℂ (numberDomainEmbedding (1/2) (by norm_num) s) Y := by
    rw [hcoeff]
    exact inner_smul_left _ _ _
  exact congrArg (fun z : ℂ => ((α⁻¹:ℝ):ℂ)*z)
    (congrArg₂ (fun x y : ℂ => x+y) henergy hground).symm

end Spatial.Analysis

end
end
