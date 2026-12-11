import ExcitationLowerBound.Coherent.Measure.CoherentBudgetNumberEnergy
import ExcitationLowerBound.Ground.Comparison.BochnerQuadraticFields
import ExcitationLowerBound.Ground.Displacement.BochnerNumberSupport
import ExcitationLowerBound.Ground.Displacement.FreeFormRadialNumberGraph
import ExcitationLowerBound.Ground.Displacement.PekarTranslationDensityMoment
import ExcitationLowerBound.Ground.Displacement.PhysicalElectronExcitationDecay
import ExcitationLowerBound.Ground.Preparation.PekarBandApproximation
import ExcitationLowerBound.Projection.PekarElectronEnergyFieldMap
import ExcitationLowerBound.Projection.ResidualElectronH1ReconstructionNorm
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Bogoliubov.QuadraticForm
import StrongCoupling.Classical.Hessian.SquareRoot
import StrongCoupling.Classical.Hessian.Trace
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Fourier.SecondQuantizationNaturality
import StrongCoupling.Spatial.Occupation.FiniteModeDiagonalForm

/-!
# Physical Constant Field Products
-/

section

noncomputable section
open MeasureTheory
namespace Spatial.Bosons
variable {X I : Type*} [MeasurableSpace X] (μ : Measure X)

/-- Exact residual-space tail as the original form with the discarded weights. -/
theorem bochnerWeightedFieldEnergy_sub_cutoff (b : HilbertBasis I ℂ OneBoson)
    (t : I → ℝ) (ht : ∀ i, 0 ≤ t i) (hs : Summable t) (s : Finset I)
    (U : Lp PhononNumberFormGraph 2 μ) :
    bochnerWeightedFieldEnergy μ b t U-
      bochnerWeightedFieldEnergy μ b (fieldWeightCutoff t s) U =
      bochnerWeightedFieldEnergy μ b (fieldWeightTail t s) U := by
  rw [bochnerWeightedFieldEnergy_apply,bochnerWeightedFieldEnergy_apply,
    bochnerWeightedFieldEnergy_apply,←integral_sub
      (bochnerWeightedFieldEnergy_integrable μ b t U)
      (bochnerWeightedFieldEnergy_integrable μ b (fieldWeightCutoff t s) U)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    dsimp only
    rw [weightedFieldEnergy_cutoff b t ht hs s,
      weightedFieldEnergy_eq_trunc_add_tail b t ht hs s,add_sub_cancel_left])

/-- source sharp residual tail coefficient: any bound on the discarded
spectrum, in particular its supremum, multiplies only the number energy. -/
theorem bochnerWeightedFieldEnergy_tail_le (b : HilbertBasis I ℂ OneBoson)
    (t : I → ℝ) (ht : ∀ i, 0 ≤ t i) (hs : Summable t) (s : Finset I)
    (c : ℝ) (hc : 0 ≤ c) (htc : ∀ i ∉ s, t i ≤ c)
    (U : Lp PhononNumberFormGraph 2 μ) :
    0 ≤ bochnerWeightedFieldEnergy μ b t U-
      bochnerWeightedFieldEnergy μ b (fieldWeightCutoff t s) U ∧
    bochnerWeightedFieldEnergy μ b t U-
      bochnerWeightedFieldEnergy μ b (fieldWeightCutoff t s) U ≤
      4*c*‖numberHalfMap.compLp U‖^2+
        2*fieldTraceTail t s*‖(numberDomainEmbedding (1/2) (by norm_num)).compLp U‖^2 := by
  rw [bochnerWeightedFieldEnergy_sub_cutoff μ b t ht hs s]
  apply bochnerWeightedFieldEnergy_le_number_trace μ b (fieldWeightTail t s)
    (fieldWeightTail_nonneg t ht s) (fieldWeightTail_summable t ht hs s) c hc
  intro i
  by_cases hi : i ∈ s
  · simpa [fieldWeightTail,Set.indicator,hi] using hc
  · simpa [fieldWeightTail,Set.indicator,hi] using htc i hi

end Spatial.Bosons

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons
variable {I : Type*}

/-- The original constant physical field is the lifted ordinary field on
every number-half graph representative of the same physical state. -/
theorem physicalNumberGraph_field (g : OneBoson)
    (U : (physicalNumberPower (1/2)).domain)
    (G : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hG : (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume G=U.val) :
    (ordinaryFieldHalfMap g).compLp G = generalizedField (constantPhysicalFieldKernel g) U := by
  have he : (fun x => numberDomainEmbedding (1/2) (by norm_num) (G x)) =ᵐ[volume] U.val := by
    have h := (numberDomainEmbedding (1/2) (by norm_num)).coeFn_compLpL G
    rw [hG] at h
    exact h.symm
  have hf := fiberGeneralizedField_ae (fun _ : Spatial.EuclideanSpace3 => g)
    stronglyMeasurable_const ‖g‖ (ae_of_all _ (fun _ => le_rfl)) U G he
  apply Lp.ext
  filter_upwards [(ordinaryFieldHalfMap g).coeFn_compLp G,hf] with x hx hy
  exact hx.trans hy.symm

/-- Literal quadratic-field series on the original full physical number-half
domain, including correlated electron/phonon states and the scalar vacuum. -/
theorem physicalWeightedFieldEnergy_hasSum [Countable I] (b : HilbertBasis I ℂ OneBoson)
    (t : I → ℝ) (ht : ∀ i, 0 ≤ t i) (hs : Summable t)
    (U : (physicalNumberPower (1/2)).domain)
    (G : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hG : (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume G=U.val) :
    HasSum (fun i => t i*‖generalizedField (constantPhysicalFieldKernel (b i)) U‖^2)
      (bochnerWeightedFieldEnergy volume b t G) := by
  have h := bochnerWeightedFieldEnergy_hasSum volume b t ht hs G
  simpa only [physicalNumberGraph_field _ U G hG] using h

/-- The exact mixed series is the original continuous Hermitian graph form,
not an unspecified extension from product vectors. -/
theorem physicalWeightedFieldForm_hasSum [Countable I] (b : HilbertBasis I ℂ OneBoson)
    (t : I → ℝ) (ht : ∀ i, 0 ≤ t i) (hs : Summable t)
    (U V : (physicalNumberPower (1/2)).domain)
    (G H : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hG : (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume G=U.val)
    (hH : (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume H=V.val) :
    HasSum (fun i => (t i:ℂ)*inner ℂ
      (generalizedField (constantPhysicalFieldKernel (b i)) U)
      (generalizedField (constantPhysicalFieldKernel (b i)) V))
      (bochnerWeightedFieldForm volume b t G H) := by
  have h := bochnerWeightedFieldForm_hasSum volume b t ht hs G H
  simpa only [physicalNumberGraph_field _ U G hG,physicalNumberGraph_field _ V H hH] using h

/-- Sharp source number/trace bound with the same original physical Nhalf. -/
theorem physicalWeightedFieldEnergy_le (b : HilbertBasis I ℂ OneBoson)
    (t : I → ℝ) (ht : ∀ i, 0 ≤ t i) (hs : Summable t)
    (c : ℝ) (hc : 0 ≤ c) (htc : ∀ i, t i ≤ c)
    (U : (physicalNumberPower (1/2)).domain)
    (G : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hG : (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume G=U.val) :
    0 ≤ bochnerWeightedFieldEnergy volume b t G ∧
    bochnerWeightedFieldEnergy volume b t G ≤
      4*c*‖physicalNumberPower (1/2) U‖^2+2*(∑' i, t i)*‖U.val‖^2 := by
  have h := bochnerWeightedFieldEnergy_le_number_trace volume b t ht hs c hc htc G
  have hn : numberHalfMap.compLp G=physicalNumberPower (1/2) U :=
    electronNumberGraph_numberHalf_physical G U hG
  have he : (numberDomainEmbedding (1/2) (by norm_num)).compLp G=U.val := hG
  rw [hn,he] at h
  exact h

/-- The original physical field tail has the sharp discarded-spectrum
coefficient, with no extra vacuum constant in its number term. -/
theorem physicalWeightedFieldEnergy_tail_le (b : HilbertBasis I ℂ OneBoson)
    (t : I → ℝ) (ht : ∀ i, 0 ≤ t i) (hs : Summable t) (s : Finset I)
    (c : ℝ) (hc : 0 ≤ c) (htc : ∀ i ∉ s, t i ≤ c)
    (U : (physicalNumberPower (1/2)).domain)
    (G : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hG : (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume G=U.val) :
    0 ≤ bochnerWeightedFieldEnergy volume b t G-
      bochnerWeightedFieldEnergy volume b (fieldWeightCutoff t s) G ∧
    bochnerWeightedFieldEnergy volume b t G-
      bochnerWeightedFieldEnergy volume b (fieldWeightCutoff t s) G ≤
      4*c*‖physicalNumberPower (1/2) U‖^2+2*fieldTraceTail t s*‖U.val‖^2 := by
  have h := bochnerWeightedFieldEnergy_tail_le volume b t ht hs s c hc htc G
  have hn : numberHalfMap.compLp G=physicalNumberPower (1/2) U :=
    electronNumberGraph_numberHalf_physical G U hG
  have he : (numberDomainEmbedding (1/2) (by norm_num)).compLp G=U.val := hG
  rw [hn,he] at h
  exact h

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- Actual ground extraction commutes with the original ordinary field. -/
theorem pekarGroundNumberCoefficient_field (g : OneBoson) (U : FreeFormDomain) :
    ordinaryFieldHalfMap g (pekarGroundNumberCoefficient U)=
      (electronGroundProductLift (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))).adjoint
        (generalizedField (constantPhysicalFieldKernel g) (uniformRootInput U)) := by
  have h := electronGroundProductLift_adjoint_naturality
    (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (ordinaryFieldHalfMap g) (unshiftedNumberGraphFamily U)
  have hf := physicalNumberGraph_field g (uniformRootInput U) (unshiftedNumberGraphFamily U)
    (unshiftedNumberGraphFamily_embedding U)
  have he : (ordinaryFieldHalfMap g).compLpL 2 volume (unshiftedNumberGraphFamily U)=
      generalizedField (constantPhysicalFieldKernel g) (uniformRootInput U) := hf
  have hh := congrArg
    (electronGroundProductLift (R := BosonicFockSpace)
      (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))).adjoint he
  exact Eq.trans h hh

theorem pekarGroundNumberCoefficient_field_norm_le (g : OneBoson) (U : FreeFormDomain) :
    ‖ordinaryFieldHalfMap g (pekarGroundNumberCoefficient U)‖ ≤
      ‖generalizedField (constantPhysicalFieldKernel g) (uniformRootInput U)‖ := by
  rw [pekarGroundNumberCoefficient_field]
  exact electronGroundProductLift_adjoint_norm_le _ StrongCoupling.Pekar.centeredMinimizer_mass _

/-- The three original translation quadratures contract under the actual
electron ground projection, on the whole original joint form domain. -/
theorem pekarGroundNumberCoefficient_translation_le (U : FreeFormDomain) :
    (∑ j : Fin 3, ‖ordinaryFieldHalfMap (pekarComplexTranslationMode j)
      (pekarGroundNumberCoefficient U)‖^2) ≤ pekarTranslationFieldForm (uniformRootInput U) := by
  apply Finset.sum_le_sum
  intro j _
  exact pow_le_pow_left₀ (norm_nonneg _)
    (pekarGroundNumberCoefficient_field_norm_le (pekarComplexTranslationMode j) U) 2

end Spatial.Analysis

end
end

section

noncomputable section
open scoped BigOperators
namespace Spatial.Analysis
open Spatial.Bosons

/-- Full K differs from K-Pi by EXACTLY the original three translation
quadratures, with the original field normalization. -/
theorem pekarResponseFieldEnergy_translation_split (u : PhononNumberFormGraph) :
    weightedFieldEnergy StrongCoupling.Pekar.hessianComplexBasis StrongCoupling.Pekar.responseEigenvalueWeight u=
      (∑ j : Fin 3, ‖ordinaryFieldHalfMap (pekarComplexTranslationMode j) u‖^2)+
        weightedFieldEnergy StrongCoupling.Pekar.hessianComplexBasis StrongCoupling.Bogoliubov.quadraticFieldWeight u := by
  have hf := weightedFieldEnergy_hasSum StrongCoupling.Pekar.hessianComplexBasis StrongCoupling.Pekar.responseEigenvalueWeight
    (fun i => (pekarResponseEigenvalueWeight_pos i).le) StrongCoupling.Pekar.responseEigenvalueWeight_hasSum.summable u
  have h0 := weightedFieldEnergy_hasSum StrongCoupling.Pekar.hessianComplexBasis StrongCoupling.Bogoliubov.quadraticFieldWeight
    StrongCoupling.Bogoliubov.quadraticFieldWeight_nonneg StrongCoupling.Bogoliubov.quadraticFieldWeight_summable u
  have hi := hf.summable.comp_injective Sum.inr_injective
  have hfs := (hasSum_fintype (fun j : Fin 3 =>
    StrongCoupling.Pekar.responseEigenvalueWeight (Sum.inl j)*‖ordinaryFieldHalfMap (StrongCoupling.Pekar.hessianComplexBasis (Sum.inl j)) u‖^2)).summable.tsum_sum (f := fun i => StrongCoupling.Pekar.responseEigenvalueWeight i*‖ordinaryFieldHalfMap (StrongCoupling.Pekar.hessianComplexBasis i) u‖^2) hi
  have hzs := (hasSum_fintype (fun j : Fin 3 =>
    StrongCoupling.Bogoliubov.quadraticFieldWeight (Sum.inl j)*‖ordinaryFieldHalfMap (StrongCoupling.Pekar.hessianComplexBasis (Sum.inl j)) u‖^2)).summable.tsum_sum (f := fun i => StrongCoupling.Bogoliubov.quadraticFieldWeight i*‖ordinaryFieldHalfMap (StrongCoupling.Pekar.hessianComplexBasis i) u‖^2) hi
  rw [← hf.tsum_eq, ← h0.tsum_eq]
  rw [hfs,hzs]
  simp only [StrongCoupling.Pekar.responseEigenvalueWeight,StrongCoupling.Bogoliubov.quadraticFieldWeight,Sum.elim_inl,Sum.elim_inr,
    zero_mul,Finset.sum_const_zero,zero_add,one_mul,tsum_fintype,StrongCoupling.Pekar.hessianComplexBasis_apply,
    StrongCoupling.Pekar.hessianComplexFamily,StrongCoupling.Pekar.hessianRealFamily,pekarComplexTranslationMode]

/-- Source add/subtract Pi step on the same original number graph. -/
theorem pekarFullQuadraticEnergy_translation_split (u : PhononNumberFormGraph) :
    numberQuadraticEnergy StrongCoupling.Pekar.hessianComplexBasis StrongCoupling.Pekar.responseEigenvalueWeight u=
      pekarQuadraticEnergy u-(1/4:ℝ)*
        ∑ j : Fin 3, ‖ordinaryFieldHalfMap (pekarComplexTranslationMode j) u‖^2 := by
  unfold pekarQuadraticEnergy numberQuadraticEnergy
  rw [pekarResponseFieldEnergy_translation_split]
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
local notation "A" => configurationWeightedTranslatedAnnihilation unitConfigurationWeight
  unitConfigurationWeight_measurable (r := 1) (by norm_num)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation
local notation "V" => weightedFullAnnihilationForm unitConfigurationWeight
  unitConfigurationWeight_measurable (r := 1) (by norm_num)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation

/-- Actual product number-graph slices, on the existing original full form input. -/
lemma unshiftedNumberGraphFamily_product_ae (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (t : PhononNumberFormGraph) :
    unshiftedNumberGraphFamily (pekarProductFormInput ψ t) =ᵐ[volume]
      (fun x => ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x • t) := by
  unfold unshiftedNumberGraphFamily
  rw [pekarProductFormInput_numberMap]
  exact numberGraphProductInput_fiber_ae (ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) t

/-- Mixed original full-space finite-smearing pairing, with distinct actual
H1 electron factors, before the ultraviolet limit. -/
theorem pekarMixedProductFormInput_field_pairing (h ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1)
    (s t : PhononNumberFormGraph) (g : OneBoson) :
    V g (pekarProductFormInput h s) (pekarProductFormInput ψ t)=
      ∫ x, (star (h.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x)*ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x)*
        inner ℂ (numberDomainEmbedding (1/2) (by norm_num) s)
          (ordinaryAnnihilationHalfMap (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) t) := by
  rw [weightedFullAnnihilationForm_apply,pekarProductFormInput_numberMap,
    ←freeFormNumberMap_ambient,pekarProductFormInput_numberMap,
    configurationWeightedTranslatedAnnihilation_product_pairing]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    dsimp only
    rw [unitConfigurationAnnihilationHalfMap_apply]
    rfl)

/-- The literal mixed integrand is integrable, as follows from its actual
original L2 field pairing. It is not assigned a default integral. -/
theorem pekarMixedProductFormInput_field_integrable (h ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1)
    (s t : PhononNumberFormGraph) (g : OneBoson) :
    Integrable (fun x => (star (h.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x)*ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x)*
      inner ℂ (numberDomainEmbedding (1/2) (by norm_num) s)
        (ordinaryAnnihilationHalfMap (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) t)) volume := by
  let U := pekarProductFormInput h s
  let W := pekarProductFormInput ψ t
  have hi := L2.integrable_inner (𝕜 := ℂ) U.val (A g (freeFormNumberMap W))
  apply hi.congr
  filter_upwards [residualElectronBasisLift_ae (numberDomainEmbedding (1/2) (by norm_num) s)
    (h.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)),unitTranslatedAnnihilation_original_ae g W,
    unshiftedNumberGraphFamily_product_ae ψ t] with x hh hA hW
  change U.val x=h.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x • numberDomainEmbedding (1/2) (by norm_num) s at hh
  rw [hh,hA,hW,map_smul,inner_smul_left,inner_smul_right]
  simp only [starRingEnd_apply]
  ring

end Spatial.Analysis

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace Spatial.Bosons

/-- The original creator and annihilator are formal adjoints on the WHOLE
original number form graph, with the original root-domain witnesses. -/
theorem ordinaryCreationHalfMap_annihilation_pairing
    (f : OneBoson) (v u : PhononNumberFormGraph) :
    inner ℂ (ordinaryCreationHalfMap f v) (numberDomainEmbedding (1/2) (by norm_num) u)=
      inner ℂ (numberDomainEmbedding (1/2) (by norm_num) v) (ordinaryAnnihilationHalfMap f u) :=
  creation_annihilation_pairing
    (sectorCreation ordinarySectorKernel (ordinaryKernel f))
    (sectorAnnihilation ordinarySectorKernel (ordinaryKernel f))
    (sectorCreation_pairing ordinarySectorKernel (ordinaryKernel f))
    (ordinaryCreationRootInput f (numberHalfWeightedInput v))
    (ordinaryAnnihilationRootInput f (numberHalfWeightedInput u))

end Spatial.Bosons

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- The original regular annihilation on the actual original form graph. -/
def physicalConstantAnnihilationMap (f : OneBoson) : FreeFormDomain →L[ℂ] ElectronPhononSpace :=
  ((ordinaryAnnihilationHalfMap f).compLpL 2 volume).comp unshiftedNumberGraphFamilyCLM

/-- The original regular creator on that same graph. -/
def physicalConstantCreationMap (f : OneBoson) : FreeFormDomain →L[ℂ] ElectronPhononSpace :=
  ((ordinaryCreationHalfMap f).compLpL 2 volume).comp unshiftedNumberGraphFamilyCLM

lemma unshiftedNumberGraphFamily_product_map (L : PhononNumberFormGraph →L[ℂ] BosonicFockSpace)
    (h : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (s : PhononNumberFormGraph) :
    L.compLpL 2 volume (unshiftedNumberGraphFamily (pekarProductFormInput h s))=
      electronGroundProductLift (h.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) (L s) := by
  apply Lp.ext
  filter_upwards [L.coeFn_compLpL (unshiftedNumberGraphFamily (pekarProductFormInput h s)),
    unshiftedNumberGraphFamily_product_ae h s,
    residualElectronBasisLift_ae (L s) (h.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))] with x hL hs hp
  change L.compLpL 2 volume (unshiftedNumberGraphFamily (pekarProductFormInput h s)) x=
    residualElectronBasisLift (L s) (h.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) x
  rw [hL,hs,hp,map_smul]

lemma physicalConstantAnnihilationMap_product (f : OneBoson) (h : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (s : PhononNumberFormGraph) :
    physicalConstantAnnihilationMap f (pekarProductFormInput h s)=
      electronGroundProductLift (h.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) (ordinaryAnnihilationHalfMap f s) :=
  unshiftedNumberGraphFamily_product_map (ordinaryAnnihilationHalfMap f) h s

lemma physicalConstantCreationMap_product (f : OneBoson) (h : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (s : PhononNumberFormGraph) :
    physicalConstantCreationMap f (pekarProductFormInput h s)=
      electronGroundProductLift (h.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) (ordinaryCreationHalfMap f s) :=
  unshiftedNumberGraphFamily_product_map (ordinaryCreationHalfMap f) h s

/-- Original creator/annihilator adjoint identity on the WHOLE original
joint graph, proved through its same actual number-graph slices. -/
theorem physicalConstantCreation_annihilation_pairing (f : OneBoson) (U V : FreeFormDomain) :
    inner ℂ (physicalConstantCreationMap f U) V.val=inner ℂ U.val (physicalConstantAnnihilationMap f V) := by
  change inner ℂ ((ordinaryCreationHalfMap f).compLpL 2 volume (unshiftedNumberGraphFamily U)) V.val=
    inner ℂ U.val ((ordinaryAnnihilationHalfMap f).compLpL 2 volume (unshiftedNumberGraphFamily V))
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(ordinaryCreationHalfMap f).coeFn_compLpL (unshiftedNumberGraphFamily U),
    (ordinaryAnnihilationHalfMap f).coeFn_compLpL (unshiftedNumberGraphFamily V),
    unshiftedNumberGraphFamily_embedding_ae U,unshiftedNumberGraphFamily_embedding_ae V] with x hC hA hU hV
  rw [hC,hA,←hU,←hV]
  exact ordinaryCreationHalfMap_annihilation_pairing f (unshiftedNumberGraphFamily U x) (unshiftedNumberGraphFamily V x)

/-- Exact regular annihilation pairing on normalized original Pekar products. -/
lemma physicalConstantAnnihilationMap_ground_pairing (f : OneBoson) (s t : PhononNumberFormGraph) :
    inner ℂ (pekarProductFormInput StrongCoupling.Pekar.centeredMinimizer s).val
      (physicalConstantAnnihilationMap f (pekarProductFormInput StrongCoupling.Pekar.centeredMinimizer t))=
      inner ℂ (numberDomainEmbedding (1/2) (by norm_num) s) (ordinaryAnnihilationHalfMap f t) := by
  rw [physicalConstantAnnihilationMap_product]
  exact electronGroundProductLift_inner _ StrongCoupling.Pekar.centeredMinimizer_mass _ _

end Spatial.Analysis

end
end
