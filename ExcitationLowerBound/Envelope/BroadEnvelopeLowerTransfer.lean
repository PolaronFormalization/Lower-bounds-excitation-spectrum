import ExcitationLowerBound.Electron.Localization.PhysicalFullSpaceLocalization
import ExcitationLowerBound.Envelope.ConfigurationFullFieldSlices
import ExcitationLowerBound.Envelope.ProductFirstPullback
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Energy.ConfigurationWeightedFieldTranslations
import StrongCoupling.Spatial.Energy.EnergyWindowBounds
import StrongCoupling.Spatial.Energy.HermitianCutoffForms
import StrongCoupling.Spatial.Energy.WeightedFullSpaceSingularLimit

/-!
# Broad Envelope Lower Transfer
-/

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}

/-- The actual original Bochner number family of the simultaneous translate. -/
theorem unshiftedNumberGraphFamily_fullTranslation_ae (B : HilbertBasis J ℂ OneBoson)
    (a : Spatial.EuclideanSpace3) (u : FreeFormDomain) :
    unshiftedNumberGraphFamily (fullSpaceTranslationFormInput B a u) =ᵐ[volume]
      fun x => secondQuantizationNumberGraph B (oneBosonTranslation a) (unshiftedNumberGraphFamily u (x-a)) := by
  have hp := (measurePreserving_sub_right (volume : Measure Spatial.EuclideanSpace3) a).quasiMeasurePreserving.ae
    (unshiftedNumberGraphFamily_embedding_ae u)
  filter_upwards [unshiftedNumberGraphFamily_embedding_ae (fullSpaceTranslationFormInput B a u),hp,
    fullSpaceTranslationMap_ae B a u.val] with x hv hu ht
  apply Subtype.ext
  have he : numberDomainEmbedding (1/2) (by norm_num)
      (unshiftedNumberGraphFamily (fullSpaceTranslationFormInput B a u) x)=
      numberDomainEmbedding (1/2) (by norm_num)
        (secondQuantizationNumberGraph B (oneBosonTranslation a) (unshiftedNumberGraphFamily u (x-a))) := by
    calc
      _ = (fullSpaceTranslationFormInput B a u).val x := hv
      _ = fockTranslation B a (u.val (x-a)) := ht
      _ = fockTranslation B a (numberDomainEmbedding (1/2) (by norm_num) (unshiftedNumberGraphFamily u (x-a))) :=
        congrArg _ hu.symm
      _ = _ := (secondQuantizationNumberGraph_embedding B (oneBosonTranslation a) _).symm
  rw [numberDomainEmbedding_apply,numberDomainEmbedding_apply] at he
  change (unshiftedNumberGraphFamily (fullSpaceTranslationFormInput B a u) x).val=
    (secondQuantizationNumberGraph B (oneBosonTranslation a) (unshiftedNumberGraphFamily u (x-a))).val at he
  exact he

/-- Native rough weighted annihilation covariance on the complete original
number graph, with no finite-cutoff state hypothesis. -/
theorem configurationWeightedAnnihilationHalfMap_translation
    (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
    (r : ℝ) (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
      m n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m n K)
    (B : HilbertBasis J ℂ OneBoson)
    (hinv : ∀ n a K, m n (configurationShift (n+1) a K)=m n K)
    (a : Spatial.EuclideanSpace3) (g : OneBoson) (u : PhononNumberFormGraph) :
    configurationWeightedAnnihilationHalfMap m hm hr hb hp (oneBosonTranslation a g)
      (secondQuantizationNumberGraph B (oneBosonTranslation a) u)=
      fockTranslation B a (configurationWeightedAnnihilationHalfMap m hm hr hb hp g u) := by
  let A := configurationWeightedAnnihilation m hm hb hp g
  have h := A.mem_graph ⟨(numberHalfWeightedInput u).val,
    configurationWeightedAnnihilation_mem m hm hr hb hp g (numberHalfWeightedInput u)⟩
  change (numberDomainEmbedding (1/2) (by norm_num) u,
    configurationWeightedAnnihilationHalfMap m hm hr hb hp g u) ∈ A.graph at h
  have ht := configurationWeightedAnnihilation_translation_graph m hm hb hp B hinv a g _ _ h
  let v := secondQuantizationNumberGraph B (oneBosonTranslation a) u
  let Ag := configurationWeightedAnnihilation m hm hb hp (oneBosonTranslation a g)
  have hv := Ag.mem_graph ⟨(numberHalfWeightedInput v).val,
    configurationWeightedAnnihilation_mem m hm hr hb hp (oneBosonTranslation a g) (numberHalfWeightedInput v)⟩
  change (numberDomainEmbedding (1/2) (by norm_num) v,
    configurationWeightedAnnihilationHalfMap m hm hr hb hp (oneBosonTranslation a g) v) ∈ Ag.graph at hv
  exact Ag.mem_graph_snd_inj hv ht (secondQuantizationNumberGraph_embedding B (oneBosonTranslation a) u)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}

/-- The existing original number-half graph of an original common fiber input. -/
def jointMomentumNumberHalfGraphInput (b : HilbertBasis J ℂ OneBoson)
    (u : (jointMomentumNumber b).domain) : PhononNumberFormGraph :=
  numberHalfGraphInput ⟨u.val,((jointMomentumNumber_domain b u.val).mp u.property).2⟩

@[simp] theorem jointMomentumNumberHalfGraphInput_embedding (b : HilbertBasis J ℂ OneBoson)
    (u : (jointMomentumNumber b).domain) :
    numberDomainEmbedding (1/2) (by norm_num) (jointMomentumNumberHalfGraphInput b u)=u.val :=
  numberHalfGraphInput_embedding _

/-- Exact native number-graph slices of the same actual full-domain envelope. -/
theorem broadEnvelopeFormInput_numberFamily (b : HilbertBasis J ℂ OneBoson)
    (R : ℝ) (hR : 0 < R) (u : (jointMomentumNumber b).domain) :
    unshiftedNumberGraphFamily (broadEnvelopeFormInput b R hR u) =ᵐ[volume]
      fun x => StrongCoupling.Analysis.Sobolev.Test.toLp 2 (broadEnvelopeTest R hR) x •
        secondQuantizationNumberGraph b (oneBosonTranslation x) (jointMomentumNumberHalfGraphInput b u) := by
  filter_upwards [unshiftedNumberGraphFamily_embedding_ae (broadEnvelopeFormInput b R hR u),
    broadEnvelopeVector_ae b (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (broadEnvelopeTest R hR)) u.val] with x hx ht
  apply Subtype.ext
  have he : numberDomainEmbedding (1/2) (by norm_num)
      (unshiftedNumberGraphFamily (broadEnvelopeFormInput b R hR u) x)=
      numberDomainEmbedding (1/2) (by norm_num)
        (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (broadEnvelopeTest R hR) x •
          secondQuantizationNumberGraph b (oneBosonTranslation x) (jointMomentumNumberHalfGraphInput b u)) := by
    calc
      _ = (broadEnvelopeFormInput b R hR u).val x := hx
      _ = StrongCoupling.Analysis.Sobolev.Test.toLp 2 (broadEnvelopeTest R hR) x • fockTranslation b x u.val := ht
      _ = _ := by
        rw [map_smul,secondQuantizationNumberGraph_embedding,jointMomentumNumberHalfGraphInput_embedding]
        rfl
  rw [numberDomainEmbedding_apply,numberDomainEmbedding_apply] at he
  exact he

local notation "A" => configurationWeightedAnnihilationHalfMap unitConfigurationWeight
  unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation
local notation "Af" => configurationWeightedTranslatedAnnihilation unitConfigurationWeight
  unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation
local notation "q" => weightedFullAnnihilationForm unitConfigurationWeight
  unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation

/-- Literal covariance of the original finite-smearing annihilation output.
The electron-dependent kernel g(Y-x) becomes the original fiber kernel g. -/
theorem broadEnvelopeFormInput_annihilation (b : HilbertBasis J ℂ OneBoson)
    (R : ℝ) (hR : 0 < R) (u : (jointMomentumNumber b).domain) (g : OneBoson) :
    Af g (freeFormNumberMap (broadEnvelopeFormInput b R hR u))=
      broadEnvelopeVector b (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (broadEnvelopeTest R hR))
        (A g (jointMomentumNumberHalfGraphInput b u)) := by
  apply Lp.ext
  filter_upwards [configurationWeightedTranslatedAnnihilation_ae unitConfigurationWeight
      unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
      unitConfigurationWeight_bound unitConfigurationWeight_permutation g
      (freeFormNumberMap (broadEnvelopeFormInput b R hR u)),
    broadEnvelopeFormInput_numberFamily b R hR u,
    broadEnvelopeVector_ae b (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (broadEnvelopeTest R hR))
      (A g (jointMomentumNumberHalfGraphInput b u))] with x ha hn he
  change Af g (freeFormNumberMap (broadEnvelopeFormInput b R hR u)) x=
    A (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) (unshiftedNumberGraphFamily (broadEnvelopeFormInput b R hR u) x) at ha
  rw [ha,hn,map_smul,he]
  dsimp only [broadEnvelopeRepresentative]
  change StrongCoupling.Analysis.Sobolev.Test.toLp 2 (broadEnvelopeTest R hR) x •
      A (oneBosonTranslation x g)
        (secondQuantizationNumberGraph b (oneBosonTranslation x) (jointMomentumNumberHalfGraphInput b u)) = _
  rw [configurationWeightedAnnihilationHalfMap_translation unitConfigurationWeight
    unitConfigurationWeight_measurable 1 (by norm_num) unitConfigurationWeight_bound
    unitConfigurationWeight_permutation b (fun _ _ _ => rfl)]

/-- Exact original cutoff interaction pairing on every original fiber form
input. Compact profile normalization is proved, never assumed. -/
theorem broadEnvelopeFormInput_annihilation_pairing (b : HilbertBasis J ℂ OneBoson)
    (R : ℝ) (hR : 0 < R) (u : (jointMomentumNumber b).domain) (g : OneBoson) :
    q g (broadEnvelopeFormInput b R hR u) (broadEnvelopeFormInput b R hR u)=
      ⟪u.val,A g (jointMomentumNumberHalfGraphInput b u)⟫_ℂ := by
  rw [weightedFullAnnihilationForm_apply,freeFormDomainInclusion_apply,broadEnvelopeFormInput_annihilation]
  change ⟪broadEnvelopeVector b (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (broadEnvelopeTest R hR)) u.val,
    broadEnvelopeVector b (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (broadEnvelopeTest R hR))
      (A g (jointMomentumNumberHalfGraphInput b u))⟫_ℂ=_
  rw [broadEnvelopeVector_inner,inner_self_eq_norm_sq_to_K,broadEnvelopeTest_norm]
  norm_num

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem alphaFullToFreeForm_graphMap (α : ℝ) (hα : 1 ≤ α) (u : FreeFormDomain) :
    alphaFullToFreeForm α hα (alphaFullFormGraphMap α (by linarith) u)=u :=
  (alphaFullFormGraphEquiv α (by linarith)).symm_apply_apply u

theorem weightedFullAlphaAnnihilationForm_original_input
    (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
    (r : ℝ) (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
      m n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m n K)
    (α : ℝ) (hα : 1 ≤ α) (g : OneBoson) (u v : FreeFormDomain) :
    weightedFullAlphaAnnihilationForm m hm hr hb hp α hα g
      (alphaFullFormGraphMap α (by linarith) u) (alphaFullFormGraphMap α (by linarith) v)=
      ((α⁻¹:ℝ):ℂ)*weightedFullAnnihilationForm m hm hr hb hp g u v := by
  rw [weightedFullAlphaAnnihilationForm_transport,alphaFullToFreeForm_graphMap,alphaFullToFreeForm_graphMap]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators

theorem weightedFullAlphaAnnihilationForm_diagonal_nat_tendsto
    (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
    (r : ℝ) (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
      m n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m n K)
    (α : ℝ) (hα : 1 ≤ α) (c : ℝ) (u : AlphaFullFormDomain α) :
    Tendsto (fun n => weightedFullAlphaAnnihilationForm m hm hr hb hp α hα
      (physicalInverseNormCutoffSmearing c (positiveNatCutoff n).val (positiveNatCutoff n).property) u u) atTop
      (𝓝 (weightedFullAlphaSingularAnnihilationForm m hm hr hb hp α hα c u u)) := by
  let Qlim := weightedFullAlphaSingularAnnihilationOperator m hm hr hb hp α hα c
  have hc : Continuous (fun A : AlphaFullFormDomain α →L[ℂ] AlphaFullFormDomain α => ⟪u,A u⟫_ℂ) :=
    continuous_const.inner (𝕜 := ℂ) (ContinuousLinearMap.apply ℂ (AlphaFullFormDomain α) u).continuous
  exact (hc.tendsto Qlim).comp (weightedFullAlphaSingularAnnihilationOperator_nat_tendsto m hm hr hb hp α hα c)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators SpatialInteraction.GrossTransform
variable {J : Type*}
local notation "m" => unitConfigurationWeight
local notation "hm" => unitConfigurationWeight_measurable
local notation "hb" => unitConfigurationWeight_bound
local notation "hp" => unitConfigurationWeight_permutation
local notation "hr" => (by norm_num : (0:ℝ) ≤ 1)

lemma broadEnvelope_alphaFiberNumberMap (b : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (ha : 1 ≤ α) (u : (jointMomentumNumber b).domain) :
    alphaFiberNumberMap b α ha (fiberPhysicalGraphLift b α ha u)=jointMomentumNumberHalfGraphInput b u := by
  apply Subtype.ext
  have he : numberDomainEmbedding (1/2) (by norm_num)
      (alphaFiberNumberMap b α ha (fiberPhysicalGraphLift b α ha u))=
      numberDomainEmbedding (1/2) (by norm_num) (jointMomentumNumberHalfGraphInput b u) := by
    rw [alphaFiberNumberMap_ambient,fiberPhysicalGraphLift_ambient,jointMomentumNumberHalfGraphInput_embedding]
  rw [numberDomainEmbedding_apply,numberDomainEmbedding_apply] at he
  exact he

/-- Equality of the original alpha-scaled finite-smearing interactions. -/
theorem broadEnvelopeFormInput_alphaAnnihilation (b : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (ha : 1 ≤ α) (R : ℝ) (hR : 0 < R)
    (u : (jointMomentumNumber b).domain) (g : OneBoson) :
    weightedFullAlphaAnnihilationForm m hm hr hb hp α ha g
      (alphaFullFormGraphMap α (by linarith) (broadEnvelopeFormInput b R hR u))
      (alphaFullFormGraphMap α (by linarith) (broadEnvelopeFormInput b R hR u))=
    weightedFiberAnnihilationForm m hm hr hb hp b α ha g
      (fiberPhysicalGraphLift b α ha u) (fiberPhysicalGraphLift b α ha u) := by
  rw [weightedFullAlphaAnnihilationForm_original_input,broadEnvelopeFormInput_annihilation_pairing,
    weightedFiberAnnihilationForm_apply,fiberPhysicalGraphLift_ambient,broadEnvelope_alphaFiberNumberMap]

/-- The proved original uniform ultraviolet limits pass the envelope identity
to the physical singular interaction, on the original complete domains. -/
theorem broadEnvelopeFormInput_singularAnnihilation (b : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (ha : 1 ≤ α) (R : ℝ) (hR : 0 < R)
    (u : (jointMomentumNumber b).domain) (c : ℝ) :
    weightedFullAlphaSingularAnnihilationForm m hm hr hb hp α ha c
      (alphaFullFormGraphMap α (by linarith) (broadEnvelopeFormInput b R hR u))
      (alphaFullFormGraphMap α (by linarith) (broadEnvelopeFormInput b R hR u))=
    weightedFiberSingularAnnihilationForm m hm hr hb hp b unitConfigurationWeight_covariance α ha c
      (fiberPhysicalGraphLift b α ha u) (fiberPhysicalGraphLift b α ha u) := by
  have hfull := weightedFullAlphaAnnihilationForm_diagonal_nat_tendsto m hm 1 hr hb hp α ha c
    (alphaFullFormGraphMap α (by linarith) (broadEnvelopeFormInput b R hR u))
  have hfiber := (weightedFiberSingularAnnihilationForm_apply_tendsto m hm hr hb hp b
    unitConfigurationWeight_covariance α ha c (fiberPhysicalGraphLift b α ha u)
      (fiberPhysicalGraphLift b α ha u)).comp positiveNatCutoff_tendsto
  have he (n : ℕ) : weightedFullAlphaAnnihilationForm m hm hr hb hp α ha
      (physicalInverseNormCutoffSmearing c (positiveNatCutoff n).val (positiveNatCutoff n).property)
      (alphaFullFormGraphMap α (by linarith) (broadEnvelopeFormInput b R hR u))
      (alphaFullFormGraphMap α (by linarith) (broadEnvelopeFormInput b R hR u))=
    weightedFiberCutoffForm m hm hr hb hp b α ha c (positiveNatCutoff n)
      (fiberPhysicalGraphLift b α ha u) (fiberPhysicalGraphLift b α ha u) :=
    broadEnvelopeFormInput_alphaAnnihilation b α ha R hR u _
  exact tendsto_nhds_unique (hfull.congr' (Eventually.of_forall he)) hfiber

/-- Exact kinetic plus original alpha⁻²-number energy of the envelope. -/
theorem broadEnvelopeFormInput_freeEnergy (b : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (ha : 1 ≤ α) (R : ℝ) (hR : 0 < R) (u : (jointMomentumNumber b).domain) :
    ‖graphAction (alphaFullFormOperator α) (alphaFullFormOperator_closed α)
      (alphaFullFormGraphMap α (by linarith) (broadEnvelopeFormInput b R hR u))‖^2=
      ‖graphAction (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α)
        (fiberPhysicalGraphLift b α ha u)‖^2+
      R⁻¹^2*(∑ j : Fin 3, ‖StrongCoupling.Analysis.Sobolev.Test.toLp 2
        (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j electronLocalizationTest)‖^2)*‖u.val‖^2 := by
  let z := broadEnvelopeFormInput b R hR u
  have hf := alphaFullGraphAction_norm_sq α ha z
  have hz := freeForm_norm_identity z
  dsimp only at hz
  rw [← uniformRootInput_action z] at hz
  have hk := broadEnvelopeFormInput_kinetic b R hR u
  have hn := broadEnvelopeFormInput_number b R hR u
  have hb' := alphaMomentumNumberGraph_norm_sq b α (by linarith) u
  have he : graphLift (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α)
      (alphaMomentumNumberInput b α (by linarith) u)=fiberPhysicalGraphLift b α ha u := rfl
  rw [he] at hb'
  have hg := graphDomain_norm_sq (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α)
    (fiberPhysicalGraphLift b α ha u)
  change ‖fiberPhysicalGraphLift b α ha u‖^2=
    ‖alphaFiberAmbient b α (fiberPhysicalGraphLift b α ha u)‖^2+
    ‖graphAction (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α)
      (fiberPhysicalGraphLift b α ha u)‖^2 at hg
  rw [fiberPhysicalGraphLift_ambient] at hg
  change ‖z‖^2=‖z.val‖^2+
    ‖freeMomentumModulus (freeFormMomentumModulusInput z)‖^2+
    ‖physicalNumberPower (1/2) (uniformRootInput z)‖^2 at hz
  change ‖physicalNumberPower (1/2) (uniformRootInput z)‖=‖jointMomentumNumber b u (.inr ())‖ at hn
  rw [hn] at hf hz
  nlinarith only [hf,hz,hk,hb',hg]

/-- source broad-envelope identity on all original fiber form inputs and the
original singular physical Hamiltonians, with the exact R⁻² kinetic error. -/
theorem broadEnvelope_physicalEnergy (b : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (ha : 1 ≤ α) (R : ℝ) (hR : 0 < R) (u : (jointMomentumNumber b).domain) :
    (fullSpacePhysicalForm α ha (show freeFormOperator.domain from broadEnvelopeFormInput b R hR u)
      (show freeFormOperator.domain from broadEnvelopeFormInput b R hR u)).re=
      (zeroMomentumPhysicalForm b α ha u u).re+
      R⁻¹^2*(∑ j : Fin 3, ‖StrongCoupling.Analysis.Sobolev.Test.toLp 2
        (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j electronLocalizationTest)‖^2)*‖u.val‖^2 := by
  have hfull := weightedFullAlphaHamiltonianForm_negative_coupling m hm hr hb hp α ha
    (dilationAmplitude (2*Real.pi))
    (alphaFullFormGraphMap α (by linarith) (broadEnvelopeFormInput b R hR u))
  have hfiber := weightedFiberHamiltonianForm_negative_coupling m hm hr hb hp b
    unitConfigurationWeight_covariance α ha (dilationAmplitude (2*Real.pi)) (fiberPhysicalGraphLift b α ha u)
  change (fullSpacePhysicalForm α ha (show freeFormOperator.domain from broadEnvelopeFormInput b R hR u)
    (show freeFormOperator.domain from broadEnvelopeFormInput b R hR u)).re=_ at hfull
  change (zeroMomentumPhysicalForm b α ha u u).re=_ at hfiber
  rw [hfull,hfiber,broadEnvelopeFormInput_freeEnergy b α ha R hR u,
    broadEnvelopeFormInput_singularAnnihilation b α ha R hR u (dilationAmplitude (2*Real.pi))]
  ring

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}

/-- The FIXED actual source profile's gradient norm squared. -/
def broadEnvelopeKineticConstant : ℝ := ∑ j : Fin 3, ‖StrongCoupling.Analysis.Sobolev.Test.toLp 2
  (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j electronLocalizationTest)‖^2

lemma broadEnvelopeKineticConstant_nonneg : 0 ≤ broadEnvelopeKineticConstant :=
  Finset.sum_nonneg (fun j _ => sq_nonneg _)

/-- Actual original energy-cap transport, separated from asymptotic state
classes to keep physical-form elaboration within the unchanged default limits. -/
theorem broadEnvelopeFormInput_energy_cap (b : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (ha : 1 ≤ α) (R : ℝ) (hR : 0 < R) (ε : ℝ)
    (u : (jointMomentumNumber b).domain) (hu : ‖u.val‖=1)
    (he : (zeroMomentumPhysicalForm b α ha u u).re ≤ StrongCoupling.Pekar.massEnergy 1+ε) :
    (fullSpacePhysicalForm α ha (show freeFormOperator.domain from broadEnvelopeFormInput b R hR u)
      (show freeFormOperator.domain from broadEnvelopeFormInput b R hR u)).re ≤
      StrongCoupling.Pekar.massEnergy 1+(ε+R⁻¹^2*broadEnvelopeKineticConstant) := by
  have hid := broadEnvelope_physicalEnergy b α ha R hR u
  rw [hu,one_pow,mul_one] at hid
  have hstep : (zeroMomentumPhysicalForm b α ha u u).re+R⁻¹^2*broadEnvelopeKineticConstant ≤
      (StrongCoupling.Pekar.massEnergy 1+ε)+R⁻¹^2*broadEnvelopeKineticConstant := add_le_add he le_rfl
  calc
    _ = (zeroMomentumPhysicalForm b α ha u u).re+R⁻¹^2*broadEnvelopeKineticConstant := hid
    _ ≤ (StrongCoupling.Pekar.massEnergy 1+ε)+R⁻¹^2*broadEnvelopeKineticConstant := hstep
    _ = _ := by ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}

/-- Scalar broad-envelope error limit, isolated from the physical form types. -/
private lemma tendsto_const_add_inverse_nat_square (E K : ℝ) :
    Tendsto (fun n : ℕ => E+(n+1:ℝ)⁻¹^2*K) atTop (𝓝 E) := by
  have h := (tendsto_const_nhds (x := E)).add
    (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).mul_const K)
  simpa only [one_div,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,add_zero] using h

/-- source one-way transfer of ANY full-space form lower bound, obtained
by the actual broad-envelope limit. No band-minimization premise is used. -/
theorem broadEnvelope_lower_bound_transfer (b : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (ha : 1 ≤ α) (B : ℝ)
    (hB : ∀ U : FreeFormDomain, B*‖U.val‖^2 ≤
      (fullSpacePhysicalForm α ha (show freeFormOperator.domain from U)
        (show freeFormOperator.domain from U)).re)
    (u : (jointMomentumNumber b).domain) :
    B*‖u.val‖^2 ≤ (zeroMomentumPhysicalForm b α ha u u).re := by
  let D := ∑ j : Fin 3, ‖StrongCoupling.Analysis.Sobolev.Test.toLp 2
    (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j electronLocalizationTest)‖^2
  have hlim : Tendsto (fun n : ℕ => (zeroMomentumPhysicalForm b α ha u u).re+
      (n+1:ℝ)⁻¹^2*D*‖u.val‖^2) atTop (𝓝 (zeroMomentumPhysicalForm b α ha u u).re) := by
    simpa only [mul_assoc] using tendsto_const_add_inverse_nat_square
      (zeroMomentumPhysicalForm b α ha u u).re (D*‖u.val‖^2)
  apply ge_of_tendsto hlim
  apply Eventually.of_forall
  intro n
  have hR : 0 < (n+1:ℝ) := by positivity
  have h := hB (broadEnvelopeFormInput b (n+1) hR u)
  rw [broadEnvelopeFormInput_norm,broadEnvelope_physicalEnergy] at h
  exact h

end Spatial.Analysis

end
end
