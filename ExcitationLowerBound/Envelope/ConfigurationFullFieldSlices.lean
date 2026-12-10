import ExcitationLowerBound.Center.Measure.BochnerDiagonalGraphs
import ExcitationLowerBound.Center.Measure.CenterResponseCovariance
import ExcitationLowerBound.Coherent.Measure.PhysicalElectronSobolevGraph
import ExcitationLowerBound.Electron.Localization.FullSpaceFourierDomains
import ExcitationLowerBound.Envelope.CoordinateMultiplierModulus
import ExcitationLowerBound.Envelope.ProductFirstPullback
import ExcitationLowerBound.Tube.Partition.ConfigurationFiberNumberInputs
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Spatial.Energy.ConfigurationCutoffs
import StrongCoupling.Spatial.Energy.HermitianCutoffForms
import StrongCoupling.Spatial.Energy.WeightedFullSpaceFormGraph
import StrongCoupling.Spatial.Fock.SmoothProductCore

/-!
# Configuration Full Field Slices
-/

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}

/-- The original full-space simultaneous translation: x-a and every Y_i-a. -/
def fullSpaceTranslationMap (B : HilbertBasis J ℂ OneBoson) (a : Spatial.EuclideanSpace3) :
    ElectronPhononSpace →L[ℂ] ElectronPhononSpace :=
  (translation a).toContinuousLinearMap.comp
    (amplify volume (fockTranslation B a).toContinuousLinearEquiv.toContinuousLinearMap)

theorem fullSpaceTranslationMap_ae (B : HilbertBasis J ℂ OneBoson) (a : Spatial.EuclideanSpace3)
    (U : ElectronPhononSpace) :
    fullSpaceTranslationMap B a U =ᵐ[volume] fun x => fockTranslation B a (U (x-a)) := by
  have hp := (measurePreserving_sub_right (volume : Measure Spatial.EuclideanSpace3) a).quasiMeasurePreserving.ae
    (amplify_ae volume (fockTranslation B a).toContinuousLinearEquiv.toContinuousLinearMap U)
  exact (translation_ae a (amplify volume
    (fockTranslation B a).toContinuousLinearEquiv.toContinuousLinearMap U)).trans hp

theorem fullSpaceTranslationMap_norm (B : HilbertBasis J ℂ OneBoson) (a : Spatial.EuclideanSpace3)
    (U : ElectronPhononSpace) : ‖fullSpaceTranslationMap B a U‖=‖U‖ :=
  (translation a).norm_map _ |>.trans (electron_compLp_unitary_norm (fockTranslation B a) U)

@[simp] theorem fullSpaceTranslationMap_zero (B : HilbertBasis J ℂ OneBoson) (U : ElectronPhononSpace) :
    fullSpaceTranslationMap B 0 U=U := by
  apply Lp.ext
  filter_upwards [fullSpaceTranslationMap_ae B 0 U] with x hx
  simp only [sub_zero,fockTranslation_zero] at hx
  exact hx

theorem fullSpaceTranslationMap_add (B : HilbertBasis J ℂ OneBoson)
    (a b : Spatial.EuclideanSpace3) (U : ElectronPhononSpace) :
    fullSpaceTranslationMap B a (fullSpaceTranslationMap B b U)=fullSpaceTranslationMap B (a+b) U := by
  apply Lp.ext
  have hp := (measurePreserving_sub_right (volume : Measure Spatial.EuclideanSpace3) a).quasiMeasurePreserving.ae
    (fullSpaceTranslationMap_ae B b U)
  filter_upwards [fullSpaceTranslationMap_ae B a (fullSpaceTranslationMap B b U),hp,
    fullSpaceTranslationMap_ae B (a+b) U] with x ha hb hab
  rw [ha,hb,hab,fockTranslation_add]
  congr 2
  abel

/-- The simultaneous translations are unitary on the existing physical space. -/
def fullSpaceTranslation (B : HilbertBasis J ℂ OneBoson) (a : Spatial.EuclideanSpace3) :
    ElectronPhononSpace ≃ₗᵢ[ℂ] ElectronPhononSpace :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (fullSpaceTranslationMap B a).toLinearMap
      norm_map' := fullSpaceTranslationMap_norm B a }
    (fun U => ⟨fullSpaceTranslationMap B (-a) U,by
      change fullSpaceTranslationMap B a (fullSpaceTranslationMap B (-a) U)=U
      rw [fullSpaceTranslationMap_add,add_neg_cancel,fullSpaceTranslationMap_zero]⟩)

@[simp] theorem fullSpaceTranslation_apply (B : HilbertBasis J ℂ OneBoson)
    (a : Spatial.EuclideanSpace3) (U : ElectronPhononSpace) :
    fullSpaceTranslation B a U=fullSpaceTranslationMap B a U := rfl

theorem fullSpaceTranslation_strong_continuous (B : HilbertBasis J ℂ OneBoson) (U : ElectronPhononSpace) :
    Continuous (fun a : Spatial.EuclideanSpace3 => fullSpaceTranslation B a U) := by
  have hc := continuous_electron_compLp_unitary_frame (fockTranslation B)
    (fockTranslation_strong_continuous B) U
  exact continuous_bochner_translation.comp (continuous_id.prodMk hc)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem amplify_electronFourier (T : BosonicFockSpace →L[ℂ] BosonicFockSpace)
    (u : ElectronPhononSpace) :
    physicalFourierUnitary (amplify volume T u)=amplify volume T (physicalFourierUnitary u) :=
  smoothProduct_fourier_postcomp T u

/-- Any constant bounded phonon map commutes with the original maximal
electron multiplier graph. No differentiability or invertibility is assumed. -/
theorem amplify_electronMultiplier_graph (T : BosonicFockSpace →L[ℂ] BosonicFockSpace)
    (m : Spatial.EuclideanSpace3 → ℝ) (u v : ElectronPhononSpace)
    (hu : (u,v) ∈ (fourierMultiplier m).graph) :
    (amplify volume T u,amplify volume T v) ∈ (fourierMultiplier m).graph := by
  apply (fourierMultiplier_graph_iff_ae m _ _).mpr
  have h := (fourierMultiplier_graph_iff_ae m u v).mp hu
  rw [amplify_electronFourier,amplify_electronFourier]
  filter_upwards [h,amplify_ae volume T (physicalFourierUnitary u),
    amplify_ae volume T (physicalFourierUnitary v)] with p hp hx hy
  rw [hx,hy,←hp,map_smul]

theorem amplify_freeMomentumModulus_graph (T : BosonicFockSpace →L[ℂ] BosonicFockSpace)
    (u : freeMomentumModulus.domain) :
    (amplify volume T u.val,amplify volume T (freeMomentumModulus u)) ∈ freeMomentumModulus.graph := by
  have hs := freeMomentumModulus.mem_graph u
  have he := congrArg (fun A : ElectronPhononSpace →ₗ.[ℂ] ElectronPhononSpace => A.graph)
    freeMomentumModulus_eq_absoluteMomentumPower
  rw [he] at hs ⊢
  exact amplify_electronMultiplier_graph T (fun p => ‖p‖^(1:ℝ)) _ _ hs

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- Translation preserves the original maximal electron multiplier graph. -/
theorem electronTranslation_fourierMultiplier_graph (a : Spatial.EuclideanSpace3)
    (m : Spatial.EuclideanSpace3 → ℝ) (U V : ElectronPhononSpace)
    (hUV : (U,V) ∈ (fourierMultiplier m).graph) :
    (translation a U,translation a V) ∈ (fourierMultiplier m).graph := by
  apply (fourierMultiplier_graph_iff_ae m _ _).mpr
  have h := (fourierMultiplier_graph_iff_ae m U V).mp hUV
  rw [physicalFourier_translation,physicalFourier_translation]
  filter_upwards [h,modulation_ae a (physicalFourierUnitary U),
    modulation_ae a (physicalFourierUnitary V)] with p hp hU hV
  rw [hU,hV,←hp]
  exact smul_comm _ _ _

theorem electronTranslation_freeMomentumModulus_graph (a : Spatial.EuclideanSpace3)
    (U : freeMomentumModulus.domain) :
    (translation a U.val,translation a (freeMomentumModulus U)) ∈ freeMomentumModulus.graph := by
  have h := freeMomentumModulus.mem_graph U
  have he := congrArg (fun A : ElectronPhononSpace →ₗ.[ℂ] ElectronPhononSpace => A.graph)
    freeMomentumModulus_eq_absoluteMomentumPower
  rw [he] at h ⊢
  exact electronTranslation_fourierMultiplier_graph a (fun p => ‖p‖^(1:ℝ)) _ _ h

/-- Electron translation does not change the original unscaled number graph. -/
theorem electronTranslation_physicalNumberPower_graph (a : Spatial.EuclideanSpace3) (r : ℝ)
    (U V : ElectronPhononSpace) (hUV : (U,V) ∈ (physicalNumberPower r).graph) :
    (translation a U,translation a V) ∈ (physicalNumberPower r).graph := by
  have h := (bochnerDiagonal_graph_iff_ae volume Sector (numberPowerCoefficient r) U V).mp hUV
  have hp := (measurePreserving_sub_right (volume : Measure Spatial.EuclideanSpace3) a).quasiMeasurePreserving.ae h
  apply (bochnerDiagonal_graph_iff_ae volume Sector (numberPowerCoefficient r) _ _).mpr
  filter_upwards [hp,translation_ae a U,translation_ae a V] with x hx hU hV
  rw [hU,hV]
  exact hx

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators SpatialInteraction.GrossTransform
variable {J : Type*}

theorem fockTranslation_scalarDiagonal_graph (B : HilbertBasis J ℂ OneBoson)
    (a : Spatial.EuclideanSpace3) (c : ℕ → ℝ) (u v : BosonicFockSpace)
    (huv : (u,v) ∈ (scalarDiagonal Sector c).graph) :
    (fockTranslation B a u,fockTranslation B a v) ∈ (scalarDiagonal Sector c).graph := by
  have h := (scalarDiagonal_graph_iff Sector c (u,v)).mp huv
  apply (scalarDiagonal_graph_iff Sector c _).mpr
  intro n
  rw [fockTranslation_sector,fockTranslation_sector,h n,map_smul]

theorem fullSpaceTranslation_physicalNumberPower_graph (B : HilbertBasis J ℂ OneBoson)
    (a : Spatial.EuclideanSpace3) (r : ℝ) (U V : ElectronPhononSpace)
    (hUV : (U,V) ∈ (physicalNumberPower r).graph) :
    (fullSpaceTranslation B a U,fullSpaceTranslation B a V) ∈ (physicalNumberPower r).graph := by
  have h := amplify_physicalNumberPower_graph
    (fockTranslation B a).toContinuousLinearEquiv.toContinuousLinearMap r
    (fockTranslation_scalarDiagonal_graph B a (numberPowerCoefficient r)) U V hUV
  exact electronTranslation_physicalNumberPower_graph a r _ _ h

theorem fullSpaceTranslation_freeMomentumModulus_graph (B : HilbertBasis J ℂ OneBoson)
    (a : Spatial.EuclideanSpace3) (U : freeMomentumModulus.domain) :
    (fullSpaceTranslation B a U.val,fullSpaceTranslation B a (freeMomentumModulus U)) ∈
      freeMomentumModulus.graph := by
  have h := amplify_freeMomentumModulus_graph
    (fockTranslation B a).toContinuousLinearEquiv.toContinuousLinearMap U
  obtain ⟨w,hw,hv⟩ := freeMomentumModulus.mem_graph_iff.mp h
  have ht := electronTranslation_freeMomentumModulus_graph a w
  rw [hw,hv] at ht
  exact ht

theorem fullSpaceTranslation_fullForm_mem (B : HilbertBasis J ℂ OneBoson)
    (a : Spatial.EuclideanSpace3) (u : FreeFormDomain) :
    fullSpaceTranslation B a u.val ∈ freeFormOperator.domain := by
  rw [freeForm_domain_intersection]
  exact ⟨freeMomentumModulus.mem_domain_of_mem_graph
    (fullSpaceTranslation_freeMomentumModulus_graph B a (freeFormMomentumModulusInput u)),
    (physicalNumberPower (1/2)).mem_domain_of_mem_graph
      (fullSpaceTranslation_physicalNumberPower_graph B a (1/2) _ _
        ((physicalNumberPower (1/2)).mem_graph (uniformRootInput u)))⟩

/-- The actual translated state on the existing complete free form graph. -/
def fullSpaceTranslationFormInput (B : HilbertBasis J ℂ OneBoson)
    (a : Spatial.EuclideanSpace3) (u : FreeFormDomain) : FreeFormDomain :=
  ⟨fullSpaceTranslation B a u.val,fullSpaceTranslation_fullForm_mem B a u⟩

theorem fullSpaceTranslationFormInput_momentum (B : HilbertBasis J ℂ OneBoson)
    (a : Spatial.EuclideanSpace3) (u : FreeFormDomain) :
    freeMomentumModulus (freeFormMomentumModulusInput (fullSpaceTranslationFormInput B a u))=
      fullSpaceTranslation B a (freeMomentumModulus (freeFormMomentumModulusInput u)) :=
  freeMomentumModulus.mem_graph_snd_inj (freeMomentumModulus.mem_graph _)
    (fullSpaceTranslation_freeMomentumModulus_graph B a (freeFormMomentumModulusInput u)) rfl

theorem fullSpaceTranslationFormInput_number (B : HilbertBasis J ℂ OneBoson)
    (a : Spatial.EuclideanSpace3) (u : FreeFormDomain) :
    physicalNumberPower (1/2) (uniformRootInput (fullSpaceTranslationFormInput B a u))=
      fullSpaceTranslation B a (physicalNumberPower (1/2) (uniformRootInput u)) :=
  (physicalNumberPower (1/2)).mem_graph_snd_inj ((physicalNumberPower (1/2)).mem_graph _)
    (fullSpaceTranslation_physicalNumberPower_graph B a (1/2) _ _
      ((physicalNumberPower (1/2)).mem_graph (uniformRootInput u))) rfl

/-- Exact original graph norm, with unscaled physical number. -/
theorem fullSpaceTranslationFormInput_norm (B : HilbertBasis J ℂ OneBoson)
    (a : Spatial.EuclideanSpace3) (u : FreeFormDomain) :
    ‖fullSpaceTranslationFormInput B a u‖=‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hu := freeForm_norm_identity u
  have hv := freeForm_norm_identity (fullSpaceTranslationFormInput B a u)
  dsimp only at hu hv
  rw [←uniformRootInput_action u] at hu
  rw [←uniformRootInput_action (fullSpaceTranslationFormInput B a u)] at hv
  change ‖fullSpaceTranslationFormInput B a u‖^2=
    ‖fullSpaceTranslation B a u.val‖^2+
      ‖freeMomentumModulus (freeFormMomentumModulusInput (fullSpaceTranslationFormInput B a u))‖^2+
      ‖physicalNumberPower (1/2) (uniformRootInput (fullSpaceTranslationFormInput B a u))‖^2 at hv
  rw [fullSpaceTranslationFormInput_momentum,fullSpaceTranslationFormInput_number,
    LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map] at hv
  exact hv.trans hu.symm

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform
variable (a : ∀ n, Coordinates n → ℝ) (ha : ∀ n, Measurable (a n))
  (hb : ∀ n Y, |a n Y| ≤ 1)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)

theorem realConfigurationMultiplier_freeForm_mem (u : FreeFormDomain) :
    amplify volume (realConfigurationMultiplier a ha hb hp) u.val ∈ freeFormOperator.domain := by
  rw [freeForm_domain_intersection]
  refine ⟨freeMomentumModulus.mem_domain_of_mem_graph
    (amplify_freeMomentumModulus_graph _ ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩),?_⟩
  exact (physicalNumberPower (1/2)).mem_domain_of_mem_graph
    (realConfigurationMultiplier_physicalNumberHalf_graph a ha hb hp _ _
      ((physicalNumberPower (1/2)).mem_graph (uniformRootInput u)))

def realConfigurationFormInput (u : FreeFormDomain) : FreeFormDomain :=
  ⟨amplify volume (realConfigurationMultiplier a ha hb hp) u.val,
    realConfigurationMultiplier_freeForm_mem a ha hb hp u⟩

theorem realConfigurationFormInput_val (u : FreeFormDomain) :
    (realConfigurationFormInput a ha hb hp u).val=amplify volume (realConfigurationMultiplier a ha hb hp) u.val := rfl

theorem realConfigurationFormInput_momentum (u : FreeFormDomain) :
    freeMomentumModulus ⟨(realConfigurationFormInput a ha hb hp u).val,
      freeForm_momentum_mem (show freeFormOperator.domain from realConfigurationFormInput a ha hb hp u)⟩=
    amplify volume (realConfigurationMultiplier a ha hb hp)
      (freeMomentumModulus ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩) := by
  have h := amplify_freeMomentumModulus_graph (realConfigurationMultiplier a ha hb hp)
    ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩
  exact freeMomentumModulus.mem_graph_snd_inj
    (freeMomentumModulus.mem_graph _) h rfl

theorem realConfigurationFormInput_numberHalf (u : FreeFormDomain) :
    physicalNumberPower (1/2) (uniformRootInput (realConfigurationFormInput a ha hb hp u))=
      amplify volume (realConfigurationMultiplier a ha hb hp)
        (physicalNumberPower (1/2) (uniformRootInput u)) := by
  have h := realConfigurationMultiplier_physicalNumberHalf_graph a ha hb hp _ _
    ((physicalNumberPower (1/2)).mem_graph (uniformRootInput u))
  exact (physicalNumberPower (1/2)).mem_graph_snd_inj
    ((physicalNumberPower (1/2)).mem_graph _) h rfl

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- The existing number-graph Bochner unitary, with the original full-space
form input. This is not a separately postulated configuration disintegration. -/
def unshiftedNumberGraphFamily (u : FreeFormDomain) :
    Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (numberGraphBochnerUnitary volume Sector (1/2) (by norm_num)).symm (freeFormNumberMap u)

theorem unshiftedNumberGraphFamily_embedding_ae (u : FreeFormDomain) :
    (fun x => numberDomainEmbedding (1/2) (by norm_num) (unshiftedNumberGraphFamily u x)) =ᵐ[volume] u.val := by
  have he : numberGraphIncludeL2 volume Sector (1/2) (by norm_num) (unshiftedNumberGraphFamily u)=u.val := by
    have h := numberGraphBochnerUnitary_inclusion volume Sector (1/2) (by norm_num) (unshiftedNumberGraphFamily u)
    change (show (physicalShiftedNumberPower (1/2)).domain from
      numberGraphBochnerUnitary volume Sector (1/2) (by norm_num)
        ((numberGraphBochnerUnitary volume Sector (1/2) (by norm_num)).symm (freeFormNumberMap u))).val=_ at h
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    exact h.symm.trans ((freeFormNumberMap_ambient u).trans (freeFormDomainInclusion_apply u))
  have hp : numberGraphIncludeL2 volume Sector (1/2) (by norm_num) (unshiftedNumberGraphFamily u) =ᵐ[volume]
      (fun x => numberDomainInclusion Sector (1/2) (by norm_num) (unshiftedNumberGraphFamily u x)) :=
    (numberDomainInclusion Sector (1/2) (by norm_num)).coeFn_compLp (unshiftedNumberGraphFamily u)
  rw [he] at hp
  filter_upwards [hp] with x hx
  rw [numberDomainEmbedding_apply]
  rw [numberDomainInclusion_apply] at hx
  change (unshiftedNumberGraphFamily u x).val=u.val x
  change u.val x=(unshiftedNumberGraphFamily u x).val at hx
  exact hx.symm

theorem unshiftedNumberGraphFamily_localization_ae
    (a : ∀ n, Coordinates n → ℝ) (ha : ∀ n, Measurable (a n))
    (hb : ∀ n Y, |a n Y| ≤ 1)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)
    (u : FreeFormDomain) :
    unshiftedNumberGraphFamily (realConfigurationFormInput a ha hb hp u) =ᵐ[volume]
      (fun x => realConfigurationPhononFormInput a ha hb hp (unshiftedNumberGraphFamily u x)) := by
  have hU := unshiftedNumberGraphFamily_embedding_ae u
  have hV := unshiftedNumberGraphFamily_embedding_ae (realConfigurationFormInput a ha hb hp u)
  have hM := amplify_ae volume (realConfigurationMultiplier a ha hb hp) u.val
  filter_upwards [hU,hV,hM] with x hx hy hm
  apply Subtype.ext
  have he : numberDomainEmbedding (1/2) (by norm_num)
      (unshiftedNumberGraphFamily (realConfigurationFormInput a ha hb hp u) x)=
      numberDomainEmbedding (1/2) (by norm_num)
        (realConfigurationPhononFormInput a ha hb hp (unshiftedNumberGraphFamily u x)) := by
    calc
      _ = (realConfigurationFormInput a ha hb hp u).val x := hy
      _ = realConfigurationMultiplier a ha hb hp (u.val x) := hm
      _ = realConfigurationMultiplier a ha hb hp
          (numberDomainEmbedding (1/2) (by norm_num) (unshiftedNumberGraphFamily u x)) := congrArg _ hx.symm
      _ = _ := (realConfigurationPhononFormInput_embedding a ha hb hp _).symm
  rw [numberDomainEmbedding_apply,numberDomainEmbedding_apply] at he
  change (unshiftedNumberGraphFamily (realConfigurationFormInput a ha hb hp u) x).val=
    (realConfigurationPhononFormInput a ha hb hp (unshiftedNumberGraphFamily u x)).val at he
  exact he

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons
variable (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m n K)

theorem configurationWeightedTranslatedAnnihilation_ae (g : OneBoson)
    (U : PhysicalNumberWeightedDomain (volume : Measure Spatial.EuclideanSpace3) Sector (1/2) (by norm_num)) :
    configurationWeightedTranslatedAnnihilation m hm hr hb hp g U =ᵐ[volume]
      (fun x => configurationWeightedAnnihilationHalfMap m hm hr hb hp (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g)
        ((numberGraphBochnerUnitary volume Sector (1/2) (by norm_num)).symm U x)) := by
  have hg : AEStronglyMeasurable (fun x : Spatial.EuclideanSpace3 => StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) volume :=
    ((StrongCoupling.Analysis.Sobolev.continuous_lpTranslation 2 (by norm_num)).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have hG : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), ‖StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g‖ ≤ ‖g‖ :=
    ae_of_all _ (fun x => (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x).norm_map g |>.le)
  exact configurationWeightedFullAnnihilation_ae m hm hr hb hp _ hg hG U

/-- The actual original full-space interaction pairing as an integral of
actual native number-graph slices. Integrability is derived from original L2
vectors, before any partition algebra is integrated. -/
theorem weightedFullAnnihilationForm_slices (g : OneBoson) (u : FreeFormDomain) :
    Integrable (fun x => ⟪numberDomainEmbedding (1/2) (by norm_num) (unshiftedNumberGraphFamily u x),
      configurationWeightedAnnihilationHalfMap m hm hr hb hp (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) (unshiftedNumberGraphFamily u x)⟫_ℂ) volume ∧
    weightedFullAnnihilationForm m hm hr hb hp g u u=
      ∫ x, ⟪numberDomainEmbedding (1/2) (by norm_num) (unshiftedNumberGraphFamily u x),
        configurationWeightedAnnihilationHalfMap m hm hr hb hp (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) (unshiftedNumberGraphFamily u x)⟫_ℂ := by
  let V := configurationWeightedTranslatedAnnihilation m hm hr hb hp g (freeFormNumberMap u)
  have he : (fun x => ⟪u.val x,V x⟫_ℂ) =ᵐ[volume]
      (fun x => ⟪numberDomainEmbedding (1/2) (by norm_num) (unshiftedNumberGraphFamily u x),
        configurationWeightedAnnihilationHalfMap m hm hr hb hp (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) (unshiftedNumberGraphFamily u x)⟫_ℂ) := by
    filter_upwards [unshiftedNumberGraphFamily_embedding_ae u,
      configurationWeightedTranslatedAnnihilation_ae m hm hr hb hp g (freeFormNumberMap u)] with x hx hy
    exact congrArg₂ (fun v w : BosonicFockSpace => ⟪v,w⟫_ℂ) hx.symm hy
  refine ⟨(L2.integrable_inner (𝕜 := ℂ) u.val V).congr he,?_⟩
  rw [weightedFullAnnihilationForm_apply,freeFormDomainInclusion_apply,L2.inner_def]
  exact integral_congr_ae he

end Spatial.Analysis

end
end
