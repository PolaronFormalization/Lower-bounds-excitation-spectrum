import ExcitationLowerBound.Center.Measure.CenterResponseCovariance
import ExcitationLowerBound.Center.Partition.CenterPartitionFullPairingSlices
import ExcitationLowerBound.Center.Partition.CenterPartitionGraphContinuity
import ExcitationLowerBound.Center.Partition.CenterPartitionPhysicalFormContinuity
import ExcitationLowerBound.Envelope.ConfigurationFullFieldSlices
import ExcitationLowerBound.Envelope.ProductFirstPullback
import ExcitationLowerBound.Gaussian.Kernel.ProductUnitaryDensityMarginal
import ExcitationLowerBound.Tube.Partition.RealConfigurationKernel
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Regularity.SectorFourier

/-!
# Physical Kernel Electron Translation
-/

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators SpatialInteraction.GrossTransform

/-- The source O(alpha^-2) center localization cost on a fixed physical
energy sublevel, with scale chosen to be alpha^-1. -/
theorem exists_centerPartition_prepared_error_constant (D : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (hα : 1 ≤ α) (δ : ℝ),
    δ ≤ collectiveCenterWorkingRadius/4 → α⁻¹^2 < collectiveCenterWorkingRadius/4 →
    ∀ (N : ℕ) (u : FreeFormDomain), ‖u.val‖=1 →
    (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
      (show freeFormOperator.domain from u)).re ≤ StrongCoupling.Pekar.massEnergy 1+D →
    JointConfigurationSupported u.val
      {x | empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) x < δ} →
    amplify (volume : Measure Spatial.EuclideanSpace3) (cutoff Sector N) u.val=u.val →
    |(∫ q : Spatial.EuclideanSpace3,
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from centerPartitionFormInput α α⁻¹ q u)
        (show freeFormOperator.domain from centerPartitionFormInput α α⁻¹ q u)).re) -
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
        (show freeFormOperator.domain from u)).re| ≤ C*α⁻¹^2 := by
  obtain ⟨C,hC,herr⟩ := exists_centerPartition_physicalForm_error_constant
  obtain ⟨B,hB,hbudget⟩ := fullSpacePhysical_energy_budget_mixed D
  refine ⟨C*B,mul_pos hC hB,?_⟩
  intro α hα δ hδ hsmall N u hnorm hE hu hcut
  have ha : 0 < α := by linarith
  have he := herr α hα δ α⁻¹ (inv_pos.mpr ha) hδ hsmall N u hu hcut
  have hb := hbudget α hα u hnorm hE
  have hscale : (α⁻¹)⁻¹^2*α⁻¹^4=α⁻¹^2 := by
    rw [inv_inv]
    field_simp
  calc
    _ ≤ C*(α⁻¹)⁻¹^2*α⁻¹^4*(α⁻¹*‖freeFormNumberMap u‖)*
        (‖freeMomentumModulus (freeFormMomentumModulusInput u)‖+‖u.val‖) := he
    _ = (C*α⁻¹^2)*((α⁻¹*‖freeFormNumberMap u‖)*
        (‖freeMomentumModulus (freeFormMomentumModulusInput u)‖+‖u.val‖)) := by
      calc
        _ = C*((α⁻¹)⁻¹^2*α⁻¹^4)*((α⁻¹*‖freeFormNumberMap u‖)*
          (‖freeMomentumModulus (freeFormMomentumModulusInput u)‖+‖u.val‖)) := by ring
        _ = _ := by rw [hscale]
    _ ≤ (C*α⁻¹^2)*B := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

/-- A genuine nonzero center-localized component with normalized physical
energy within any positive tolerance of the proved singular average. -/
theorem centerPartition_exists_normalized_component (α : ℝ) (hα : 1 ≤ α)
    (δ L : ℝ) (hL : 0 < L) (hδ : δ ≤ collectiveCenterWorkingRadius/4)
    (hsmall : α⁻¹^2 < collectiveCenterWorkingRadius/4) (N : ℕ) (u : FreeFormDomain)
    (hnorm : ‖u.val‖=1)
    (hu : JointConfigurationSupported u.val
      {x | empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) x < δ})
    (hcut : amplify (volume : Measure Spatial.EuclideanSpace3) (cutoff Sector N) u.val=u.val)
    (η : ℝ) (hη : 0 < η) :
    ∃ q : Spatial.EuclideanSpace3,
      (centerPartitionFormInput α L q u).val ≠ 0 ∧
      let w := (((‖(centerPartitionFormInput α L q u).val‖⁻¹:ℝ):ℂ) • centerPartitionFormInput α L q u)
      ‖w.val‖=1 ∧
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from w)
        (show freeFormOperator.domain from w)).re ≤
      (∫ r : Spatial.EuclideanSpace3, (fullSpacePhysicalForm α hα
        (show freeFormOperator.domain from centerPartitionFormInput α L r u)
        (show freeFormOperator.domain from centerPartitionFormInput α L r u)).re)+η := by
  have hm := centerPartitionFormInput_mass_average α L hL u
  have he := (centerPartition_physicalForm_average α hα δ L hL hδ hsmall N u hu hcut).1
  have hmass : (∫ q : Spatial.EuclideanSpace3, ‖(centerPartitionFormInput α L q u).val‖^2)=1 :=
    hm.2.trans (by rw [hnorm,one_pow])
  exact physicalForm_exists_normalized_component α hα (fun q => centerPartitionFormInput α L q u)
    hm.1 hmass he η hη

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- The literal compact profile vanishes beyond its source radius. -/
theorem electronLocalizationCoefficient_zero_of_radius (L : ℝ) (hL : 0 < L)
    (q b : Spatial.EuclideanSpace3) (hb : L < ‖b-q‖) :
    electronLocalizationCoefficient L q b=0 := by
  have hp : electronLocalizationProfile (L⁻¹ • (b-q))=0 := by
    by_contra hn
    have hs := electronLocalizationProfile_support (subset_tsupport _ hn)
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hL.le),inv_mul_eq_div] at hs
    have he : ‖b-q‖ ≤ L := by
      simpa only [one_mul] using (div_le_iff₀ hL).mp hs
    exact (not_le_of_gt hb) he
  unfold electronLocalizationCoefficient
  rw [hp,mul_zero]

/-- Both the original support and the actual center-profile support remain
literal original kernel conditions. -/
theorem centerPartitionFormInput_supported (α L : ℝ) (hL : 0 < L)
    (q : Spatial.EuclideanSpace3) (u : FreeFormDomain)
    (S : Set JointConfiguration) (hu : JointConfigurationSupported u.val S) :
    JointConfigurationSupported (centerPartitionFormInput α L q u).val
      {c | c ∈ S ∧ ‖collectiveCenter (scaledEmpiricalConfigurationMeasure α c.2)-q‖ ≤ L} := by
  intro n
  filter_upwards [hu n,centerPartitionFormInput_original_kernel α L q u n] with Y hY ht
  intro hn
  by_cases hs : (⟨n,Y⟩ : JointConfiguration) ∈ S
  · have hrad : L < ‖collectiveCenter (scaledEmpiricalConfigurationMeasure α Y)-q‖ := by
      by_contra! hle
      exact hn ⟨hs,hle⟩
    have hz : centerPartitionCoefficient α L q n Y=0 :=
      electronLocalizationCoefficient_zero_of_radius L hL q _ hrad
    rw [ht,hz,Complex.ofReal_zero,zero_smul]
  · rw [ht,hY hs,smul_zero]

/-- The original hard particle cutoff is preserved by center localization. -/
theorem centerPartitionFormInput_cutoff (α L : ℝ) (q : Spatial.EuclideanSpace3)
    (N : ℕ) (u : FreeFormDomain)
    (hu : amplify (volume : Measure Spatial.EuclideanSpace3) (cutoff Sector N) u.val=u.val) :
    amplify (volume : Measure Spatial.EuclideanSpace3) (cutoff Sector N)
      (centerPartitionFormInput α L q u).val=(centerPartitionFormInput α L q u).val := by
  have h := amplify_ae (volume : Measure Spatial.EuclideanSpace3) (cutoff Sector N) u.val
  rw [hu] at h
  apply Lp.ext
  filter_upwards [h,amplify_ae (volume : Measure Spatial.EuclideanSpace3) (cutoff Sector N)
      (centerPartitionFormInput α L q u).val,
    amplify_ae (volume : Measure Spatial.EuclideanSpace3) (centerPartitionFockMultiplier α L q) u.val] with x hx hc hm
  change (centerPartitionFormInput α L q u).val x=centerPartitionFockMultiplier α L q (u.val x) at hm
  rw [hc,hm,←centerPartitionFockMultiplier_cutoff,←hx]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

private theorem tensorEmbedding_pullback {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (μ : Measure X) (ρ : X → X) (hρ : MeasurePreserving ρ μ μ) (f : Lp ℂ 2 μ) (v : E) :
    Lp.compMeasurePreserving ρ hρ (tensorEmbedding μ f v)=
      tensorEmbedding μ (Lp.compMeasurePreserving ρ hρ f) v := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (tensorEmbedding μ f v) hρ,
    hρ.quasiMeasurePreserving.ae (tensorEmbedding_ae μ f v),
    tensorEmbedding_ae μ (Lp.compMeasurePreserving ρ hρ f) v,
    Lp.coeFn_compMeasurePreserving f hρ] with x h1 h2 h3 h4
  simp only [Function.comp_apply] at h1 h4
  rw [h1,h2,h3,h4]

private theorem unshiftedKernelSectorMap_simultaneous_translation_tensor
    (n : ℕ) (a : Spatial.EuclideanSpace3) (γ : ElectronL2) (u : Sector n) :
    unshiftedKernelSectorMap n (translation a
      (amplify volume (sectorTranslation n a).toContinuousLinearEquiv.toContinuousLinearMap (tensorEmbedding volume γ u)))=
      amplify (sectorMeasure n) (translation (H := ℂ) a).toContinuousLinearMap
        (Lp.compMeasurePreserving (configurationShift n a) (configurationShift_preserving n a)
          (unshiftedKernelSectorMap n (tensorEmbedding volume γ u))) := by
  have hleft : translation a
      (amplify volume (sectorTranslation n a).toContinuousLinearEquiv.toContinuousLinearMap (tensorEmbedding volume γ u))=
      tensorEmbedding volume (translation a γ) (sectorTranslation n a u) :=
    (congrArg (translation a) (amplify_tensor volume
      (sectorTranslation n a).toContinuousLinearEquiv.toContinuousLinearMap γ u)).trans
      (tensorEmbedding_pullback (E := Sector n) volume (fun x : Spatial.EuclideanSpace3 => x-a)
        (measurePreserving_sub_right volume a) γ (sectorTranslation n a u))
  have he : SpatialInteraction.physicalSector n (sectorTranslation n a u)=
      configurationTranslation n a (SpatialInteraction.physicalSector n u) := by
    simpa only [ordinarySectorKernel_physicalSector] using sectorTranslation_kernel n a u
  have hright : amplify (sectorMeasure n) (translation (H := ℂ) a).toContinuousLinearMap
      (Lp.compMeasurePreserving (configurationShift n a) (configurationShift_preserving n a)
        (unshiftedKernelSectorMap n (tensorEmbedding volume γ u)))=
      tensorEmbedding (sectorMeasure n) (configurationTranslation n a (SpatialInteraction.physicalSector n u)) (translation a γ) :=
    (congrArg (fun w : KernelSector ElectronL2 n =>
      amplify (sectorMeasure n) (translation (H := ℂ) a).toContinuousLinearMap
        (Lp.compMeasurePreserving (configurationShift n a) (configurationShift_preserving n a) w))
        (unshiftedKernelSectorMap_tensor n γ u)).trans
      ((congrArg (amplify (sectorMeasure n) (translation (H := ℂ) a).toContinuousLinearMap)
        (tensorEmbedding_pullback (E := ElectronL2) (sectorMeasure n) (configurationShift n a) (configurationShift_preserving n a)
          (SpatialInteraction.physicalSector n u) γ)).trans
        (amplify_tensor (sectorMeasure n) (translation (H := ℂ) a).toContinuousLinearMap
          (configurationTranslation n a (SpatialInteraction.physicalSector n u)) γ))
  exact ((congrArg (unshiftedKernelSectorMap n) hleft).trans
    ((unshiftedKernelSectorMap_tensor n (translation a γ) (sectorTranslation n a u)).trans
      (congrArg (fun f : AmbientSector n => tensorEmbedding (sectorMeasure n) f (translation a γ)) he))).trans hright.symm

/-- Simultaneous electron/phonon translation under the original physical
sector Fubini map, proved on all sector vectors by tensor density. -/
theorem unshiftedKernelSectorMap_simultaneous_translation (n : ℕ) (a : Spatial.EuclideanSpace3)
    (v : ElectronSector n) :
    unshiftedKernelSectorMap n (translation a
      (amplify volume (sectorTranslation n a).toContinuousLinearEquiv.toContinuousLinearMap v))=
      amplify (sectorMeasure n) (translation (H := ℂ) a).toContinuousLinearMap
        (Lp.compMeasurePreserving (configurationShift n a) (configurationShift_preserving n a)
          (unshiftedKernelSectorMap n v)) := by
  let A : ElectronSector n →L[ℂ] KernelSector ElectronL2 n :=
    (unshiftedKernelSectorMap n).comp ((translation (H := Sector n) a).toContinuousLinearMap.comp
      (amplify volume (sectorTranslation n a).toContinuousLinearEquiv.toContinuousLinearMap))
  let B : ElectronSector n →L[ℂ] KernelSector ElectronL2 n :=
    (amplify (sectorMeasure n) (translation (H := ℂ) a).toContinuousLinearMap).comp
      ((Lp.compMeasurePreservingₗᵢ ℂ (configurationShift n a) (configurationShift_preserving n a)).toContinuousLinearMap.comp
        (unshiftedKernelSectorMap n))
  have ht (γ : ElectronL2) (u : Sector n) : A (tensorEmbedding volume γ u)=B (tensorEmbedding volume γ u) :=
    unshiftedKernelSectorMap_simultaneous_translation_tensor n a γ u
  change A v=B v
  apply Lp.induction (p := 2) (μ := (volume : Measure Spatial.EuclideanSpace3)) (by norm_num)
    (fun v => A v=B v) ?_ ?_ (isClosed_eq A.continuous B.continuous) v
  · intro u S hS hSf
    change A (indicatorConstLp 2 hS hSf.ne u)=B (indicatorConstLp 2 hS hSf.ne u)
    have he : tensorEmbedding volume (indicatorConstLp 2 hS hSf.ne (1:ℂ)) u=indicatorConstLp 2 hS hSf.ne u := by
      rw [tensorEmbedding_apply,compLp_indicatorConst]
      simp
    exact (congrArg A he.symm).trans ((ht _ u).trans (congrArg B he))
  · intro f g hfm hgm _ hf hg
    exact (A.map_add (hfm.toLp f) (hgm.toLp g)).trans
      ((congrArg₂ (fun x y : KernelSector ElectronL2 n => x+y) hf hg).trans
        (B.map_add (hfm.toLp f) (hgm.toLp g)).symm)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}

theorem centerTubeFockProjection_translation (α δ : ℝ) (B : HilbertBasis J ℂ OneBoson)
    (a : Spatial.EuclideanSpace3) (u : BosonicFockSpace) :
    centerTubeFockProjection α δ (fockTranslation B a u)=fockTranslation B a (centerTubeFockProjection α δ u) := by
  exact fockSpatialMultiplier_translation (fun n Y => (centerTubeSymbol α δ n Y:ℂ))
    (fun n => Complex.continuous_ofReal.measurable.comp (centerTubeSymbol_measurable α δ n))
    (by norm_num : (0:ℝ) ≤ 1)
    (fun n Y => by simpa only [Complex.norm_real,Real.norm_eq_abs] using centerTubeSymbol_bound α δ n Y)
    (fun n τ Y => congrArg Complex.ofReal (centerTubeSymbol_permutation α δ n τ Y)) B
    (fun n a Y => congrArg Complex.ofReal (centerTubeSymbol_translation α δ n a Y)) a u

theorem centerTubeFockProjection_fiber_mem (α δ : ℝ) (B : HilbertBasis J ℂ OneBoson)
    (u : (jointMomentumNumber B).domain) :
    centerTubeFockProjection α δ u.val ∈ (jointMomentumNumber B).domain :=
  realConfigurationMultiplier_fiber_mem (centerTubeSymbol α δ) (centerTubeSymbol_measurable α δ)
    (centerTubeSymbol_bound α δ) (centerTubeSymbol_permutation α δ) B (centerTubeSymbol_translation α δ) u

theorem centerTubeFockSpace_momentum_output (α δ : ℝ) (B : HilbertBasis J ℂ OneBoson) (j : Fin 3)
    (u : (phononMomentum B j).domain) (hu : u.val ∈ centerTubeFockSpace α δ) :
    phononMomentum B j u ∈ centerTubeFockSpace α δ := by
  have hPu := (mem_centerTubeFockSpace α δ u.val).mp hu
  have hgraph := realConfigurationMultiplier_momentum_graph (centerTubeSymbol α δ) (centerTubeSymbol_measurable α δ)
    (centerTubeSymbol_bound α δ) (centerTubeSymbol_permutation α δ) B (centerTubeSymbol_translation α δ)
    j u.val (phononMomentum B j u) ((phononMomentum B j).mem_graph u)
  change (centerTubeFockProjection α δ u.val,centerTubeFockProjection α δ (phononMomentum B j u)) ∈
    (phononMomentum B j).graph at hgraph
  rw [hPu] at hgraph
  apply (mem_centerTubeFockSpace α δ _).mpr
  exact (phononMomentum B j).mem_graph_snd_inj hgraph ((phononMomentum B j).mem_graph u) rfl

theorem centerTubeFockSpace_numberHalf_output (α δ : ℝ)
    (u : (phononNumberPower (1/2)).domain) (hu : u.val ∈ centerTubeFockSpace α δ) :
    phononNumberPower (1/2) u ∈ centerTubeFockSpace α δ := by
  have hPu := (mem_centerTubeFockSpace α δ u.val).mp hu
  have hgraph := realConfigurationMultiplier_numberHalf_graph (centerTubeSymbol α δ) (centerTubeSymbol_measurable α δ)
    (centerTubeSymbol_bound α δ) (centerTubeSymbol_permutation α δ)
    u.val (phononNumberPower (1/2) u) ((phononNumberPower (1/2)).mem_graph u)
  change (centerTubeFockProjection α δ u.val,centerTubeFockProjection α δ (phononNumberPower (1/2) u)) ∈
    (phononNumberPower (1/2)).graph at hgraph
  rw [hPu] at hgraph
  apply (mem_centerTubeFockSpace α δ _).mpr
  exact (phononNumberPower (1/2)).mem_graph_snd_inj hgraph ((phononNumberPower (1/2)).mem_graph u) rfl

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}

def jointElectronTranslation (n : ℕ) (a : Spatial.EuclideanSpace3) :
    Lp ℂ 2 ((volume : Measure Spatial.EuclideanSpace3).prod (sectorMeasure n)) →ₗᵢ[ℂ] Lp ℂ 2 ((volume : Measure Spatial.EuclideanSpace3).prod (sectorMeasure n)) :=
  Lp.compMeasurePreservingₗᵢ ℂ (Prod.map (fun x => x-a) id)
    ((measurePreserving_sub_right volume a).prod (MeasurePreserving.id (sectorMeasure n)))

theorem jointElectronTranslation_ae (n : ℕ) (a : Spatial.EuclideanSpace3)
    (v : Lp ℂ 2 ((volume : Measure Spatial.EuclideanSpace3).prod (sectorMeasure n))) :
    jointElectronTranslation n a v =ᵐ[(volume : Measure Spatial.EuclideanSpace3).prod (sectorMeasure n)] fun p => v (p.1-a,p.2) :=
  Lp.coeFn_compMeasurePreserving _ _

theorem centerTubeFockSpace_translation_mem (α δ : ℝ) (B : HilbertBasis J ℂ OneBoson)
    (a : Spatial.EuclideanSpace3) (u : BosonicFockSpace) (hu : u ∈ centerTubeFockSpace α δ) :
    fockTranslation B a u ∈ centerTubeFockSpace α δ := by
  apply (mem_centerTubeFockSpace α δ _).mpr
  rw [centerTubeFockProjection_translation,(mem_centerTubeFockSpace α δ u).mp hu]

theorem centerLiftSectorProduct_translation (s : ℝ) (hs : 0 < s) (α δ : ℝ)
    (hδ : δ ≤ collectiveCenterTubeRadius) (B : HilbertBasis J ℂ OneBoson)
    (a : Spatial.EuclideanSpace3) (u : BosonicFockSpace) (hu : u ∈ centerTubeFockSpace α δ) (n : ℕ) :
    centerLiftSectorProduct s hs α n (fockTranslation B a u n) =
      jointElectronTranslation n (-a) (centerLiftSectorProduct s hs α n (u n)) := by
  classical
  have huFull := centerTubeFockSpace_mono α δ collectiveCenterTubeRadius hδ u hu
  have htFull := centerTubeFockSpace_translation_mem α collectiveCenterTubeRadius B a u huFull
  have hleft := centerLiftSectorProduct_source_ae s hs α n (fockTranslation B a u n)
    ((mem_centerTubeFockSpace_iff_supported α collectiveCenterTubeRadius _).mp htFull n)
  have hright := centerLiftSectorProduct_source_ae s hs α n (u n)
    ((mem_centerTubeFockSpace_iff_supported α collectiveCenterTubeRadius u).mp huFull n)
  have hrightPull := (((measurePreserving_sub_right volume (-a)).prod
    (MeasurePreserving.id (sectorMeasure n))).quasiMeasurePreserving.ae hright)
  have ht : SpatialInteraction.physicalSector n (fockTranslation B a u n) =ᵐ[sectorMeasure n]
      fun Y => SpatialInteraction.physicalSector n (u n) (configurationShift n a Y) := by
    simpa only [ordinarySectorKernel_physicalSector] using fockTranslation_kernel_ae B a u n
  have htPull := (configurationProductShear_preserving n).quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Spatial.EuclideanSpace3))
      (ν := sectorMeasure n)).ae ht)
  apply Lp.ext
  filter_upwards [hleft,hrightPull,htPull,jointElectronTranslation_ae n (-a)
    (centerLiftSectorProduct s hs α n (u n))] with p hL hR hT hE
  have he : configurationShift n a (configurationShift n p.1 p.2) =
      configurationShift n (p.1-(-a)) p.2 := by
    funext i
    change (p.2 i-p.1)-a=p.2 i-(p.1-(-a))
    abel
  change SpatialInteraction.physicalSector n (fockTranslation B a u n) (configurationShift n p.1 p.2)=
    SpatialInteraction.physicalSector n (u n) (configurationShift n a (configurationShift n p.1 p.2)) at hT
  dsimp only [Prod.map,id] at hR
  rw [hL,hE,hR]
  change (if p.2 ∈ empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) collectiveCenterTubeRadius then
      _ • SpatialInteraction.physicalSector n (fockTranslation B a u n) (configurationShift n p.1 p.2) else 0)=_
  rw [hT,he]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem sectorFourierProductMap_translation (n : ℕ) (a : Spatial.EuclideanSpace3) (u : ElectronSector n) :
    sectorFourierProductMap n (translation a u) =
      jointElectronTranslation n a (sectorFourierProductMap n u) := by
  change productUnitary volume (sectorMeasure n)
    (amplify volume (sectorFourierSectorInclusion n)
      (Lp.compMeasurePreserving (fun x : Spatial.EuclideanSpace3 => x-a)
        (measurePreserving_sub_right volume a) u)) = _
  rw [amplify_pullback,productUnitary_first_pullback]
  rfl

theorem sectorFourierProductMap_injective (n : ℕ) : Function.Injective (sectorFourierProductMap n) := by
  intro u v huv
  apply (physicalSectorKernel n).injective
  apply Subtype.ext
  exact (sectorFourierProductMap_kernel n u).symm.trans
    ((congrArg (physicalKernelProduct n) huv).trans (sectorFourierProductMap_kernel n v))

theorem sectorFourierProductMap_centerLift (s : ℝ) (hs : 0 < s) (α : ℝ) (n : ℕ) (u : Sector n) :
    sectorFourierProductMap n (centerLiftSector s hs α n u)=centerLiftSectorProduct s hs α n u := by
  apply (physicalKernelProduct n).injective
  exact (sectorFourierProductMap_kernel n _).trans (centerLiftSector_kernel s hs α n u)

theorem centerLiftSector_translation (s : ℝ) (hs : 0 < s) (α δ : ℝ)
    (hδ : δ ≤ collectiveCenterTubeRadius) {J : Type*} (B : HilbertBasis J ℂ OneBoson)
    (a : Spatial.EuclideanSpace3) (u : BosonicFockSpace) (hu : u ∈ centerTubeFockSpace α δ) (n : ℕ) :
    centerLiftSector s hs α n (fockTranslation B a u n) =
      translation (-a) (centerLiftSector s hs α n (u n)) := by
  apply sectorFourierProductMap_injective n
  rw [sectorFourierProductMap_translation,sectorFourierProductMap_centerLift,
    sectorFourierProductMap_centerLift]
  exact centerLiftSectorProduct_translation s hs α δ hδ B a u hu n

theorem electronBosonUnitary_translation_coordinate (a : Spatial.EuclideanSpace3)
    (u : ElectronPhononSpace) (n : ℕ) :
    electronBosonUnitary.symm (translation a u) n = translation a (electronBosonUnitary.symm u n) := by
  rw [bochnerUnitary_symm_coordinate,bochnerUnitary_symm_coordinate]
  exact amplify_pullback volume (fun x : Spatial.EuclideanSpace3 => x-a)
    (measurePreserving_sub_right volume a) (lp.evalCLM ℂ Sector 2 n) u

theorem centerLiftExtension_translation (s : ℝ) (hs : 0 < s) (α δ : ℝ)
    (hδ : δ ≤ collectiveCenterTubeRadius) {J : Type*} (B : HilbertBasis J ℂ OneBoson)
    (a : Spatial.EuclideanSpace3) (u : BosonicFockSpace) (hu : u ∈ centerTubeFockSpace α δ) :
    centerLiftExtension s hs α (fockTranslation B a u) = translation (-a) (centerLiftExtension s hs α u) := by
  apply electronBosonUnitary.symm.injective
  apply lp.ext
  funext n
  rw [electronBosonUnitary_translation_coordinate,centerLiftExtension_coordinate,centerLiftExtension_coordinate]
  exact centerLiftSector_translation s hs α δ hδ B a u hu n

end Spatial.Analysis

end
end
