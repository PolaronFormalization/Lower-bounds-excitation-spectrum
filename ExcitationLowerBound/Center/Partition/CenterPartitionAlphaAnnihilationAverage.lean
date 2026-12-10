import ExcitationLowerBound.Center.Measure.CenterResponseCovariance
import ExcitationLowerBound.Center.Partition.CenterPartitionFieldWeight
import ExcitationLowerBound.Center.Partition.CenterPartitionFullPairingSlices
import ExcitationLowerBound.Center.Partition.LpTranslationDifferences
import ExcitationLowerBound.Envelope.BroadEnvelopeLowerTransfer
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Energy.WeightedPhysicalFieldBounds

/-!
# Center Partition Alpha Annihilation Average
-/

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

theorem centerPartition_sector_annihilation_average (α δ L : ℝ) (hL : 0 < L)
    (hδ : δ ≤ collectiveCenterWorkingRadius/4) (hsmall : α⁻¹^2 < collectiveCenterWorkingRadius/4)
    (g : OneBoson) (n : ℕ) (u : Sector n) (v : Sector (n+1))
    (hu : ∀ᵐ Y ∂sectorMeasure n,
      Y ∉ empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) δ → (SpatialInteraction.physicalSector n u) Y=0)
    (hv : ∀ᵐ Z ∂sectorMeasure (n+1),
      Z ∉ empiricalCenterTube (n+1) (Real.toNNReal ((α^2)⁻¹)) δ → (SpatialInteraction.physicalSector (n+1) v) Z=0) :
    let A₀ := configurationWeightedSectorAnnihilation unitConfigurationWeight unitConfigurationWeight_measurable
      unitConfigurationWeight_bound unitConfigurationWeight_permutation g n
    let AR := configurationWeightedSectorAnnihilation (centerPartitionFieldWeight α δ L)
      (centerPartitionFieldWeight_measurable α δ L hL)
      (centerPartitionFieldWeight_bound α δ L hL hδ hsmall)
      (centerPartitionFieldWeight_permutation α δ L) g n
    Integrable (fun q : Spatial.EuclideanSpace3 =>
      ⟪centerPartitionSectorMultiplier α L q n u,A₀ (centerPartitionSectorMultiplier α L q (n+1) v)⟫_ℂ) volume ∧
      (∫ q : Spatial.EuclideanSpace3,
        ⟪centerPartitionSectorMultiplier α L q n u,A₀ (centerPartitionSectorMultiplier α L q (n+1) v)⟫_ℂ)=
        ⟪u,A₀ v⟫_ℂ-⟪u,AR v⟫_ℂ := by
  let μ := (sectorMeasure n).prod (volume : Measure Spatial.EuclideanSpace3)
  let A₀ := configurationWeightedSectorAnnihilation unitConfigurationWeight unitConfigurationWeight_measurable
    unitConfigurationWeight_bound unitConfigurationWeight_permutation g n
  let AR := configurationWeightedSectorAnnihilation (centerPartitionFieldWeight α δ L)
    (centerPartitionFieldWeight_measurable α δ L hL)
    (centerPartitionFieldWeight_bound α δ L hL hδ hsmall)
    (centerPartitionFieldWeight_permutation α δ L) g n
  let F : Spatial.EuclideanSpace3 → Coordinates n × Spatial.EuclideanSpace3 → ℂ := fun q p =>
    ((centerPartitionCoefficient α L q n p.1*
      centerPartitionCoefficient α L q (n+1) (empiricalInsertCoordinates n p):ℝ):ℂ)*configurationSectorPairKernel g n u v p
  have hAvg := centerPartition_sectorKernel_average α δ L hL hδ hsmall g n u v hu hv
  have hFI : Integrable (fun p : Spatial.EuclideanSpace3 × (Coordinates n × Spatial.EuclideanSpace3) => F p.1 p.2)
      (volume.prod μ) := hAvg.1
  have hq (q : Spatial.EuclideanSpace3) :
      ⟪centerPartitionSectorMultiplier α L q n u,A₀ (centerPartitionSectorMultiplier α L q (n+1) v)⟫_ℂ =
        (Real.sqrt (n+1 : ℕ):ℂ)*(∫ p, F q p ∂μ) :=
    centerPartitionSectorAnnihilation_pairing_formula α L q g n u v
  have hi := hFI.integral_prod_left.const_mul (Real.sqrt (n+1 : ℕ):ℂ)
  have hbase : ⟪u,A₀ v⟫_ℂ = (Real.sqrt (n+1 : ℕ):ℂ)*(∫ p, configurationSectorPairKernel g n u v p ∂μ) := by
    simpa only [unitConfigurationWeight,one_mul] using
      configurationWeightedSectorAnnihilation_pairing_integral unitConfigurationWeight unitConfigurationWeight_measurable
        1 unitConfigurationWeight_bound unitConfigurationWeight_permutation g n u v
  have hprofile (p : Coordinates n × Spatial.EuclideanSpace3) :
      centerPartitionFieldWeight α δ L n ((splitCoordinates n 0).symm (p.2,p.1)) =
        (centerPartitionConfigurationWeight α δ L n p:ℂ) :=
    configurationWeightProfile_insert (fun k p => (centerPartitionConfigurationWeight α δ L k p:ℂ)) n p
  have hR : ⟪u,AR v⟫_ℂ = (Real.sqrt (n+1 : ℕ):ℂ)*(∫ p,
      (centerPartitionConfigurationWeight α δ L n p:ℂ)*configurationSectorPairKernel g n u v p ∂μ) := by
    have hp := configurationWeightedSectorAnnihilation_pairing_integral (centerPartitionFieldWeight α δ L)
      (centerPartitionFieldWeight_measurable α δ L hL) (centerPartitionWeightConstant*L⁻¹^2*α⁻¹^4)
      (centerPartitionFieldWeight_bound α δ L hL hδ hsmall) (centerPartitionFieldWeight_permutation α δ L) g n u v
    simpa only [hprofile] using hp
  refine ⟨hi.congr (ae_of_all _ (fun q => (hq q).symm)),?_⟩
  calc
    _ = ∫ q : Spatial.EuclideanSpace3, (Real.sqrt (n+1 : ℕ):ℂ)*(∫ p, F q p ∂μ) :=
      integral_congr_ae (ae_of_all _ hq)
    _ = (Real.sqrt (n+1 : ℕ):ℂ)*(∫ q : Spatial.EuclideanSpace3, ∫ p, F q p ∂μ) := integral_const_mul _ _
    _ = (Real.sqrt (n+1 : ℕ):ℂ)*((∫ p, configurationSectorPairKernel g n u v p ∂μ)-
        (∫ p, (centerPartitionConfigurationWeight α δ L n p:ℂ)*configurationSectorPairKernel g n u v p ∂μ)) :=
      congrArg (fun z : ℂ => (Real.sqrt (n+1 : ℕ):ℂ)*z) hAvg.2.2
    _ = ⟪u,A₀ v⟫_ℂ-⟪u,AR v⟫_ℂ := by rw [hbase,hR]; ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

theorem centerPartition_finiteSector_average (α δ L : ℝ) (hL : 0 < L)
    (hδ : δ ≤ collectiveCenterWorkingRadius/4) (hsmall : α⁻¹^2 < collectiveCenterWorkingRadius/4)
    (g : OneBoson) (U : BosonicFockSpace) (N : ℕ) (hu : U ∈ centerTubeFockSpace α δ) :
    let A₀ := fun n => configurationWeightedSectorAnnihilation unitConfigurationWeight unitConfigurationWeight_measurable
      unitConfigurationWeight_bound unitConfigurationWeight_permutation g n
    let AR := fun n => configurationWeightedSectorAnnihilation (centerPartitionFieldWeight α δ L)
      (centerPartitionFieldWeight_measurable α δ L hL)
      (centerPartitionFieldWeight_bound α δ L hL hδ hsmall)
      (centerPartitionFieldWeight_permutation α δ L) g n
    Integrable (fun q : Spatial.EuclideanSpace3 => ∑ n ∈ Finset.range N,
      ⟪centerPartitionSectorMultiplier α L q n (U n),
        A₀ n (centerPartitionSectorMultiplier α L q (n+1) (U (n+1)))⟫_ℂ) volume ∧
    (∫ q : Spatial.EuclideanSpace3, ∑ n ∈ Finset.range N,
      ⟪centerPartitionSectorMultiplier α L q n (U n),
        A₀ n (centerPartitionSectorMultiplier α L q (n+1) (U (n+1)))⟫_ℂ) =
      (∑ n ∈ Finset.range N, ⟪U n,A₀ n (U (n+1))⟫_ℂ)-
        (∑ n ∈ Finset.range N, ⟪U n,AR n (U (n+1))⟫_ℂ) := by
  have hSupport := (mem_centerTubeFockSpace_iff_supported α δ U).mp hu
  have hs (n : ℕ) := centerPartition_sector_annihilation_average α δ L hL hδ hsmall g n
    (U n) (U (n+1)) (hSupport n) (hSupport (n+1))
  dsimp only at hs ⊢
  refine ⟨integrable_finsetSum _ (fun n _ => (hs n).1),?_⟩
  rw [integral_finsetSum _ (fun n _ => (hs n).1)]
  calc
    _ = ∑ n ∈ Finset.range N,
        (⟪U n,configurationWeightedSectorAnnihilation unitConfigurationWeight unitConfigurationWeight_measurable
          unitConfigurationWeight_bound unitConfigurationWeight_permutation g n (U (n+1))⟫_ℂ-
          ⟪U n,configurationWeightedSectorAnnihilation (centerPartitionFieldWeight α δ L)
            (centerPartitionFieldWeight_measurable α δ L hL)
            (centerPartitionFieldWeight_bound α δ L hL hδ hsmall)
            (centerPartitionFieldWeight_permutation α δ L) g n (U (n+1))⟫_ℂ) :=
      Finset.sum_congr rfl (fun n _ => (hs n).2)
    _ = _ := Finset.sum_sub_distrib _ _

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem centerPartitionFieldWeight_magnitude_nonneg (α L : ℝ) :
    0 ≤ centerPartitionWeightConstant*L⁻¹^2*α⁻¹^4 := by
  have hC := centerPartitionWeightConstant_pos
  positivity

theorem centerPartition_singular_weighted_field_bound
    (α δ L : ℝ) (hα : 1 ≤ α) (hL : 0 < L)
    (hδ : δ ≤ collectiveCenterWorkingRadius/4) (hsmall : α⁻¹^2 < collectiveCenterWorkingRadius/4)
    (c : ℝ) (u : AlphaFullFormDomain α) :
    ‖weightedFullAlphaSingularAnnihilationForm (centerPartitionFieldWeight α δ L)
      (centerPartitionFieldWeight_measurable α δ L hL)
      (centerPartitionFieldWeight_magnitude_nonneg α L)
      (centerPartitionFieldWeight_bound α δ L hL hδ hsmall)
      (centerPartitionFieldWeight_permutation α δ L) α hα c u u‖ ≤
      weightedPhysicalFieldConstant c*(centerPartitionWeightConstant*L⁻¹^2*α⁻¹^4)*
        (α⁻¹*‖alphaFullNumberMap α hα u‖)*
        (‖freeMomentumModulus (freeFormMomentumModulusInput (alphaFullToFreeForm α hα u))‖+
          ‖alphaFullPhysicalInclusion α u‖) :=
  weightedFullSingularAnnihilationForm_physical_bound (centerPartitionFieldWeight α δ L)
    (centerPartitionFieldWeight_measurable α δ L hL)
    (centerPartitionFieldWeight_magnitude_nonneg α L)
    (centerPartitionFieldWeight_bound α δ L hL hδ hsmall)
    (centerPartitionFieldWeight_permutation α δ L) α hα c u

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

theorem centerPartition_fock_annihilation_average (α δ L : ℝ) (hL : 0 < L)
    (hδ : δ ≤ collectiveCenterWorkingRadius/4) (hsmall : α⁻¹^2 < collectiveCenterWorkingRadius/4)
    (g : OneBoson) (u : PhononNumberFormGraph) (N : ℕ)
    (hTube : numberDomainEmbedding (1/2) (by norm_num) u ∈ centerTubeFockSpace α δ)
    (hcut : cutoff Sector N (numberDomainEmbedding (1/2) (by norm_num) u)=numberDomainEmbedding (1/2) (by norm_num) u) :
    let A₀ := configurationWeightedAnnihilationHalfMap unitConfigurationWeight unitConfigurationWeight_measurable
      (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation g
    let AR := configurationWeightedAnnihilationHalfMap (centerPartitionFieldWeight α δ L)
      (centerPartitionFieldWeight_measurable α δ L hL) (centerPartitionFieldWeight_magnitude_nonneg α L)
      (centerPartitionFieldWeight_bound α δ L hL hδ hsmall) (centerPartitionFieldWeight_permutation α δ L) g
    Integrable (fun q : Spatial.EuclideanSpace3 =>
      ⟪numberDomainEmbedding (1/2) (by norm_num) (centerPartitionPhononFormInput α L q u),
        A₀ (centerPartitionPhononFormInput α L q u)⟫_ℂ) volume ∧
    (∫ q : Spatial.EuclideanSpace3,
      ⟪numberDomainEmbedding (1/2) (by norm_num) (centerPartitionPhononFormInput α L q u),
        A₀ (centerPartitionPhononFormInput α L q u)⟫_ℂ)=
      ⟪numberDomainEmbedding (1/2) (by norm_num) u,A₀ u⟫_ℂ-
        ⟪numberDomainEmbedding (1/2) (by norm_num) u,AR u⟫_ℂ := by
  let U := numberDomainEmbedding (1/2) (by norm_num) u
  let A₀ := configurationWeightedAnnihilationHalfMap unitConfigurationWeight unitConfigurationWeight_measurable
    (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation g
  let AR := configurationWeightedAnnihilationHalfMap (centerPartitionFieldWeight α δ L)
    (centerPartitionFieldWeight_measurable α δ L hL) (centerPartitionFieldWeight_magnitude_nonneg α L)
    (centerPartitionFieldWeight_bound α δ L hL hδ hsmall) (centerPartitionFieldWeight_permutation α δ L) g
  have hFinite := centerPartition_finiteSector_average α δ L hL hδ hsmall g U N hTube
  dsimp only at hFinite
  have hpoint (q : Spatial.EuclideanSpace3) :
      ⟪numberDomainEmbedding (1/2) (by norm_num) (centerPartitionPhononFormInput α L q u),
        A₀ (centerPartitionPhononFormInput α L q u)⟫_ℂ =
      ∑ n ∈ Finset.range N, ⟪centerPartitionSectorMultiplier α L q n (U n),
        configurationWeightedSectorAnnihilation unitConfigurationWeight unitConfigurationWeight_measurable
          unitConfigurationWeight_bound unitConfigurationWeight_permutation g n
            (centerPartitionSectorMultiplier α L q (n+1) (U (n+1)))⟫_ℂ :=
    centerPartition_localized_fock_pairing_cutoff unitConfigurationWeight unitConfigurationWeight_measurable
      1 (by norm_num) unitConfigurationWeight_bound unitConfigurationWeight_permutation α L q g u N hcut
  have hbase := configurationWeightedAnnihilation_pairing_cutoff unitConfigurationWeight unitConfigurationWeight_measurable
    1 (by norm_num) unitConfigurationWeight_bound unitConfigurationWeight_permutation g u N hcut
  have hR := configurationWeightedAnnihilation_pairing_cutoff (centerPartitionFieldWeight α δ L)
    (centerPartitionFieldWeight_measurable α δ L hL) (centerPartitionWeightConstant*L⁻¹^2*α⁻¹^4)
    (centerPartitionFieldWeight_magnitude_nonneg α L)
    (centerPartitionFieldWeight_bound α δ L hL hδ hsmall) (centerPartitionFieldWeight_permutation α δ L) g u N hcut
  refine ⟨hFinite.1.congr (ae_of_all _ (fun q => (hpoint q).symm)),?_⟩
  calc
    _ = ∫ q : Spatial.EuclideanSpace3, ∑ n ∈ Finset.range N,
        ⟪centerPartitionSectorMultiplier α L q n (U n),
          configurationWeightedSectorAnnihilation unitConfigurationWeight unitConfigurationWeight_measurable
            unitConfigurationWeight_bound unitConfigurationWeight_permutation g n
              (centerPartitionSectorMultiplier α L q (n+1) (U (n+1)))⟫_ℂ :=
      integral_congr_ae (ae_of_all _ hpoint)
    _ = _ := hFinite.2.trans (congrArg₂ (fun a b : ℂ => a-b) hbase.symm hR.symm)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

theorem centerPartition_fiber_average (α δ L : ℝ) (hL : 0 < L)
    (hδ : δ ≤ collectiveCenterWorkingRadius/4) (hsmall : α⁻¹^2 < collectiveCenterWorkingRadius/4)
    (N : ℕ) (g : OneBoson) (u : FreeFormDomain)
    (hu : JointConfigurationSupported u.val
      {c | empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c < δ})
    (hcut : amplify (volume : Measure Spatial.EuclideanSpace3) (cutoff Sector N) u.val=u.val) :
    ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
    (∫ q : Spatial.EuclideanSpace3, centerPartitionJointAnnihilation α L N g u.val (q,x)) =
      ⟪numberDomainEmbedding (1/2) (by norm_num) (unshiftedNumberGraphFamily u x),
        configurationWeightedAnnihilationHalfMap unitConfigurationWeight unitConfigurationWeight_measurable
          (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation
            (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) (unshiftedNumberGraphFamily u x)⟫_ℂ-
      ⟪numberDomainEmbedding (1/2) (by norm_num) (unshiftedNumberGraphFamily u x),
        configurationWeightedAnnihilationHalfMap (centerPartitionFieldWeight α δ L)
          (centerPartitionFieldWeight_measurable α δ L hL) (centerPartitionFieldWeight_magnitude_nonneg α L)
          (centerPartitionFieldWeight_bound α δ L hL hδ hsmall) (centerPartitionFieldWeight_permutation α δ L)
            (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) (unshiftedNumberGraphFamily u x)⟫_ℂ := by
  filter_upwards [unshiftedNumberGraphFamily_centerTube_ae α δ u hu,unshiftedNumberGraphFamily_cutoff_ae u N hcut,
    unshiftedNumberGraphFamily_centerPartition_cutoff_ae α L N u hcut] with x hTube hc hcan
  have hAvg := centerPartition_fock_annihilation_average α δ L hL hδ hsmall
    (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) (unshiftedNumberGraphFamily u x) N hTube hc
  have he (q : Spatial.EuclideanSpace3) : centerPartitionJointAnnihilation α L N g u.val (q,x)=
      ⟪numberDomainEmbedding (1/2) (by norm_num) (centerPartitionPhononFormInput α L q (unshiftedNumberGraphFamily u x)),
        configurationWeightedAnnihilationHalfMap unitConfigurationWeight unitConfigurationWeight_measurable
          (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g)
            (centerPartitionPhononFormInput α L q (unshiftedNumberGraphFamily u x))⟫_ℂ :=
    congrArg (fun v : PhononNumberFormGraph =>
      ⟪numberDomainEmbedding (1/2) (by norm_num) v,
        configurationWeightedAnnihilationHalfMap unitConfigurationWeight unitConfigurationWeight_measurable
          (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) v⟫_ℂ) (hcan q)
  exact (integral_congr_ae (ae_of_all _ he)).trans hAvg.2

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

theorem centerPartition_full_annihilation_average (α δ L : ℝ) (hL : 0 < L)
    (hδ : δ ≤ collectiveCenterWorkingRadius/4) (hsmall : α⁻¹^2 < collectiveCenterWorkingRadius/4)
    (N : ℕ) (g : OneBoson) (u : FreeFormDomain)
    (hu : JointConfigurationSupported u.val
      {c | empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c < δ})
    (hcut : amplify (volume : Measure Spatial.EuclideanSpace3) (cutoff Sector N) u.val=u.val) :
    let A₀ := weightedFullAnnihilationForm unitConfigurationWeight unitConfigurationWeight_measurable
      (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation g
    let AR := weightedFullAnnihilationForm (centerPartitionFieldWeight α δ L)
      (centerPartitionFieldWeight_measurable α δ L hL) (centerPartitionFieldWeight_magnitude_nonneg α L)
      (centerPartitionFieldWeight_bound α δ L hL hδ hsmall) (centerPartitionFieldWeight_permutation α δ L) g
    Integrable (fun q : Spatial.EuclideanSpace3 => A₀ (centerPartitionFormInput α L q u) (centerPartitionFormInput α L q u)) volume ∧
      (∫ q : Spatial.EuclideanSpace3, A₀ (centerPartitionFormInput α L q u) (centerPartitionFormInput α L q u))=
        A₀ u u-AR u u := by
  have hJ := centerPartitionJointAnnihilation_integrable α L hL N g u.val
  have hQ := centerPartition_full_pairing_joint α L N g u hcut
  have hBase := weightedFullAnnihilationForm_slices unitConfigurationWeight unitConfigurationWeight_measurable
    (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation g u
  have hR := weightedFullAnnihilationForm_slices (centerPartitionFieldWeight α δ L)
    (centerPartitionFieldWeight_measurable α δ L hL) (centerPartitionFieldWeight_magnitude_nonneg α L)
    (centerPartitionFieldWeight_bound α δ L hL hδ hsmall) (centerPartitionFieldWeight_permutation α δ L) g u
  dsimp only
  refine ⟨hJ.integral_prod_left.congr (ae_of_all _ (fun q => (hQ q).symm)),?_⟩
  calc
    _ = ∫ q : Spatial.EuclideanSpace3, ∫ x : Spatial.EuclideanSpace3,
        centerPartitionJointAnnihilation α L N g u.val (q,x) := integral_congr_ae (ae_of_all _ hQ)
    _ = ∫ x : Spatial.EuclideanSpace3, ∫ q : Spatial.EuclideanSpace3,
        centerPartitionJointAnnihilation α L N g u.val (q,x) := centerPartitionJointAnnihilation_Fubini α L hL N g u.val
    _ = ∫ x : Spatial.EuclideanSpace3,
        ⟪numberDomainEmbedding (1/2) (by norm_num) (unshiftedNumberGraphFamily u x),
          configurationWeightedAnnihilationHalfMap unitConfigurationWeight unitConfigurationWeight_measurable
            (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation
              (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) (unshiftedNumberGraphFamily u x)⟫_ℂ-
        ⟪numberDomainEmbedding (1/2) (by norm_num) (unshiftedNumberGraphFamily u x),
          configurationWeightedAnnihilationHalfMap (centerPartitionFieldWeight α δ L)
            (centerPartitionFieldWeight_measurable α δ L hL) (centerPartitionFieldWeight_magnitude_nonneg α L)
            (centerPartitionFieldWeight_bound α δ L hL hδ hsmall) (centerPartitionFieldWeight_permutation α δ L)
              (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) (unshiftedNumberGraphFamily u x)⟫_ℂ :=
      integral_congr_ae (centerPartition_fiber_average α δ L hL hδ hsmall N g u hu hcut)
    _ = _ := by
      have hsub := integral_sub hBase.1 hR.1
      exact hsub.trans (congrArg₂ (fun a b : ℂ => a-b) hBase.2.symm hR.2.symm)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem centerPartition_alpha_annihilation_average (α : ℝ) (hα : 1 ≤ α) (δ L : ℝ) (hL : 0 < L)
    (hδ : δ ≤ collectiveCenterWorkingRadius/4) (hsmall : α⁻¹^2 < collectiveCenterWorkingRadius/4)
    (N : ℕ) (g : OneBoson) (u : FreeFormDomain)
    (hu : JointConfigurationSupported u.val
      {c | empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c < δ})
    (hcut : amplify (volume : Measure Spatial.EuclideanSpace3) (cutoff Sector N) u.val=u.val) :
    let T := alphaFullFormGraphMap α (by linarith)
    let A₀ := weightedFullAlphaAnnihilationForm unitConfigurationWeight unitConfigurationWeight_measurable
      (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation α hα g
    let AR := weightedFullAlphaAnnihilationForm (centerPartitionFieldWeight α δ L)
      (centerPartitionFieldWeight_measurable α δ L hL) (centerPartitionFieldWeight_magnitude_nonneg α L)
      (centerPartitionFieldWeight_bound α δ L hL hδ hsmall) (centerPartitionFieldWeight_permutation α δ L) α hα g
    Integrable (fun q : Spatial.EuclideanSpace3 =>
      A₀ (T (centerPartitionFormInput α L q u)) (T (centerPartitionFormInput α L q u))) volume ∧
      (∫ q : Spatial.EuclideanSpace3,
        A₀ (T (centerPartitionFormInput α L q u)) (T (centerPartitionFormInput α L q u)))=
        A₀ (T u) (T u)-AR (T u) (T u) := by
  let T := alphaFullFormGraphMap α (by linarith)
  let A₀ := weightedFullAlphaAnnihilationForm unitConfigurationWeight unitConfigurationWeight_measurable
    (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation α hα g
  let AR := weightedFullAlphaAnnihilationForm (centerPartitionFieldWeight α δ L)
    (centerPartitionFieldWeight_measurable α δ L hL) (centerPartitionFieldWeight_magnitude_nonneg α L)
    (centerPartitionFieldWeight_bound α δ L hL hδ hsmall) (centerPartitionFieldWeight_permutation α δ L) α hα g
  let a₀ := weightedFullAnnihilationForm unitConfigurationWeight unitConfigurationWeight_measurable
    (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation g
  let aR := weightedFullAnnihilationForm (centerPartitionFieldWeight α δ L)
    (centerPartitionFieldWeight_measurable α δ L hL) (centerPartitionFieldWeight_magnitude_nonneg α L)
    (centerPartitionFieldWeight_bound α δ L hL hδ hsmall) (centerPartitionFieldWeight_permutation α δ L) g
  have hOrig := centerPartition_full_annihilation_average α δ L hL hδ hsmall N g u hu hcut
  have h₀ (v : FreeFormDomain) : A₀ (T v) (T v)=((α⁻¹:ℝ):ℂ)*a₀ v v :=
    weightedFullAlphaAnnihilationForm_original_input unitConfigurationWeight unitConfigurationWeight_measurable
      1 (by norm_num) unitConfigurationWeight_bound unitConfigurationWeight_permutation α hα g v v
  have hR (v : FreeFormDomain) : AR (T v) (T v)=((α⁻¹:ℝ):ℂ)*aR v v :=
    weightedFullAlphaAnnihilationForm_original_input (centerPartitionFieldWeight α δ L)
      (centerPartitionFieldWeight_measurable α δ L hL) (centerPartitionWeightConstant*L⁻¹^2*α⁻¹^4)
      (centerPartitionFieldWeight_magnitude_nonneg α L)
      (centerPartitionFieldWeight_bound α δ L hL hδ hsmall) (centerPartitionFieldWeight_permutation α δ L) α hα g v v
  refine ⟨(hOrig.1.const_mul ((α⁻¹:ℝ):ℂ)).congr
    (ae_of_all _ (fun q => (h₀ (centerPartitionFormInput α L q u)).symm)),?_⟩
  calc
    _ = ∫ q : Spatial.EuclideanSpace3, ((α⁻¹:ℝ):ℂ)*a₀ (centerPartitionFormInput α L q u) (centerPartitionFormInput α L q u) :=
      integral_congr_ae (ae_of_all _ (fun q => h₀ (centerPartitionFormInput α L q u)))
    _ = ((α⁻¹:ℝ):ℂ)*(a₀ u u-aR u u) := by rw [integral_const_mul,hOrig.2]
    _ = A₀ (T u) (T u)-AR (T u) (T u) := by rw [h₀,hR,mul_sub]

end Spatial.Analysis

end
end
