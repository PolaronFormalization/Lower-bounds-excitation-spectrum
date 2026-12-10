import ExcitationLowerBound.Center.Measure.CenterResponseCovariance
import ExcitationLowerBound.Center.Measure.EmpiricalCenterScoreMap
import ExcitationLowerBound.Center.Partition.ConfigurationMultiplierOperatorDifference
import ExcitationLowerBound.Envelope.ConfigurationFullFieldSlices
import ExcitationLowerBound.Ground.Preparation.NumberCutoffFormLift
import ExcitationLowerBound.Tube.Partition.RealConfigurationKernel
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Energy.BoundedFormEvaluation
import StrongCoupling.Spatial.Energy.ConfigurationWeightedFieldTranslations

/-!
# Center Partition Full Pairing Slices
-/

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis
open Spatial.Bosons

theorem centerPartitionFockMultiplier_lipschitz (α L : ℝ) :
    LipschitzWith ⟨centerPartitionSlopeBound α L,(centerPartition_bounds α L).2.1⟩
      (centerPartitionFockMultiplier α L) := by
  let m := fun q n Y => (centerPartitionCoefficient α L q n Y:ℂ)
  have hm (q : Spatial.EuclideanSpace3) (n : ℕ) : Measurable (m q n) :=
    Complex.continuous_ofReal.measurable.comp (centerPartitionCoefficient_measurable α L q n)
  have hb (q : Spatial.EuclideanSpace3) (n : ℕ) (Y : Coordinates n) : ‖m q n Y‖ ≤ centerPartitionUniformBound α L := by
    simpa only [m,Complex.norm_real,Real.norm_eq_abs] using (centerPartition_bounds α L).2.2.1 q n Y
  have hp (q : Spatial.EuclideanSpace3) (n : ℕ) (τ : Equiv.Perm (Fin n)) (Y : Coordinates n) :
      m q n (fun i => Y (τ i))=m q n Y := congrArg Complex.ofReal (centerPartitionCoefficient_permutation α L q n τ Y)
  have hd (q r : Spatial.EuclideanSpace3) (n : ℕ) (Y : Coordinates n) :
      ‖m q n Y-m r n Y‖ ≤ centerPartitionSlopeBound α L*dist q r := by
    change ‖(centerPartitionCoefficient α L q n Y:ℂ)-(centerPartitionCoefficient α L r n Y:ℂ)‖ ≤ _
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact (centerPartition_bounds α L).2.2.2 q r n Y
  apply LipschitzWith.of_dist_le_mul
  intro q r
  rw [dist_eq_norm]
  change ‖centerPartitionFockMultiplier α L q-centerPartitionFockMultiplier α L r‖ ≤ centerPartitionSlopeBound α L*dist q r
  exact fockSpatialMultiplier_sub_norm_le (m q) (m r) (hm q) (hm r)
    (centerPartitionUniformBound α L) (centerPartitionUniformBound α L) (centerPartitionSlopeBound α L*dist q r)
    (centerPartition_bounds α L).1 (centerPartition_bounds α L).1
    (mul_nonneg (centerPartition_bounds α L).2.1 dist_nonneg) (hb q) (hb r) (hp q) (hp r) (hd q r)

theorem centerPartitionFockMultiplier_continuous (α L : ℝ) : Continuous (centerPartitionFockMultiplier α L) :=
  (centerPartitionFockMultiplier_lipschitz α L).continuous

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem unshiftedNumberGraphFamily_centerPartition_ae (α L : ℝ) (q : Spatial.EuclideanSpace3) (u : FreeFormDomain) :
    unshiftedNumberGraphFamily (centerPartitionFormInput α L q u) =ᵐ[volume]
      fun x => centerPartitionPhononFormInput α L q (unshiftedNumberGraphFamily u x) := by
  have hU := unshiftedNumberGraphFamily_embedding_ae u
  have hV := unshiftedNumberGraphFamily_embedding_ae (centerPartitionFormInput α L q u)
  have hM := amplify_ae (volume : Measure Spatial.EuclideanSpace3) (centerPartitionFockMultiplier α L q) u.val
  filter_upwards [hU,hV,hM] with x hx hy hm
  apply Subtype.ext
  have he : numberDomainEmbedding (1/2) (by norm_num)
      (unshiftedNumberGraphFamily (centerPartitionFormInput α L q u) x)=
      numberDomainEmbedding (1/2) (by norm_num)
        (centerPartitionPhononFormInput α L q (unshiftedNumberGraphFamily u x)) := by
    calc
      _ = (centerPartitionFormInput α L q u).val x := hy
      _ = centerPartitionFockMultiplier α L q (u.val x) := hm
      _ = centerPartitionFockMultiplier α L q
          (numberDomainEmbedding (1/2) (by norm_num) (unshiftedNumberGraphFamily u x)) := congrArg _ hx.symm
      _ = _ := (centerPartitionPhononFormInput_embedding α L q _).symm
  rw [numberDomainEmbedding_apply,numberDomainEmbedding_apply] at he
  change (unshiftedNumberGraphFamily (centerPartitionFormInput α L q u) x).val=
    (centerPartitionPhononFormInput α L q (unshiftedNumberGraphFamily u x)).val at he
  exact he

theorem unshiftedNumberGraphFamily_fixed_ae (T : BosonicFockSpace →L[ℂ] BosonicFockSpace)
    (u : FreeFormDomain) (hfix : amplify (volume : Measure Spatial.EuclideanSpace3) T u.val=u.val) :
    ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      T (numberDomainEmbedding (1/2) (by norm_num) (unshiftedNumberGraphFamily u x))=
        numberDomainEmbedding (1/2) (by norm_num) (unshiftedNumberGraphFamily u x) := by
  have hU := unshiftedNumberGraphFamily_embedding_ae u
  have hT := amplify_ae (volume : Measure Spatial.EuclideanSpace3) T u.val
  rw [hfix] at hT
  filter_upwards [hU,hT] with x hx ht
  rw [hx]
  exact ht.symm

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem jointConfigurationKernel_ext (U V : ElectronPhononSpace)
    (h : ∀ n, jointConfigurationKernel U n=jointConfigurationKernel V n) : U=V := by
  apply (electronBosonUnitary.symm).injective
  apply lp.ext
  funext n
  apply (physicalSectorKernel n).injective
  apply Subtype.ext
  exact h n

theorem jointConfigurationSupported_centerProjection (α δ : ℝ) (U : ElectronPhononSpace)
    (hu : JointConfigurationSupported U
      {c | empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c < δ}) :
    amplify (volume : Measure Spatial.EuclideanSpace3) (centerTubeFockProjection α δ) U=U := by
  apply jointConfigurationKernel_ext
  intro n
  apply Lp.ext
  have hP := jointConfigurationKernel_realConfiguration (centerTubeSymbol α δ) (centerTubeSymbol_measurable α δ)
    (centerTubeSymbol_bound α δ) (centerTubeSymbol_permutation α δ) U n
  have hS : ∀ᵐ Y ∂sectorMeasure n,
      Y ∉ empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) δ → jointConfigurationKernel U n Y=0 := hu n
  filter_upwards [hP,hS] with Y hY hS
  change jointConfigurationKernel (amplify volume (centerTubeFockProjection α δ) U) n Y=jointConfigurationKernel U n Y
  apply hY.trans
  classical
  by_cases hTube : Y ∈ empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) δ
  · simp only [centerTubeSymbol,ite_eq_left hTube,Complex.ofReal_one,one_smul]
  · rw [hS hTube]
    simp only [smul_zero]

theorem unshiftedNumberGraphFamily_centerTube_ae (α δ : ℝ) (u : FreeFormDomain)
    (hu : JointConfigurationSupported u.val
      {c | empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c < δ}) :
    ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      numberDomainEmbedding (1/2) (by norm_num) (unshiftedNumberGraphFamily u x) ∈ centerTubeFockSpace α δ := by
  have hfix := jointConfigurationSupported_centerProjection α δ u.val hu
  filter_upwards [unshiftedNumberGraphFamily_fixed_ae (centerTubeFockProjection α δ) u hfix] with x hx
  exact (mem_centerTubeFockSpace α δ _).mpr hx

theorem unshiftedNumberGraphFamily_cutoff_ae (u : FreeFormDomain) (N : ℕ)
    (hcut : amplify (volume : Measure Spatial.EuclideanSpace3) (cutoff Sector N) u.val=u.val) :
    ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      cutoff Sector N (numberDomainEmbedding (1/2) (by norm_num) (unshiftedNumberGraphFamily u x))=
        numberDomainEmbedding (1/2) (by norm_num) (unshiftedNumberGraphFamily u x) :=
  unshiftedNumberGraphFamily_fixed_ae (cutoff Sector N) u hcut

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons

theorem centerPartitionFockMultiplier_cutoff (α L : ℝ) (q : Spatial.EuclideanSpace3)
    (N : ℕ) (u : BosonicFockSpace) :
    centerPartitionFockMultiplier α L q (cutoff Sector N u)=cutoff Sector N (centerPartitionFockMultiplier α L q u) := by
  apply lp.ext
  funext n
  rw [centerPartitionFockMultiplier_sector,cutoff_apply,cutoff_apply]
  split_ifs
  · rfl
  · exact map_zero _

theorem centerPartitionPhononFormInput_cutoff (α L : ℝ) (q : Spatial.EuclideanSpace3)
    (N : ℕ) (u : PhononNumberFormGraph)
    (hcut : cutoff Sector N (numberDomainEmbedding (1/2) (by norm_num) u)=numberDomainEmbedding (1/2) (by norm_num) u) :
    cutoff Sector N (numberDomainEmbedding (1/2) (by norm_num) (centerPartitionPhononFormInput α L q u))=
      numberDomainEmbedding (1/2) (by norm_num) (centerPartitionPhononFormInput α L q u) := by
  rw [centerPartitionPhononFormInput_embedding,←centerPartitionFockMultiplier_cutoff,hcut]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

def centerPartitionCutoffFamily (α L : ℝ) (N : ℕ)
    (p : Spatial.EuclideanSpace3 × BosonicFockSpace) : PhononNumberFormGraph :=
  numberCutoffFormLift N (centerPartitionFockMultiplier α L p.1 p.2)

theorem centerPartitionCutoffFamily_continuous (α L : ℝ) (N : ℕ) :
    Continuous (centerPartitionCutoffFamily α L N) :=
  (numberCutoffFormLift N).continuous.comp
    (((centerPartitionFockMultiplier_continuous α L).comp continuous_fst).clm_apply continuous_snd)

theorem centerPartitionCutoffFamily_stronglyMeasurable (α L : ℝ) (N : ℕ) (U : ElectronPhononSpace) :
    StronglyMeasurable (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      centerPartitionCutoffFamily α L N (p.1,U p.2)) := by
  have hpair : StronglyMeasurable (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 => (p.1,U p.2)) :=
    continuous_fst.stronglyMeasurable.prodMk ((Lp.stronglyMeasurable U).comp_measurable measurable_snd)
  exact (centerPartitionCutoffFamily_continuous α L N).comp_stronglyMeasurable hpair

theorem centerPartitionCutoffFamily_embedding (α L : ℝ) (N : ℕ)
    (p : Spatial.EuclideanSpace3 × BosonicFockSpace) :
    numberDomainEmbedding (1/2) (by norm_num) (centerPartitionCutoffFamily α L N p)=
      cutoff Sector N (centerPartitionFockMultiplier α L p.1 p.2) :=
  numberCutoffFormLift_embedding N _

theorem centerPartitionCutoffFamily_norm_bound (α L : ℝ) (N : ℕ)
    (p : Spatial.EuclideanSpace3 × BosonicFockSpace) :
    ‖centerPartitionCutoffFamily α L N p‖ ≤ Real.sqrt (N+1 : ℕ)*‖centerPartitionFockMultiplier α L p.1 p.2‖ :=
  numberCutoffFormLift_bound N _

theorem centerPartitionCutoffFamily_embedding_norm_bound (α L : ℝ) (N : ℕ)
    (p : Spatial.EuclideanSpace3 × BosonicFockSpace) :
    ‖numberDomainEmbedding (1/2) (by norm_num) (centerPartitionCutoffFamily α L N p)‖ ≤
      ‖centerPartitionFockMultiplier α L p.1 p.2‖ := by
  rw [centerPartitionCutoffFamily_embedding]
  exact cutoff_norm_le _ _ _

theorem centerPartitionCutoffFamily_eq (α L : ℝ) (N : ℕ) (q : Spatial.EuclideanSpace3)
    (u : PhononNumberFormGraph)
    (hcut : cutoff Sector N (numberDomainEmbedding (1/2) (by norm_num) u)=numberDomainEmbedding (1/2) (by norm_num) u) :
    centerPartitionCutoffFamily α L N (q,numberDomainEmbedding (1/2) (by norm_num) u)=centerPartitionPhononFormInput α L q u := by
  have he := numberCutoffFormLift_of_cutoff N (centerPartitionPhononFormInput α L q u)
    (centerPartitionPhononFormInput_cutoff α L q N u hcut)
  rw [centerPartitionPhononFormInput_embedding] at he
  exact he

theorem unshiftedNumberGraphFamily_centerPartition_cutoff_ae (α L : ℝ) (N : ℕ) (u : FreeFormDomain)
    (hcut : amplify (volume : Measure Spatial.EuclideanSpace3) (cutoff Sector N) u.val=u.val) :
    ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), ∀ q : Spatial.EuclideanSpace3,
      centerPartitionCutoffFamily α L N (q,u.val x)=centerPartitionPhononFormInput α L q (unshiftedNumberGraphFamily u x) := by
  filter_upwards [unshiftedNumberGraphFamily_embedding_ae u,unshiftedNumberGraphFamily_cutoff_ae u N hcut] with x hx hc
  intro q
  rw [←hx]
  exact centerPartitionCutoffFamily_eq α L N q _ hc

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

def centerPartitionJointAnnihilation (α L : ℝ) (N : ℕ) (g : OneBoson) (U : ElectronPhononSpace)
    (p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3) : ℂ :=
  let v := centerPartitionCutoffFamily α L N (p.1,U p.2)
  ⟪numberDomainEmbedding (1/2) (by norm_num) v,
    configurationWeightedAnnihilationHalfMap unitConfigurationWeight unitConfigurationWeight_measurable
      (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation (StrongCoupling.Analysis.Sobolev.lpTranslation 2 p.2 g) v⟫_ℂ

theorem centerPartitionJointAnnihilation_stronglyMeasurable (α L : ℝ) (N : ℕ) (g : OneBoson) (U : ElectronPhononSpace) :
    StronglyMeasurable (centerPartitionJointAnnihilation α L N g U) := by
  have hV := centerPartitionCutoffFamily_stronglyMeasurable α L N U
  have hG : StronglyMeasurable (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 => StrongCoupling.Analysis.Sobolev.lpTranslation 2 p.2 g) :=
    (StrongCoupling.Analysis.Sobolev.continuous_lpTranslation_orbit 2 (by norm_num) g).stronglyMeasurable.comp_measurable measurable_snd
  have hA := (configurationWeightedAnnihilation_jointContinuous unitConfigurationWeight unitConfigurationWeight_measurable
    unitConfigurationWeight_bound unitConfigurationWeight_permutation (by norm_num : (0:ℝ) ≤ 1)).comp_stronglyMeasurable
      (hG.prodMk hV)
  exact ((numberDomainEmbedding (1/2) (by norm_num)).continuous.comp_stronglyMeasurable hV).inner hA

theorem centerPartitionJointAnnihilation_norm_bound (α L : ℝ) (N : ℕ) (g : OneBoson) (U : ElectronPhononSpace)
    (p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3) :
    ‖centerPartitionJointAnnihilation α L N g U p‖ ≤
      (‖g‖*Real.sqrt (N+1 : ℕ))*‖centerPartitionFockMultiplier α L p.1 (U p.2)‖^2 := by
  let v := centerPartitionCutoffFamily α L N (p.1,U p.2)
  let W := centerPartitionFockMultiplier α L p.1 (U p.2)
  let A := configurationWeightedAnnihilationHalfMap unitConfigurationWeight unitConfigurationWeight_measurable
    (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation (StrongCoupling.Analysis.Sobolev.lpTranslation 2 p.2 g)
  have hOp : ‖A‖ ≤ ‖g‖ := by
    have hb := configurationWeightedAnnihilationHalfMap_norm unitConfigurationWeight unitConfigurationWeight_measurable
      (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation (StrongCoupling.Analysis.Sobolev.lpTranslation 2 p.2 g)
    simpa only [LinearIsometry.norm_map,mul_one] using hb
  have hA : ‖A v‖ ≤ ‖g‖*‖v‖ := (A.le_opNorm v).trans (mul_le_mul_of_nonneg_right hOp (norm_nonneg v))
  have hEmb : ‖numberDomainEmbedding (1/2) (by norm_num) v‖ ≤ ‖W‖ :=
    centerPartitionCutoffFamily_embedding_norm_bound α L N (p.1,U p.2)
  have hV : ‖v‖ ≤ Real.sqrt (N+1 : ℕ)*‖W‖ := centerPartitionCutoffFamily_norm_bound α L N (p.1,U p.2)
  calc
    _ ≤ ‖numberDomainEmbedding (1/2) (by norm_num) v‖*‖A v‖ := norm_inner_le_norm _ _
    _ ≤ ‖W‖*(‖g‖*‖v‖) := mul_le_mul hEmb hA (norm_nonneg _) (norm_nonneg W)
    _ ≤ ‖W‖*(‖g‖*(Real.sqrt (N+1 : ℕ)*‖W‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV (norm_nonneg g)) (norm_nonneg W)
    _ = _ := by ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem centerPartitionFockMultiplier_norm_average (α L : ℝ) (hL : 0 < L) (u : BosonicFockSpace) :
    Integrable (fun q : Spatial.EuclideanSpace3 => ‖centerPartitionFockMultiplier α L q u‖^2) volume ∧
      (∫ q : Spatial.EuclideanSpace3, ‖centerPartitionFockMultiplier α L q u‖^2)=‖u‖^2 := by
  let γ := StrongCoupling.Analysis.Sobolev.Test.toLp 2 electronLocalizationTest
  have hγ : ‖γ‖=1 := electronLocalizationTest_L2_norm
  have hn (v : BosonicFockSpace) : ‖tensorEmbedding (volume : Measure Spatial.EuclideanSpace3) γ v‖=‖v‖ := by
    rw [tensorEmbedding_apply,simpleTensor_norm,hγ,one_mul]
  have hFull := centerPartitionMultiplier_norm_average α L hL (tensorEmbedding volume γ u)
  have he (q : Spatial.EuclideanSpace3) :
      ‖centerPartitionMultiplier α L q (tensorEmbedding volume γ u)‖^2=‖centerPartitionFockMultiplier α L q u‖^2 := by
    rw [←centerPartitionFockMultiplier_amplify,amplify_tensor,hn]
  refine ⟨hFull.1.congr (ae_of_all _ he),?_⟩
  calc
    _ = ∫ q : Spatial.EuclideanSpace3, ‖centerPartitionMultiplier α L q (tensorEmbedding volume γ u)‖^2 :=
      integral_congr_ae (ae_of_all _ (fun q => (he q).symm))
    _ = ‖tensorEmbedding (volume : Measure Spatial.EuclideanSpace3) γ u‖^2 := hFull.2
    _ = ‖u‖^2 := by rw [hn]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem centerPartitionJointAnnihilation_integrable (α L : ℝ) (hL : 0 < L)
    (N : ℕ) (g : OneBoson) (U : ElectronPhononSpace) :
    Integrable (centerPartitionJointAnnihilation α L N g U)
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) := by
  let J := centerPartitionJointAnnihilation α L N g U
  let D : ℝ := ‖g‖*Real.sqrt (N+1 : ℕ)
  have hJ : AEStronglyMeasurable J ((volume : Measure Spatial.EuclideanSpace3).prod volume) :=
    (centerPartitionJointAnnihilation_stronglyMeasurable α L N g U).aestronglyMeasurable
  have hMaj (x : Spatial.EuclideanSpace3) :
      Integrable (fun q : Spatial.EuclideanSpace3 => D*‖centerPartitionFockMultiplier α L q (U x)‖^2) volume :=
    (centerPartitionFockMultiplier_norm_average α L hL (U x)).1.const_mul D
  have hi (x : Spatial.EuclideanSpace3) : Integrable (fun q : Spatial.EuclideanSpace3 => J (q,x)) volume := by
    have hsec : AEStronglyMeasurable (fun q : Spatial.EuclideanSpace3 => J (q,x)) volume :=
      ((centerPartitionJointAnnihilation_stronglyMeasurable α L N g U).comp_measurable
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    exact (hMaj x).mono' hsec (ae_of_all volume (fun q => centerPartitionJointAnnihilation_norm_bound α L N g U (q,x)))
  have hpoint (x : Spatial.EuclideanSpace3) : (∫ q : Spatial.EuclideanSpace3, ‖J (q,x)‖) ≤ D*‖U x‖^2 := by
    calc
      _ ≤ ∫ q : Spatial.EuclideanSpace3, D*‖centerPartitionFockMultiplier α L q (U x)‖^2 :=
        integral_mono (hi x).norm (hMaj x) (fun q => centerPartitionJointAnnihilation_norm_bound α L N g U (q,x))
      _ = _ := by rw [integral_const_mul,(centerPartitionFockMultiplier_norm_average α L hL (U x)).2]
  have hBase := ((Lp.memLp U).integrable_norm_pow (p := 2) (by norm_num)).const_mul D
  have hNI : Integrable (fun x : Spatial.EuclideanSpace3 => ∫ q : Spatial.EuclideanSpace3, ‖J (q,x)‖) volume := by
    apply hBase.mono' hJ.norm.prod_swap.integral_prod_right'
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact hpoint x
  exact (integrable_prod_iff' hJ).mpr ⟨ae_of_all volume hi,hNI⟩

theorem centerPartitionJointAnnihilation_Fubini (α L : ℝ) (hL : 0 < L)
    (N : ℕ) (g : OneBoson) (U : ElectronPhononSpace) :
    (∫ q : Spatial.EuclideanSpace3, ∫ x : Spatial.EuclideanSpace3,
      centerPartitionJointAnnihilation α L N g U (q,x)) =
      ∫ x : Spatial.EuclideanSpace3, ∫ q : Spatial.EuclideanSpace3,
        centerPartitionJointAnnihilation α L N g U (q,x) := by
  have hi := centerPartitionJointAnnihilation_integrable α L hL N g U
  exact (integral_prod _ hi).symm.trans (integral_prod_symm _ hi)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

theorem centerPartition_full_pairing_joint (α L : ℝ) (N : ℕ) (g : OneBoson) (u : FreeFormDomain)
    (hcut : amplify (volume : Measure Spatial.EuclideanSpace3) (cutoff Sector N) u.val=u.val)
    (q : Spatial.EuclideanSpace3) :
    weightedFullAnnihilationForm unitConfigurationWeight unitConfigurationWeight_measurable
      (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation g
      (centerPartitionFormInput α L q u) (centerPartitionFormInput α L q u)=
      ∫ x : Spatial.EuclideanSpace3, centerPartitionJointAnnihilation α L N g u.val (q,x) := by
  have hS := weightedFullAnnihilationForm_slices unitConfigurationWeight unitConfigurationWeight_measurable
    (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation g (centerPartitionFormInput α L q u)
  apply hS.2.trans
  apply integral_congr_ae
  filter_upwards [unshiftedNumberGraphFamily_centerPartition_ae α L q u,
    unshiftedNumberGraphFamily_centerPartition_cutoff_ae α L N u hcut] with x hloc hcan
  have he : unshiftedNumberGraphFamily (centerPartitionFormInput α L q u) x=
      centerPartitionCutoffFamily α L N (q,u.val x) := hloc.trans (hcan q).symm
  exact congrArg (fun v : PhononNumberFormGraph =>
    ⟪numberDomainEmbedding (1/2) (by norm_num) v,
      configurationWeightedAnnihilationHalfMap unitConfigurationWeight unitConfigurationWeight_measurable
        (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) v⟫_ℂ) he

end Spatial.Analysis

end
end
