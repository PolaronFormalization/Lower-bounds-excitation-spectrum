import ExcitationLowerBound.Center.Measure.CenterLiftObservableTonelli
import ExcitationLowerBound.Center.Partition.ConfigurationMultiplierOperatorDifference
import ExcitationLowerBound.Center.Partition.EmpiricalCenterWorkingIncrement
import StrongCoupling.Spatial.Energy.ConfigurationWeightedFieldTranslations

/-!
# Center Partition Field Weight
-/

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis
open Spatial.Bosons

def centerPartitionPairSupport (α δ : ℝ) (n : ℕ) : Set (Coordinates n × Spatial.EuclideanSpace3) :=
  {p | p.1 ∈ empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) δ ∧
    empiricalInsertCoordinates n p ∈ empiricalCenterTube (n+1) (Real.toNNReal ((α^2)⁻¹)) δ}

def centerPartitionConfigurationWeight (α δ L : ℝ) (n : ℕ)
    (p : Coordinates n × Spatial.EuclideanSpace3) : ℝ := by
  classical
  exact if p ∈ centerPartitionPairSupport α δ n then
    centerPartitionOverlapDefect L
      (collectiveCenter (scaledEmpiricalConfigurationMeasure α p.1))
      (collectiveCenter (scaledEmpiricalConfigurationMeasure α (empiricalInsertCoordinates n p))) else 0

theorem measurableSet_centerPartitionPairSupport (α δ : ℝ) (n : ℕ) :
    MeasurableSet (centerPartitionPairSupport α δ n) :=
  ((isOpen_empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) δ).measurableSet.preimage measurable_fst).inter
    ((isOpen_empiricalCenterTube (n+1) (Real.toNNReal ((α^2)⁻¹)) δ).measurableSet.preimage
      (continuous_empiricalInsertCoordinates n).measurable)

theorem measurable_centerPartitionConfigurationWeight (α δ L : ℝ) (hL : 0 < L) (n : ℕ) :
    Measurable (centerPartitionConfigurationWeight α δ L n) := by
  classical
  have h₀ : Measurable (fun p : Coordinates n × Spatial.EuclideanSpace3 =>
      collectiveCenter (scaledEmpiricalConfigurationMeasure α p.1)) :=
    (measurable_canonicalEmpiricalCenter α n).comp measurable_fst
  have h₁ : Measurable (fun p : Coordinates n × Spatial.EuclideanSpace3 =>
      collectiveCenter (scaledEmpiricalConfigurationMeasure α (empiricalInsertCoordinates n p))) :=
    (measurable_canonicalEmpiricalCenter α (n+1)).comp (continuous_empiricalInsertCoordinates n).measurable
  exact ((centerPartitionOverlapDefect_continuous L hL).measurable.comp (h₀.prodMk h₁)).piecewise
    (measurableSet_centerPartitionPairSupport α δ n) measurable_const

theorem centerPartitionConfigurationWeight_nonneg (α δ L : ℝ) (n : ℕ)
    (p : Coordinates n × Spatial.EuclideanSpace3) : 0 ≤ centerPartitionConfigurationWeight α δ L n p := by
  classical
  unfold centerPartitionConfigurationWeight
  split_ifs
  · exact centerPartitionOverlapDefect_nonneg _ _ _
  · exact le_rfl

theorem exists_centerPartitionConfigurationWeight_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (α δ L : ℝ) (n : ℕ), 0 < L →
      δ ≤ collectiveCenterWorkingRadius/4 → α⁻¹^2 < collectiveCenterWorkingRadius/4 →
      ∀ p : Coordinates n × Spatial.EuclideanSpace3,
        centerPartitionConfigurationWeight α δ L n p ≤ C*L⁻¹^2*α⁻¹^4 := by
  obtain ⟨A,hA,hdefect⟩ := exists_centerPartitionOverlapDefect_bound
  obtain ⟨B,hB,hinc⟩ := exists_empiricalCenter_working_increment_bound
  refine ⟨A*B^2,mul_pos hA (sq_pos_of_pos hB),?_⟩
  intro α δ L n hL hδ hα p
  classical
  by_cases hp : p ∈ centerPartitionPairSupport α δ n
  · have hY : p.1 ∈ empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) (collectiveCenterWorkingRadius/4) :=
      lt_of_lt_of_le hp.1 hδ
    have hb := hinc α n p.1 p.2 hY hα
    have hd := hdefect L hL
      (collectiveCenter (scaledEmpiricalConfigurationMeasure α p.1))
      (collectiveCenter (scaledEmpiricalConfigurationMeasure α (empiricalInsertCoordinates n p)))
    rw [norm_sub_rev] at hd
    have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB.le (sq_nonneg α⁻¹))).mpr hb
    have ht := mul_le_mul_of_nonneg_left hs (mul_nonneg hA.le (sq_nonneg L⁻¹))
    unfold centerPartitionConfigurationWeight
    rw [ite_eq_left hp]
    exact hd.trans (ht.trans_eq (by ring))
  · simp only [centerPartitionConfigurationWeight,ite_eq_right hp]
    positivity

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem configurationSectorPairKernel_ae_center_support (α δ : ℝ) (g : OneBoson)
    (n : ℕ) (u : Sector n) (v : Sector (n+1))
    (hu : ∀ᵐ Y ∂sectorMeasure n,
      Y ∉ empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) δ → (SpatialInteraction.physicalSector n u) Y=0)
    (hv : ∀ᵐ Z ∂sectorMeasure (n+1),
      Z ∉ empiricalCenterTube (n+1) (Real.toNNReal ((α^2)⁻¹)) δ → (SpatialInteraction.physicalSector (n+1) v) Z=0) :
    ∀ᵐ p : Coordinates n × Spatial.EuclideanSpace3 ∂(sectorMeasure n).prod (volume : Measure Spatial.EuclideanSpace3),
      p ∉ centerPartitionPairSupport α δ n → configurationSectorPairKernel g n u v p=0 := by
  have hLower := (Measure.quasiMeasurePreserving_fst (μ := sectorMeasure n)
    (ν := (volume : Measure Spatial.EuclideanSpace3))).ae hu
  have hmp : MeasurePreserving
      (fun p : Coordinates n × Spatial.EuclideanSpace3 => (splitCoordinates n 0).symm (p.2,p.1))
      ((sectorMeasure n).prod (volume : Measure Spatial.EuclideanSpace3)) (sectorMeasure (n+1)) :=
    (splitCoordinates_inverse_preserving n 0).comp (Measure.measurePreserving_swap)
  have hUpper := hmp.quasiMeasurePreserving.ae hv
  have hins (p : Coordinates n × Spatial.EuclideanSpace3) :
      (splitCoordinates n 0).symm (p.2,p.1)=empiricalInsertCoordinates n p := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [empiricalInsertCoordinates,Fin.cons_zero]
      exact insertCoordinate_same n 0 p.2 p.1
    · simp only [empiricalInsertCoordinates,Fin.cons_succ]
      simpa only [Fin.zero_succAbove] using insertCoordinate_succAbove n 0 p.2 p.1 j
  filter_upwards [hLower,hUpper] with p hU hV
  intro hp
  classical
  by_cases hY : p.1 ∈ empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) δ
  · have hZ : empiricalInsertCoordinates n p ∉ empiricalCenterTube (n+1) (Real.toNNReal ((α^2)⁻¹)) δ :=
      fun h => hp ⟨hY,h⟩
    have hvzero := hV (by rw [hins]; exact hZ)
    simp only [configurationSectorPairKernel,hvzero,mul_zero]
  · have huzero := hU hY
    simp only [configurationSectorPairKernel,huzero,zero_mul,star_zero]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem measurable_centerPartitionProfile_parameter {X : Type*} [MeasurableSpace X]
    (L : ℝ) (B : X → Spatial.EuclideanSpace3) (hB : Measurable B) :
    Measurable (fun p : Spatial.EuclideanSpace3 × X => electronLocalizationCoefficient L p.1 (B p.2)) := by
  have harg : Measurable (fun p : Spatial.EuclideanSpace3 × X => L⁻¹ • (B p.2-p.1)) :=
    ((hB.comp measurable_snd).sub measurable_fst).const_smul L⁻¹
  exact measurable_const.mul (electronLocalizationProfile_contDiff.continuous.measurable.comp harg)

theorem centerPartitionProfile_weighted_Fubini {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (L : ℝ) (hL : 0 < L)
    (B B' : X → Spatial.EuclideanSpace3) (hB : Measurable B) (hB' : Measurable B')
    (k : X → ℂ) (hk : Integrable k μ) :
    Integrable (fun p : Spatial.EuclideanSpace3 × X =>
      ((electronLocalizationCoefficient L p.1 (B p.2)*electronLocalizationCoefficient L p.1 (B' p.2):ℝ):ℂ)*k p.2)
      (volume.prod μ) ∧
    (∫ q : Spatial.EuclideanSpace3, ∫ x,
      ((electronLocalizationCoefficient L q (B x)*electronLocalizationCoefficient L q (B' x):ℝ):ℂ)*k x ∂μ) =
      ∫ x, ((1-centerPartitionOverlapDefect L (B x) (B' x):ℝ):ℂ)*k x ∂μ := by
  let J : Spatial.EuclideanSpace3 × X → ℂ := fun p =>
    ((electronLocalizationCoefficient L p.1 (B p.2)*electronLocalizationCoefficient L p.1 (B' p.2):ℝ):ℂ)*k p.2
  have hJ : AEStronglyMeasurable J (volume.prod μ) :=
    (Complex.continuous_ofReal.measurable.comp
      ((measurable_centerPartitionProfile_parameter L B hB).mul
        (measurable_centerPartitionProfile_parameter L B' hB'))).aestronglyMeasurable.mul
      hk.aestronglyMeasurable.comp_snd
  have hI (x : X) : Integrable (fun q : Spatial.EuclideanSpace3 => J (q,x)) volume :=
    ((centerPartitionProfile_overlap_identity L hL (B x) (B' x)).1.ofReal).mul_const (k x)
  have hpoint (x : X) : (∫ q : Spatial.EuclideanSpace3, ‖J (q,x)‖) ≤ ‖k x‖ := by
    have he : (fun q : Spatial.EuclideanSpace3 => ‖J (q,x)‖) = fun q =>
        |electronLocalizationCoefficient L q (B x)*electronLocalizationCoefficient L q (B' x)| *‖k x‖ := by
      funext q
      simp only [J,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    rw [he,integral_mul_const]
    have hb := mul_le_mul_of_nonneg_right
      (centerPartitionProfile_absolute_overlap L hL (B x) (B' x)).2 (norm_nonneg (k x))
    simpa only [one_mul] using hb
  have hNI : Integrable (fun x => ∫ q : Spatial.EuclideanSpace3, ‖J (q,x)‖) μ := by
    apply hk.norm.mono' hJ.norm.prod_swap.integral_prod_right'
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact hpoint x
  have hJI : Integrable J (volume.prod μ) :=
    (integrable_prod_iff' hJ).mpr ⟨ae_of_all μ hI,hNI⟩
  refine ⟨hJI,?_⟩
  calc
    _ = ∫ p : Spatial.EuclideanSpace3 × X, J p ∂volume.prod μ := (integral_prod J hJI).symm
    _ = ∫ x, ∫ q : Spatial.EuclideanSpace3, J (q,x) ∂volume ∂μ := integral_prod_symm J hJI
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro x
      change (∫ q : Spatial.EuclideanSpace3,
        ((electronLocalizationCoefficient L q (B x)*electronLocalizationCoefficient L q (B' x):ℝ):ℂ)*k x) = _
      rw [integral_mul_const,integral_complex_ofReal,(centerPartitionProfile_overlap_identity L hL (B x) (B' x)).2.2]
      rfl

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem centerPartition_sectorKernel_average (α δ L : ℝ) (hL : 0 < L)
    (hδ : δ ≤ collectiveCenterWorkingRadius/4) (hsmall : α⁻¹^2 < collectiveCenterWorkingRadius/4)
    (g : OneBoson) (n : ℕ) (u : Sector n) (v : Sector (n+1))
    (hu : ∀ᵐ Y ∂sectorMeasure n,
      Y ∉ empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) δ → (SpatialInteraction.physicalSector n u) Y=0)
    (hv : ∀ᵐ Z ∂sectorMeasure (n+1),
      Z ∉ empiricalCenterTube (n+1) (Real.toNNReal ((α^2)⁻¹)) δ → (SpatialInteraction.physicalSector (n+1) v) Z=0) :
    let μ := (sectorMeasure n).prod (volume : Measure Spatial.EuclideanSpace3)
    let B := fun p : Coordinates n × Spatial.EuclideanSpace3 => collectiveCenter (scaledEmpiricalConfigurationMeasure α p.1)
    let B' := fun p : Coordinates n × Spatial.EuclideanSpace3 =>
      collectiveCenter (scaledEmpiricalConfigurationMeasure α (empiricalInsertCoordinates n p))
    Integrable (fun p : Spatial.EuclideanSpace3 × (Coordinates n × Spatial.EuclideanSpace3) =>
      ((electronLocalizationCoefficient L p.1 (B p.2)*electronLocalizationCoefficient L p.1 (B' p.2):ℝ):ℂ)*
        configurationSectorPairKernel g n u v p.2) (volume.prod μ) ∧
    Integrable (fun p => (centerPartitionConfigurationWeight α δ L n p:ℂ)*configurationSectorPairKernel g n u v p) μ ∧
    (∫ q : Spatial.EuclideanSpace3, ∫ p,
      ((electronLocalizationCoefficient L q (B p)*electronLocalizationCoefficient L q (B' p):ℝ):ℂ)*
        configurationSectorPairKernel g n u v p ∂μ) =
      (∫ p, configurationSectorPairKernel g n u v p ∂μ)-
        (∫ p, (centerPartitionConfigurationWeight α δ L n p:ℂ)*configurationSectorPairKernel g n u v p ∂μ) := by
  let μ := (sectorMeasure n).prod (volume : Measure Spatial.EuclideanSpace3)
  let B := fun p : Coordinates n × Spatial.EuclideanSpace3 => collectiveCenter (scaledEmpiricalConfigurationMeasure α p.1)
  let B' := fun p : Coordinates n × Spatial.EuclideanSpace3 =>
    collectiveCenter (scaledEmpiricalConfigurationMeasure α (empiricalInsertCoordinates n p))
  let k := configurationSectorPairKernel g n u v
  have hB : Measurable B := (measurable_canonicalEmpiricalCenter α n).comp measurable_fst
  have hB' : Measurable B' := (measurable_canonicalEmpiricalCenter α (n+1)).comp
    (continuous_empiricalInsertCoordinates n).measurable
  have hk : Integrable k μ := configurationSectorPairKernel_integrable g n u v
  have hM := centerPartitionProfile_weighted_Fubini μ L hL B B' hB hB' k hk
  obtain ⟨C,hC,hbound⟩ := exists_centerPartitionConfigurationWeight_bound
  have hRI : Integrable (fun p => (centerPartitionConfigurationWeight α δ L n p:ℂ)*k p) μ := by
    apply hk.bdd_mul (c := C*L⁻¹^2*α⁻¹^4) (Complex.continuous_ofReal.measurable.comp
      (measurable_centerPartitionConfigurationWeight α δ L hL n)).aestronglyMeasurable
    apply ae_of_all
    intro p
    change ‖(centerPartitionConfigurationWeight α δ L n p:ℂ)‖ ≤ C*L⁻¹^2*α⁻¹^4
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (centerPartitionConfigurationWeight_nonneg _ _ _ _ _)]
    exact hbound α δ L n hL hδ hsmall p
  have hZero := configurationSectorPairKernel_ae_center_support α δ g n u v hu hv
  refine ⟨hM.1,hRI,hM.2.trans ?_⟩
  calc
    _ = ∫ p, k p-(centerPartitionConfigurationWeight α δ L n p:ℂ)*k p ∂μ := by
      apply integral_congr_ae
      filter_upwards [hZero] with p hpzero
      classical
      by_cases hp : p ∈ centerPartitionPairSupport α δ n
      · have he : centerPartitionConfigurationWeight α δ L n p=centerPartitionOverlapDefect L (B p) (B' p) := by
          simp only [centerPartitionConfigurationWeight,ite_eq_left hp]
          rfl
        rw [he,Complex.ofReal_sub,Complex.ofReal_one]
        ring
      · have hz : k p=0 := hpzero hp
        simp only [hz,mul_zero,sub_self]
    _ = _ := integral_sub hk hRI

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis
open Spatial.Bosons

theorem electronLocalizationCoefficient_center_translation (L : ℝ)
    (a b q : Spatial.EuclideanSpace3) :
    electronLocalizationCoefficient L q (b+a)=electronLocalizationCoefficient L (q-a) b := by
  have he : b+a-q=b-(q-a) := by abel
  simp only [electronLocalizationCoefficient,he]

theorem centerPartitionOverlapDefect_translation (L : ℝ) (a b b' : Spatial.EuclideanSpace3) :
    centerPartitionOverlapDefect L (b+a) (b'+a)=centerPartitionOverlapDefect L b b' := by
  unfold centerPartitionOverlapDefect
  simp_rw [electronLocalizationCoefficient_center_translation]
  exact congrArg (fun r : ℝ => (1/2)*r)
    ((measurePreserving_sub_right (volume : Measure Spatial.EuclideanSpace3) a).integral_comp
      (Homeomorph.subRight a).measurableEmbedding
      (fun q : Spatial.EuclideanSpace3 =>
        (electronLocalizationCoefficient L q b-electronLocalizationCoefficient L q b')^2))

theorem centerPartitionPairSupport_permutation {n : ℕ} (α δ : ℝ)
    (Y : Coordinates n) (y : Spatial.EuclideanSpace3) (τ : Equiv.Perm (Fin n)) :
    (Y ∘ τ,y) ∈ centerPartitionPairSupport α δ n ↔ (Y,y) ∈ centerPartitionPairSupport α δ n := by
  simp only [centerPartitionPairSupport,empiricalCenterTube,Set.mem_ofPred_eq,
    empiricalConfigurationMeasure_insert,empiricalConfigurationMeasure_permutation]

theorem centerPartitionConfigurationWeight_permutation {n : ℕ} (α δ L : ℝ)
    (Y : Coordinates n) (y : Spatial.EuclideanSpace3) (τ : Equiv.Perm (Fin n)) :
    centerPartitionConfigurationWeight α δ L n (Y ∘ τ,y)=centerPartitionConfigurationWeight α δ L n (Y,y) := by
  classical
  unfold centerPartitionConfigurationWeight
  simp only [centerPartitionPairSupport_permutation]
  split_ifs
  · simp only [scaledEmpiricalConfigurationMeasure,empiricalConfigurationMeasure_insert,
      empiricalConfigurationMeasure_permutation]
  · rfl

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis
open Spatial.Bosons

theorem empiricalInsertCoordinates_translate (n : ℕ) (Y : Coordinates n)
    (y a : Spatial.EuclideanSpace3) :
    empiricalInsertCoordinates n ((fun i => Y i+a),y+a)=
      fun i => empiricalInsertCoordinates n (Y,y) i+a := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem centerPartitionPairSupport_translation {n : ℕ} (α δ : ℝ)
    (Y : Coordinates n) (y a : Spatial.EuclideanSpace3) :
    ((fun i => Y i+a),y+a) ∈ centerPartitionPairSupport α δ n ↔
      (Y,y) ∈ centerPartitionPairSupport α δ n := by
  change ((fun i => Y i+a) ∈ empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) δ ∧
    empiricalInsertCoordinates n ((fun i => Y i+a),y+a) ∈
      empiricalCenterTube (n+1) (Real.toNNReal ((α^2)⁻¹)) δ) ↔ _
  rw [empiricalInsertCoordinates_translate,empiricalCenterTube_translation,empiricalCenterTube_translation]
  rfl

theorem centerPartitionConfigurationWeight_translation {n : ℕ} (α δ L : ℝ)
    (hδ : δ ≤ collectiveCenterTubeRadius) (Y : Coordinates n) (y a : Spatial.EuclideanSpace3) :
    centerPartitionConfigurationWeight α δ L n ((fun i => Y i+a),y+a)=
      centerPartitionConfigurationWeight α δ L n (Y,y) := by
  classical
  let c := Real.toNNReal ((α^2)⁻¹)
  by_cases hp : (Y,y) ∈ centerPartitionPairSupport α δ n
  · have hpa := (centerPartitionPairSupport_translation α δ Y y a).mpr hp
    have hTube : empiricalConfigurationMeasure c Y ∈ collectiveCenterTube :=
      ⟨inferInstance,hp.1.trans_le hδ⟩
    have hTube' : empiricalConfigurationMeasure c (empiricalInsertCoordinates n (Y,y)) ∈ collectiveCenterTube :=
      ⟨inferInstance,hp.2.trans_le hδ⟩
    have h₀ : collectiveCenter (empiricalConfigurationMeasure c (fun i => Y i+a))=
        collectiveCenter (empiricalConfigurationMeasure c Y)+a := by
      rw [empiricalConfigurationMeasure_translation]
      exact collectiveCenter_translate _ hTube a
    have h₁ : collectiveCenter (empiricalConfigurationMeasure c
        (empiricalInsertCoordinates n ((fun i => Y i+a),y+a)))=
        collectiveCenter (empiricalConfigurationMeasure c (empiricalInsertCoordinates n (Y,y)))+a := by
      rw [empiricalInsertCoordinates_translate,empiricalConfigurationMeasure_translation]
      exact collectiveCenter_translate _ hTube' a
    unfold centerPartitionConfigurationWeight
    rw [ite_eq_left hpa,ite_eq_left hp]
    change centerPartitionOverlapDefect L
      (collectiveCenter (empiricalConfigurationMeasure c (fun i => Y i+a)))
      (collectiveCenter (empiricalConfigurationMeasure c (empiricalInsertCoordinates n ((fun i => Y i+a),y+a)))) = _
    rw [h₀,h₁,centerPartitionOverlapDefect_translation]
    rfl
  · have hpa : ((fun i => Y i+a),y+a) ∉ centerPartitionPairSupport α δ n :=
      fun h => hp ((centerPartitionPairSupport_translation α δ Y y a).mp h)
    simp only [centerPartitionConfigurationWeight,ite_eq_right hp,ite_eq_right hpa]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis
open Spatial.Bosons

def centerPartitionFieldWeight (α δ L : ℝ) : ∀ n, Coordinates (n+1) → ℂ :=
  configurationWeightProfile (fun n p => (centerPartitionConfigurationWeight α δ L n p:ℂ))

theorem centerPartitionFieldWeight_measurable (α δ L : ℝ) (hL : 0 < L) (n : ℕ) :
    Measurable (centerPartitionFieldWeight α δ L n) :=
  configurationWeightProfile_measurable _
    (fun n => Complex.continuous_ofReal.measurable.comp (measurable_centerPartitionConfigurationWeight α δ L hL n)) n

theorem centerPartitionFieldWeight_permutation (α δ L : ℝ) (n : ℕ)
    (τ : Equiv.Perm (Fin n)) (K : Coordinates (n+1)) :
    centerPartitionFieldWeight α δ L n (coordinatePermutation (n+1) (extendSpectator n τ) K)=
      centerPartitionFieldWeight α δ L n K :=
  configurationWeightProfile_permutation _
    (fun n τ Y y => congrArg Complex.ofReal (centerPartitionConfigurationWeight_permutation α δ L Y y τ)) n τ K

theorem centerPartitionFieldWeight_translation (α δ L : ℝ) (hδ : δ ≤ collectiveCenterTubeRadius)
    (n : ℕ) (a : Spatial.EuclideanSpace3) (K : Coordinates (n+1)) :
    centerPartitionFieldWeight α δ L n (configurationShift (n+1) a K)=centerPartitionFieldWeight α δ L n K :=
  configurationWeightProfile_translation _
    (fun n a Y y => congrArg Complex.ofReal (centerPartitionConfigurationWeight_translation α δ L hδ Y y a)) n a K

def centerPartitionWeightConstant : ℝ := Classical.choose exists_centerPartitionConfigurationWeight_bound

theorem centerPartitionWeightConstant_pos : 0 < centerPartitionWeightConstant :=
  (Classical.choose_spec exists_centerPartitionConfigurationWeight_bound).1

theorem centerPartitionFieldWeight_bound (α δ L : ℝ) (hL : 0 < L)
    (hδ : δ ≤ collectiveCenterWorkingRadius/4) (hα : α⁻¹^2 < collectiveCenterWorkingRadius/4) (n : ℕ) :
    ∀ᵐ K ∂sectorMeasure (n+1), ‖centerPartitionFieldWeight α δ L n K‖ ≤
      centerPartitionWeightConstant*L⁻¹^2*α⁻¹^4 := by
  apply configurationWeightProfile_bound
  intro k
  apply ae_of_all
  intro p
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (centerPartitionConfigurationWeight_nonneg _ _ _ _ _)]
  exact (Classical.choose_spec exists_centerPartitionConfigurationWeight_bound).2 α δ L k hL hδ hα p

end Spatial.Analysis

end
end
