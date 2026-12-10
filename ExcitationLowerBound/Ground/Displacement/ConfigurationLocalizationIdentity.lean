import ExcitationLowerBound.Center.Measure.BochnerDiagonalGraphs
import ExcitationLowerBound.Ground.Displacement.NumberProfileConstantFieldLocalization
import ExcitationLowerBound.Ground.Preparation.PhysicalAlphaGraphNorms
import ExcitationLowerBound.Tube.Partition.PhysicalFiberGraphWindowBound
import ExcitationLowerBound.Tube.Partition.RealConfigurationKernel
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Basic

/-!
# Configuration Localization Identity
-/

section

noncomputable section
open MeasureTheory
namespace Spatial.Bosons
open Spatial.Analysis
variable (χ η : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1) (hη : ∀ t, |η t| ≤ 1)
  (hpart : ∀ t, χ t^2+η t^2=1) (M : ℝ)

include hpart in
/-- Exact native Fock norm partition, including the scalar vacuum. -/
theorem numberProfile_partition_norm (u : BosonicFockSpace) :
    ‖numberProfileMultiplier χ hχ M u‖^2+‖numberProfileMultiplier η hη M u‖^2=‖u‖^2 := by
  apply fock_real_partition_norm_sq (fun n _ => χ ((n:ℝ)/M)) (fun n _ => η ((n:ℝ)/M))
  · exact fun n => ae_of_all _ (fun _ => hpart ((n:ℝ)/M))
  · exact realConfigurationMultiplier_kernel _ _ _ _ u
  · exact realConfigurationMultiplier_kernel _ _ _ _ u

include hpart in
/-- The same partition on the original full physical Hilbert space. -/
theorem numberProfile_full_partition_norm (u : ElectronPhononSpace) :
    ‖amplify volume (numberProfileMultiplier χ hχ M) u‖^2+
      ‖amplify volume (numberProfileMultiplier η hη M) u‖^2=‖u‖^2 :=
  amplify_partition_norm_sq _ _ (numberProfile_partition_norm χ η hχ hη hpart M) u

/-- Native retained-mass tail bound, in terms of original unshifted Nhalf. -/
theorem numberProfile_complement_mass (hM : 1 ≤ M)
    (hzero : ∀ t : ℝ, t ≤ 1/2 → η t=0) (u : PhononNumberFormGraph) :
    ‖numberProfileMultiplier η hη M (numberDomainEmbedding (1/2) (by norm_num) u)‖^2 ≤
      (2/M)*‖numberHalfMap u‖^2 := by
  have hp : 0 < M := lt_of_lt_of_le zero_lt_one hM
  let v := numberDomainEmbedding (1/2) (by norm_num) u
  have hn : Summable (fun n : ℕ => (n:ℝ)*‖v n‖^2) :=
    (phononNumberHalf_domain_iff v).mp (numberHalfWeightedInput u).property
  have hv : Summable (fun n => ‖numberProfileMultiplier η hη M v n‖^2) :=
    (memℓp_two_iff_sq _).mp (lp.memℓp (numberProfileMultiplier η hη M v))
  rw [lp_norm_sq,numberHalfMap_norm_sq,← tsum_mul_left]
  apply Summable.tsum_le_tsum _ hv (hn.mul_left (2/M))
  intro n
  rw [numberProfileMultiplier_sector,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  by_cases hz : (n:ℝ)/M ≤ 1/2
  · rw [hzero _ hz,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul]
    positivity
  · have hgt : 1/2 < (n:ℝ)/M := lt_of_not_ge hz
    have hnum : M ≤ 2*(n:ℝ) := by
      have hh := (lt_div_iff₀ hp).mp hgt
      linarith only [hh]
    have hlarge : 1 ≤ (2/M)*(n:ℝ) := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hp).mpr
      nlinarith only [hnum]
    have hb : η ((n:ℝ)/M)^2 ≤ 1 := by
      have hh := hη ((n:ℝ)/M)
      nlinarith only [hh,abs_nonneg (η ((n:ℝ)/M)),sq_abs (η ((n:ℝ)/M))]
    have hh := mul_le_mul_of_nonneg_right (hb.trans hlarge) (sq_nonneg ‖v n‖)
    exact hh.trans_eq (by ring)

end Spatial.Bosons

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem configurationTail_quasiMeasurePreserving (n : ℕ) :
    QuasiMeasurePreserving (fun K : Coordinates (n+1) => (fun i : Fin n => K i.succ))
      (sectorMeasure (n+1)) (sectorMeasure n) := by
  have he := (Measure.quasiMeasurePreserving_snd
    (μ := (volume : Measure Spatial.EuclideanSpace3)) (ν := sectorMeasure n)).comp
    (splitCoordinates_preserving n 0).quasiMeasurePreserving
  simpa only [Function.comp_def,splitCoordinates_apply,Fin.zero_succAbove] using he

/-- Canonical bounded representatives preserve the source adjacent-sector
increment bound AE. Pulling a null set through the infinite-volume added
coordinate uses quasi-measure preservation, not a false probability marginal. -/
theorem configurationPartitionRepresentatives_increment (a b : ∀ n, Coordinates n → ℝ)
    (hpart : ∀ n, ∀ᵐ Y ∂sectorMeasure n, (a n Y)^2+(b n Y)^2=1)
    (κ : ℝ) (hinc : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1),
      |a (n+1) K-a n (fun i => K i.succ)|^2+|b (n+1) K-b n (fun i => K i.succ)|^2 ≤ κ)
    (n : ℕ) : ∀ᵐ K ∂sectorMeasure (n+1),
      |configurationPartitionFirst (a (n+1)) (b (n+1)) K-
        configurationPartitionFirst (a n) (b n) (fun i => K i.succ)|^2+
      |configurationPartitionSecond (a (n+1)) (b (n+1)) K-
        configurationPartitionSecond (a n) (b n) (fun i => K i.succ)|^2 ≤ κ := by
  have h0 := configurationPartitionRepresentatives_ae (a n) (b n) (sectorMeasure n) (hpart n)
  have h1 := configurationPartitionRepresentatives_ae (a (n+1)) (b (n+1)) (sectorMeasure (n+1)) (hpart (n+1))
  have h0a := (configurationTail_quasiMeasurePreserving n).ae h0.1
  have h0b := (configurationTail_quasiMeasurePreserving n).ae h0.2
  filter_upwards [hinc n,h0a,h0b,h1.1,h1.2] with K hK h0a h0b h1a h1b
  rw [h1a,h1b,h0a,h0b]
  exact hK

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- source AE partition data admit pointwise bounded symmetric Borel
representatives with the same original adjacent-sector increment budget. -/
theorem configurationPartition_canonical
    (a b : ∀ n, Coordinates n → ℝ) (ha : ∀ n, Measurable (a n)) (hb : ∀ n, Measurable (b n))
    (hpa : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)
    (hpb : ∀ n (τ : Equiv.Perm (Fin n)) Y, b n (fun i => Y (τ i))=b n Y)
    (hpart : ∀ n, ∀ᵐ Y ∂sectorMeasure n, (a n Y)^2+(b n Y)^2=1)
    (κ : ℝ) (hinc : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1),
      |a (n+1) K-a n (fun i => K i.succ)|^2+|b (n+1) K-b n (fun i => K i.succ)|^2 ≤ κ) :
    ∃ a' b' : ∀ n, Coordinates n → ℝ,
      (∀ n, Measurable (a' n)) ∧ (∀ n, Measurable (b' n)) ∧
      (∀ n Y, (a' n Y)^2+(b' n Y)^2=1) ∧
      (∀ n (τ : Equiv.Perm (Fin n)) Y, a' n (fun i => Y (τ i))=a' n Y) ∧
      (∀ n (τ : Equiv.Perm (Fin n)) Y, b' n (fun i => Y (τ i))=b' n Y) ∧
      (∀ n, a' n =ᵐ[sectorMeasure n] a n) ∧ (∀ n, b' n =ᵐ[sectorMeasure n] b n) ∧
      (∀ n, ∀ᵐ K ∂sectorMeasure (n+1),
        |a' (n+1) K-a' n (fun i => K i.succ)|^2+|b' (n+1) K-b' n (fun i => K i.succ)|^2 ≤ κ) ∧
      (∀ n (T : Coordinates n → Coordinates n),
        (∀ Y, a n (T Y)=a n Y) → (∀ Y, b n (T Y)=b n Y) →
        ∀ Y, a' n (T Y)=a' n Y ∧ b' n (T Y)=b' n Y) := by
  let a' : ∀ n, Coordinates n → ℝ := fun n => configurationPartitionFirst (a n) (b n)
  let b' : ∀ n, Coordinates n → ℝ := fun n => configurationPartitionSecond (a n) (b n)
  refine ⟨a',b',?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun n => (configurationPartitionRepresentatives_measurable (a n) (b n) (ha n) (hb n)).1
  · exact fun n => (configurationPartitionRepresentatives_measurable (a n) (b n) (ha n) (hb n)).2
  · exact fun n Y => configurationPartitionRepresentatives_identity (a n) (b n) Y
  · intro n τ Y
    exact (configurationPartitionRepresentatives_invariant (a n) (b n) (fun Y => (fun i => Y (τ i)))
      (hpa n τ) (hpb n τ) Y).1
  · intro n τ Y
    exact (configurationPartitionRepresentatives_invariant (a n) (b n) (fun Y => (fun i => Y (τ i)))
      (hpa n τ) (hpb n τ) Y).2
  · exact fun n => (configurationPartitionRepresentatives_ae (a n) (b n) (sectorMeasure n) (hpart n)).1
  · exact fun n => (configurationPartitionRepresentatives_ae (a n) (b n) (sectorMeasure n) (hpart n)).2
  · exact configurationPartitionRepresentatives_increment a b hpart κ hinc
  · intro n T hTa hTb Y
    exact configurationPartitionRepresentatives_invariant (a n) (b n) T hTa hTb Y

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- Full-space source configuration IMS with AE normalization and increment
hypotheses. The actual bounded phonon multipliers are chosen before the state;
all localized vectors and physical actions lie in the original form domain. -/
theorem configurationPartition_fullSpaceIMS :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (hα : 1 ≤ α) (κ : ℝ), 0 ≤ κ →
    ∀ (a b : ∀ n, Coordinates n → ℝ) (ha : ∀ n, Measurable (a n)) (hb : ∀ n, Measurable (b n)),
    (∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y) →
    (∀ n (τ : Equiv.Perm (Fin n)) Y, b n (fun i => Y (τ i))=b n Y) →
    (∀ n, ∀ᵐ Y ∂sectorMeasure n, (a n Y)^2+(b n Y)^2=1) →
    (∀ n, ∀ᵐ K ∂sectorMeasure (n+1),
      |a (n+1) K-a n (fun i => K i.succ)|^2+|b (n+1) K-b n (fun i => K i.succ)|^2 ≤ κ) →
    ∃ L₁ L₂ : BosonicFockSpace →L[ℂ] BosonicFockSpace,
      (∀ u n, ∀ᵐ Y ∂sectorMeasure n,
        SpatialInteraction.physicalSector n (L₁ u n) Y=(a n Y:ℂ) • SpatialInteraction.physicalSector n (u n) Y) ∧
      (∀ u n, ∀ᵐ Y ∂sectorMeasure n,
        SpatialInteraction.physicalSector n (L₂ u n) Y=(b n Y:ℂ) • SpatialInteraction.physicalSector n (u n) Y) ∧
      (∀ u, ‖L₁ u‖^2+‖L₂ u‖^2=‖u‖^2) ∧
      ∀ u : FreeFormDomain, ∃ v w : FreeFormDomain,
        v.val=amplify volume L₁ u.val ∧ w.val=amplify volume L₂ u.val ∧
        |(fullSpacePhysicalForm α hα (show freeFormOperator.domain from v) (show freeFormOperator.domain from v)).re+
          (fullSpacePhysicalForm α hα (show freeFormOperator.domain from w) (show freeFormOperator.domain from w)).re-
          (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u) (show freeFormOperator.domain from u)).re| ≤
          C*κ*(‖freeMomentumModulus ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖^2+
            α⁻¹^2*‖physicalNumberPower (1/2) (uniformRootInput u)‖^2+‖u.val‖^2) := by
  let c := dilationAmplitude (2*Real.pi)
  refine ⟨2*weightedPhysicalFieldConstant c,mul_pos (by norm_num) (weightedPhysicalFieldConstant_pos c),?_⟩
  intro α hα κ hκ a b ha hb hpa hpb hpart hinc
  obtain ⟨a',b',ha',hb',hpart',hpa',hpb',heqa,heqb,hinc',hInherited⟩ :=
    configurationPartition_canonical a b ha hb hpa hpb hpart κ hinc
  let ba := fun n Y => (configuration_partition_component_bound _ _ (hpart' n Y)).1
  let bb := fun n Y => (configuration_partition_component_bound _ _ (hpart' n Y)).2
  let L₁ := realConfigurationMultiplier a' ha' ba hpa'
  let L₂ := realConfigurationMultiplier b' hb' bb hpb'
  refine ⟨L₁,L₂,?_,?_,?_,?_⟩
  · intro u n
    filter_upwards [realConfigurationMultiplier_kernel a' ha' ba hpa' u n,heqa n] with Y hY he
    rw [he] at hY
    exact hY
  · intro u n
    filter_upwards [realConfigurationMultiplier_kernel b' hb' bb hpb' u n,heqb n] with Y hY he
    rw [he] at hY
    exact hY
  · exact realConfigurationMultiplier_partition_norm a' b' ha' hb' hpart' hpa' hpb'
  · intro u
    let v := realConfigurationFormInput a' ha' ba hpa' u
    let w := realConfigurationFormInput b' hb' bb hpb' u
    refine ⟨v,w,rfl,rfl,?_⟩
    have h := configurationPartition_full_physical_error a' b' ha' hb' hpart' hpa' hpb' κ hκ hinc' α hα u
    rw [alphaFullFormGraphMap_norm_physical α hα u] at h
    exact h

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}

/-- source fiber configuration IMS. Only positive-sector translation
invariance is assumed; all original momentum and number domains are derived. -/
def FiberConfigurationIMSEstimate (J : Type*) (C : ℝ) : Prop :=
    ∀ (B : HilbertBasis J ℂ OneBoson) (α : ℝ) (hα : 1 ≤ α) (κ : ℝ), 0 ≤ κ →
    ∀ (a b : ∀ n, Coordinates n → ℝ) (ha : ∀ n, Measurable (a n)) (hb : ∀ n, Measurable (b n)),
    (∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y) →
    (∀ n (τ : Equiv.Perm (Fin n)) Y, b n (fun i => Y (τ i))=b n Y) →
    (∀ n, ∀ᵐ Y ∂sectorMeasure n, (a n Y)^2+(b n Y)^2=1) →
    (∀ n, ∀ᵐ K ∂sectorMeasure (n+1),
      |a (n+1) K-a n (fun i => K i.succ)|^2+|b (n+1) K-b n (fun i => K i.succ)|^2 ≤ κ) →
    (∀ n, 1 ≤ n → ∀ (Y : Coordinates n) (q : Spatial.EuclideanSpace3), a n (fun i => Y i+q)=a n Y) →
    (∀ n, 1 ≤ n → ∀ (Y : Coordinates n) (q : Spatial.EuclideanSpace3), b n (fun i => Y i+q)=b n Y) →
    ∃ L₁ L₂ : BosonicFockSpace →L[ℂ] BosonicFockSpace,
      (∀ u n, ∀ᵐ Y ∂sectorMeasure n,
        SpatialInteraction.physicalSector n (L₁ u n) Y=(a n Y:ℂ) • SpatialInteraction.physicalSector n (u n) Y) ∧
      (∀ u n, ∀ᵐ Y ∂sectorMeasure n,
        SpatialInteraction.physicalSector n (L₂ u n) Y=(b n Y:ℂ) • SpatialInteraction.physicalSector n (u n) Y) ∧
      (∀ u, ‖L₁ u‖^2+‖L₂ u‖^2=‖u‖^2) ∧
      ∀ u : (jointMomentumNumber B).domain, ∃ v w : (jointMomentumNumber B).domain,
        v.val=L₁ u.val ∧ w.val=L₂ u.val ∧
        |(zeroMomentumPhysicalForm B α hα v v).re+(zeroMomentumPhysicalForm B α hα w w).re-
          (zeroMomentumPhysicalForm B α hα u u).re| ≤
          C*κ*(‖u.val‖^2+(∑ j : Fin 3, ‖phononMomentum B j (fiberMomentumInput B u j)‖^2)+
            α⁻¹^2*‖phononNumberPower (1/2) (fiberNumberInput B u)‖^2)

theorem configurationPartition_fiberIMS_explicit :
    FiberConfigurationIMSEstimate J (2*weightedPhysicalFieldConstant (dilationAmplitude (2*Real.pi))) := by
  intro B α hα κ hκ a b ha hb hpa hpb hpart hinc hIa hIb
  obtain ⟨a',b',ha',hb',hpart',hpa',hpb',heqa,heqb,hinc',hInherited⟩ :=
    configurationPartition_canonical a b ha hb hpa hpb hpart κ hinc
  have hIa₀ := configurationTranslation_of_positive_sectors a hIa
  have hIb₀ := configurationTranslation_of_positive_sectors b hIb
  have hIa' (n q Y) : a' n (configurationShift n q Y)=a' n Y :=
    (hInherited n (configurationShift n q) (hIa₀ n q) (hIb₀ n q) Y).1
  have hIb' (n q Y) : b' n (configurationShift n q Y)=b' n Y :=
    (hInherited n (configurationShift n q) (hIa₀ n q) (hIb₀ n q) Y).2
  let ba := fun n Y => (configuration_partition_component_bound _ _ (hpart' n Y)).1
  let bb := fun n Y => (configuration_partition_component_bound _ _ (hpart' n Y)).2
  let L₁ := realConfigurationMultiplier a' ha' ba hpa'
  let L₂ := realConfigurationMultiplier b' hb' bb hpb'
  refine ⟨L₁,L₂,?_,?_,?_,?_⟩
  · intro u n
    filter_upwards [realConfigurationMultiplier_kernel a' ha' ba hpa' u n,heqa n] with Y hY he
    rw [he] at hY
    exact hY
  · intro u n
    filter_upwards [realConfigurationMultiplier_kernel b' hb' bb hpb' u n,heqb n] with Y hY he
    rw [he] at hY
    exact hY
  · exact realConfigurationMultiplier_partition_norm a' b' ha' hb' hpart' hpa' hpb'
  · intro u
    let v := realConfigurationFiberInput a' ha' ba hpa' B hIa' u
    let w := realConfigurationFiberInput b' hb' bb hpb' B hIb' u
    refine ⟨v,w,rfl,rfl,?_⟩
    have h := configurationPartition_fiber_physical_error a' b' ha' hb' hpart' hpa' hpb' B hIa' hIb' κ hκ hinc' α hα u
    rw [fiberPhysicalGraphLift_norm_physical B α hα u] at h
    exact h

theorem configurationPartition_fiberIMS :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : HilbertBasis J ℂ OneBoson) (α : ℝ) (hα : 1 ≤ α) (κ : ℝ), 0 ≤ κ →
    ∀ (a b : ∀ n, Coordinates n → ℝ) (ha : ∀ n, Measurable (a n)) (hb : ∀ n, Measurable (b n)),
    (∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y) →
    (∀ n (τ : Equiv.Perm (Fin n)) Y, b n (fun i => Y (τ i))=b n Y) →
    (∀ n, ∀ᵐ Y ∂sectorMeasure n, (a n Y)^2+(b n Y)^2=1) →
    (∀ n, ∀ᵐ K ∂sectorMeasure (n+1),
      |a (n+1) K-a n (fun i => K i.succ)|^2+|b (n+1) K-b n (fun i => K i.succ)|^2 ≤ κ) →
    (∀ n, 1 ≤ n → ∀ (Y : Coordinates n) (q : Spatial.EuclideanSpace3), a n (fun i => Y i+q)=a n Y) →
    (∀ n, 1 ≤ n → ∀ (Y : Coordinates n) (q : Spatial.EuclideanSpace3), b n (fun i => Y i+q)=b n Y) →
    ∃ L₁ L₂ : BosonicFockSpace →L[ℂ] BosonicFockSpace,
      (∀ u n, ∀ᵐ Y ∂sectorMeasure n,
        SpatialInteraction.physicalSector n (L₁ u n) Y=(a n Y:ℂ) • SpatialInteraction.physicalSector n (u n) Y) ∧
      (∀ u n, ∀ᵐ Y ∂sectorMeasure n,
        SpatialInteraction.physicalSector n (L₂ u n) Y=(b n Y:ℂ) • SpatialInteraction.physicalSector n (u n) Y) ∧
      (∀ u, ‖L₁ u‖^2+‖L₂ u‖^2=‖u‖^2) ∧
      ∀ u : (jointMomentumNumber B).domain, ∃ v w : (jointMomentumNumber B).domain,
        v.val=L₁ u.val ∧ w.val=L₂ u.val ∧
        |(zeroMomentumPhysicalForm B α hα v v).re+(zeroMomentumPhysicalForm B α hα w w).re-
          (zeroMomentumPhysicalForm B α hα u u).re| ≤
          C*κ*(‖u.val‖^2+(∑ j : Fin 3, ‖phononMomentum B j (fiberMomentumInput B u j)‖^2)+
            α⁻¹^2*‖phononNumberPower (1/2) (fiberNumberInput B u)‖^2) := by
  exact ⟨2*weightedPhysicalFieldConstant (dilationAmplitude (2*Real.pi)),
    mul_pos (by norm_num) (weightedPhysicalFieldConstant_pos _),configurationPartition_fiberIMS_explicit⟩

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators
universe u
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- The proved full-space source estimate, with its uniform constant exposed
so the same constant can be used for all invariant fiber bases and states. -/
def FullConfigurationIMSEstimate (C : ℝ) : Prop :=
    ∀ (α : ℝ) (hα : 1 ≤ α) (κ : ℝ), 0 ≤ κ →
    ∀ (a b : ∀ n, Coordinates n → ℝ) (ha : ∀ n, Measurable (a n)) (hb : ∀ n, Measurable (b n)),
    (∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y) →
    (∀ n (τ : Equiv.Perm (Fin n)) Y, b n (fun i => Y (τ i))=b n Y) →
    (∀ n, ∀ᵐ Y ∂sectorMeasure n, (a n Y)^2+(b n Y)^2=1) →
    (∀ n, ∀ᵐ K ∂sectorMeasure (n+1),
      |a (n+1) K-a n (fun i => K i.succ)|^2+|b (n+1) K-b n (fun i => K i.succ)|^2 ≤ κ) →
    ∃ L₁ L₂ : BosonicFockSpace →L[ℂ] BosonicFockSpace,
      (∀ u n, ∀ᵐ Y ∂sectorMeasure n,
        SpatialInteraction.physicalSector n (L₁ u n) Y=(a n Y:ℂ) • SpatialInteraction.physicalSector n (u n) Y) ∧
      (∀ u n, ∀ᵐ Y ∂sectorMeasure n,
        SpatialInteraction.physicalSector n (L₂ u n) Y=(b n Y:ℂ) • SpatialInteraction.physicalSector n (u n) Y) ∧
      (∀ u, ‖L₁ u‖^2+‖L₂ u‖^2=‖u‖^2) ∧
      ∀ u : FreeFormDomain, ∃ v w : FreeFormDomain,
        v.val=amplify volume L₁ u.val ∧ w.val=amplify volume L₂ u.val ∧
        |(fullSpacePhysicalForm α hα (show freeFormOperator.domain from v) (show freeFormOperator.domain from v)).re+
          (fullSpacePhysicalForm α hα (show freeFormOperator.domain from w) (show freeFormOperator.domain from w)).re-
          (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u) (show freeFormOperator.domain from u)).re| ≤
          C*κ*(‖freeMomentumModulus ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖^2+
            α⁻¹^2*‖physicalNumberPower (1/2) (uniformRootInput u)‖^2+‖u.val‖^2)

theorem fullConfigurationIMSEstimate_mono (C C' : ℝ) (hCC : C ≤ C')
    (h : FullConfigurationIMSEstimate C) : FullConfigurationIMSEstimate C' := by
  intro α hα κ hκ a b ha hb hpa hpb hpart hinc
  obtain ⟨L₁,L₂,hK₁,hK₂,hNorm,hLoc⟩ := h α hα κ hκ a b ha hb hpa hpb hpart hinc
  refine ⟨L₁,L₂,hK₁,hK₂,hNorm,?_⟩
  intro u
  obtain ⟨v,w,hv,hw,hBound⟩ := hLoc u
  refine ⟨v,w,hv,hw,hBound.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hκ) (by positivity)

theorem fiberConfigurationIMSEstimate_mono {J : Type*} (C C' : ℝ) (hCC : C ≤ C')
    (h : FiberConfigurationIMSEstimate J C) : FiberConfigurationIMSEstimate J C' := by
  intro B α hα κ hκ a b ha hb hpa hpb hpart hinc hIa hIb
  obtain ⟨L₁,L₂,hK₁,hK₂,hNorm,hLoc⟩ := h B α hα κ hκ a b ha hb hpa hpb hpart hinc hIa hIb
  refine ⟨L₁,L₂,hK₁,hK₂,hNorm,?_⟩
  intro u
  obtain ⟨v,w,hv,hw,hBound⟩ := hLoc u
  refine ⟨v,w,hv,hw,hBound.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hκ) (by positivity)

/-- Complete source configuration IMS: ONE positive constant before coupling,
partition, increment budget, basis index and state; original full and zero-
momentum physical forms, AE source profiles, all domains and operators derived. -/
theorem configurationLocalizationIdentity :
    ∃ C : ℝ, 0 < C ∧ FullConfigurationIMSEstimate C ∧
      ∀ J : Type u, FiberConfigurationIMSEstimate J C := by
  obtain ⟨C₀,hC₀,hFull⟩ := configurationPartition_fullSpaceIMS
  let C₁ := 2*weightedPhysicalFieldConstant (dilationAmplitude (2*Real.pi))
  refine ⟨max C₀ C₁,hC₀.trans_le (le_max_left _ _),?_,?_⟩
  · exact fullConfigurationIMSEstimate_mono C₀ _ (le_max_left _ _) hFull
  · intro J
    exact fiberConfigurationIMSEstimate_mono C₁ _ (le_max_right _ _)
      (configurationPartition_fiberIMS_explicit (J := J))

end Spatial.Analysis

end
end
