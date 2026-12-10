import ExcitationLowerBound.Center.Geometry.CollectiveCenterCovariance
import ExcitationLowerBound.Center.Measure.CenterResponseCovariance
import ExcitationLowerBound.Center.Measure.CollectiveCenterInsertionAlgebra
import ExcitationLowerBound.Center.Measure.EmpiricalCenterScoreMap
import ExcitationLowerBound.Tube.Partition.FiberConfigurationLaw
import ExcitationLowerBound.Tube.Partition.RealConfigurationKernel
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Probability.FiniteQuantizerSampling

/-!
# Fiber Density Partition Cutoff
-/

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}

/-- A bounded map commuting with the original physical translations
intertwines the literal broad envelope on the original Hilbert spaces. -/
theorem broadEnvelopeVector_commuting_map (b : HilbertBasis J ℂ OneBoson)
    (ξ : Lp ℂ 2 (volume : Measure Spatial.EuclideanSpace3))
    (T : BosonicFockSpace →L[ℂ] BosonicFockSpace)
    (hT : ∀ a v, T (fockTranslation b a v)=fockTranslation b a (T v))
    (u : BosonicFockSpace) :
    T.compLp (broadEnvelopeVector b ξ u)=broadEnvelopeVector b ξ (T u) := by
  apply Lp.ext
  filter_upwards [T.coeFn_compLp (broadEnvelopeVector b ξ u),broadEnvelopeVector_ae b ξ u,
    broadEnvelopeVector_ae b ξ (T u)] with x ht hu hv
  rw [ht,hu,hv]
  dsimp only [broadEnvelopeRepresentative]
  rw [map_smul,hT]

/-- Exact original number-cutoff naturality; no loss or enlarged window. -/
theorem broadEnvelopeVector_cutoff (b : HilbertBasis J ℂ OneBoson)
    (ξ : Lp ℂ 2 (volume : Measure Spatial.EuclideanSpace3)) (N : ℕ) (u : BosonicFockSpace) :
    (cutoff Sector N).compLp (broadEnvelopeVector b ξ u)=broadEnvelopeVector b ξ (cutoff Sector N u) := by
  apply broadEnvelopeVector_commuting_map b ξ (cutoff Sector N) ?_ u
  intro a v
  apply lp.ext
  funext n
  rw [cutoff_apply,fockTranslation_sector,fockTranslation_sector,cutoff_apply]
  split_ifs <;> simp only [map_zero]

variable (a : ∀ n, Coordinates n → ℝ) (ha : ∀ n, Measurable (a n))
  (hb : ∀ n Y, |a n Y| ≤ 1)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)
  (hinv : ∀ n x Y, a n (configurationShift n x Y)=a n Y)

include ha hb hp hinv

theorem realConfigurationMultiplier_translation (b : HilbertBasis J ℂ OneBoson)
    (x : Spatial.EuclideanSpace3) (u : BosonicFockSpace) :
    realConfigurationMultiplier a ha hb hp (fockTranslation b x u)=
      fockTranslation b x (realConfigurationMultiplier a ha hb hp u) := by
  unfold realConfigurationMultiplier
  exact fockSpatialMultiplier_translation _ _ _ _ _ b
    (fun n x Y => congrArg Complex.ofReal (hinv n x Y)) x u

/-- Actual original full/fiber Born statistics of invariant squared bounded
observables, derived from the same original physical multipliers. This applies
in particular to 0/1 event indicators. No law/expectation premise is assumed. -/
theorem broadEnvelope_invariant_square_integral (b : HilbertBasis J ℂ OneBoson)
    (ξ : Lp ℂ 2 (volume : Measure Spatial.EuclideanSpace3)) (hξ : ‖ξ‖=1) (u : BosonicFockSpace) :
    (∫ c : JointConfiguration, (a c.1 c.2)^2 ∂jointConfigurationMeasure (broadEnvelopeVector b ξ u))=
      ∫ c : JointConfiguration, (a c.1 c.2)^2 ∂fiberConfigurationMeasure u := by
  have hfull := jointConfigurationMeasure_boundedFockAction_norm_sq a ha 1 zero_le_one hb hp
    (broadEnvelopeVector b ξ u)
  have hfiber := fiberConfigurationMeasure_boundedFockAction_norm_sq a ha 1 zero_le_one hb hp u
  rw [← realConfigurationMultiplier_eq_boundedFockAction a ha hb hp] at hfull hfiber
  have hnat := broadEnvelopeVector_commuting_map b ξ (realConfigurationMultiplier a ha hb hp)
    (fun x v => realConfigurationMultiplier_translation a ha hb hp hinv b x v) u
  rw [hnat,broadEnvelopeVector_norm,hξ,one_mul] at hfull
  exact hfull.trans hfiber.symm

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}

/-- Exact original Born probability of an invariant measurable event under
the same broad envelope. Both laws are derived from original physical kernels. -/
theorem broadEnvelope_invariant_event_probability (b : HilbertBasis J ℂ OneBoson)
    (ξ : Lp ℂ 2 (volume : Measure Spatial.EuclideanSpace3)) (hξ : ‖ξ‖=1)
    (u : BosonicFockSpace) (hu : ‖u‖=1) (S : Set JointConfiguration) (hS : MeasurableSet S)
    (hperm : ∀ (n : ℕ) (τ : Equiv.Perm (Fin n)) (Y : Coordinates n),
      ((⟨n,fun i => Y (τ i)⟩ : JointConfiguration) ∈ S ↔ (⟨n,Y⟩ : JointConfiguration) ∈ S))
    (htrans : ∀ (n : ℕ) (x : Spatial.EuclideanSpace3) (Y : Coordinates n),
      ((⟨n,configurationShift n x Y⟩ : JointConfiguration) ∈ S ↔ (⟨n,Y⟩ : JointConfiguration) ∈ S)) :
    (jointConfigurationMeasure (broadEnvelopeVector b ξ u)).real S=
      (fiberConfigurationMeasure u).real S := by
  classical
  let a : ∀ n, Coordinates n → ℝ := fun n Y => sampledIndicator S ⟨n,Y⟩
  have ha (n : ℕ) : Measurable (a n) :=
    (sampledIndicator_measurable S hS).comp (jointConfiguration_sigmaMk_measurable n)
  have hb (n : ℕ) (Y : Coordinates n) : |a n Y| ≤ 1 := by
    by_cases h : (⟨n,Y⟩ : JointConfiguration) ∈ S <;> simp [a,sampledIndicator,h]
  have hp (n : ℕ) (τ : Equiv.Perm (Fin n)) (Y : Coordinates n) : a n (fun i => Y (τ i))=a n Y := by
    change (if (⟨n,fun i => Y (τ i)⟩ : JointConfiguration) ∈ S then (1:ℝ) else 0)=
      (if (⟨n,Y⟩ : JointConfiguration) ∈ S then 1 else 0)
    rw [hperm n τ Y]
  have ht (n : ℕ) (x : Spatial.EuclideanSpace3) (Y : Coordinates n) : a n (configurationShift n x Y)=a n Y := by
    change (if (⟨n,configurationShift n x Y⟩ : JointConfiguration) ∈ S then (1:ℝ) else 0)=
      (if (⟨n,Y⟩ : JointConfiguration) ∈ S then 1 else 0)
    rw [htrans n x Y]
  have hsq (c : JointConfiguration) : (a c.1 c.2)^2=sampledIndicator S c := by
    rcases c with ⟨n,Y⟩
    by_cases h : (⟨n,Y⟩ : JointConfiguration) ∈ S <;> simp [a,sampledIndicator,h]
  let := fiberConfigurationMeasure_isProbability u hu
  have hEnorm : ‖broadEnvelopeVector b ξ u‖=1 := by rw [broadEnvelopeVector_norm,hξ,hu,one_mul]
  let := jointConfigurationMeasure_isProbability (broadEnvelopeVector b ξ u) hEnorm
  have hstats := broadEnvelope_invariant_square_integral a ha hb hp ht b ξ hξ u
  have hint (ν : Measure JointConfiguration) :
      (∫ c, (a c.1 c.2)^2 ∂ν)=∫ c, sampledIndicator S c ∂ν :=
    integral_congr_ae (Filter.Eventually.of_forall hsq)
  rw [hint (jointConfigurationMeasure (broadEnvelopeVector b ξ u)),
    hint (fiberConfigurationMeasure u),
    sampledIndicator_mean (jointConfigurationMeasure (broadEnvelopeVector b ξ u)) S hS,
    sampledIndicator_mean (fiberConfigurationMeasure u) S hS] at hstats
  exact hstats

lemma empiricalOrbitDistance_permutation (α : ℝ) (ref : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ref] (n : ℕ) (Y : Coordinates n) (τ : Equiv.Perm (Fin n)) :
    empiricalOrbitDistance α ref ⟨n,fun i => Y (τ i)⟩=
      empiricalOrbitDistance α ref ⟨n,Y⟩ := by
  change boundedLipschitzOrbitDistance ref
    (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) (Y ∘ τ))=
    boundedLipschitzOrbitDistance ref (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) Y)
  rw [empiricalConfigurationMeasure_permutation]

lemma empiricalOrbitDistance_shift (α : ℝ) (ref : Measure Spatial.EuclideanSpace3)
    [IsFiniteMeasure ref] (n : ℕ) (x : Spatial.EuclideanSpace3) (Y : Coordinates n) :
    empiricalOrbitDistance α ref ⟨n,configurationShift n x Y⟩=
      empiricalOrbitDistance α ref ⟨n,Y⟩ := by
  let c := Real.toNNReal ((α^2)⁻¹)
  let : IsFiniteMeasure (empiricalConfigurationMeasure c Y) := by
    unfold empiricalConfigurationMeasure
    infer_instance
  change boundedLipschitzOrbitDistance ref (empiricalConfigurationMeasure c (configurationShift n x Y))=
    boundedLipschitzOrbitDistance ref (empiricalConfigurationMeasure c Y)
  have he : configurationShift n x Y=(fun i => Y i+(-x)) := by
    funext i
    exact sub_eq_add_neg _ _
  rw [he,empiricalConfigurationMeasure_translation,boundedLipschitzOrbitDistance_translate_finite]

/-- The source empirical orbit-tail event is genuinely invariant, so its
original full and fiber Born probabilities agree under the actual envelope. -/
theorem broadEnvelope_orbit_tail_probability (b : HilbertBasis J ℂ OneBoson)
    (ξ : Lp ℂ 2 (volume : Measure Spatial.EuclideanSpace3)) (hξ : ‖ξ‖=1)
    (u : BosonicFockSpace) (hu : ‖u‖=1) (α r : ℝ)
    (ref : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ref] :
    (jointConfigurationMeasure (broadEnvelopeVector b ξ u)).real
        {c | r<empiricalOrbitDistance α ref c}=
      (fiberConfigurationMeasure u).real {c | r<empiricalOrbitDistance α ref c} := by
  apply broadEnvelope_invariant_event_probability b ξ hξ u hu
    {c | r<empiricalOrbitDistance α ref c}
    (measurableSet_lt measurable_const (empiricalOrbitDistance_measurable α ref))
  · intro n τ Y
    change (r<empiricalOrbitDistance α ref ⟨n,fun i => Y (τ i)⟩) ↔
      (r<empiricalOrbitDistance α ref ⟨n,Y⟩)
    rw [empiricalOrbitDistance_permutation]
  · intro n x Y
    change (r<empiricalOrbitDistance α ref ⟨n,configurationShift n x Y⟩) ↔
      (r<empiricalOrbitDistance α ref ⟨n,Y⟩)
    rw [empiricalOrbitDistance_shift]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis
open Spatial.Bosons

/-- Literal support of the original physical fiber kernels, including vacuum. -/
def FiberConfigurationSupported (u : BosonicFockSpace)
    (S : Set JointConfiguration) : Prop :=
  ∀ n, ∀ᵐ Y ∂sectorMeasure n, (⟨n,Y⟩ : JointConfiguration) ∉ S →
    SpatialInteraction.physicalSector n (u n) Y = 0

theorem fiberConfigurationSupported_ae (u : BosonicFockSpace)
    (S : Set JointConfiguration) (hS : MeasurableSet S)
    (hu : FiberConfigurationSupported u S) :
    ∀ᵐ c ∂fiberConfigurationMeasure u, c ∈ S := by
  apply Measure.ae_sum_iff.mpr
  intro n
  apply (ae_map_iff (jointConfiguration_sigmaMk_measurable n).aemeasurable hS).mpr
  change ∀ᵐ Y ∂l2DensityMeasure (sectorMeasure n) (SpatialInteraction.physicalSector n (u n)),
    (⟨n,Y⟩ : JointConfiguration) ∈ S
  have hw : AEMeasurable (fun Y => ENNReal.ofReal (‖SpatialInteraction.physicalSector n (u n) Y‖^2))
      (sectorMeasure n) := ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        ((Lp.aestronglyMeasurable (SpatialInteraction.physicalSector n (u n))).norm.aemeasurable.pow_const 2)
  apply (ae_withDensity_iff' hw).mpr
  filter_upwards [hu n] with Y hY
  intro hne
  by_contra hnot
  apply hne
  rw [hY hnot,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),ENNReal.ofReal_zero]

theorem fiberConfigurationSupported_smul (z : ℂ) (u : BosonicFockSpace)
    (S : Set JointConfiguration) (hu : FiberConfigurationSupported u S) :
    FiberConfigurationSupported (z • u) S := by
  intro n
  have he : SpatialInteraction.physicalSector n ((z • u) n)=z • SpatialInteraction.physicalSector n (u n) := by
    rw [lp.coeFn_smul,Pi.smul_apply,map_smul]
  rw [he]
  filter_upwards [hu n,Lp.coeFn_smul z (SpatialInteraction.physicalSector n (u n))] with Y hY heY
  intro hnot
  rw [heY,Pi.smul_apply,hY hnot,smul_zero]

/-- The configuration law of a vector supported in the center tube is
concentrated on that tube, including the vacuum sector. -/
theorem fiberConfigurationMeasure_ae_centerTube (α δ : ℝ)
    (u : BosonicFockSpace) (hu : u ∈ centerTubeFockSpace α δ) :
    ∀ᵐ c ∂fiberConfigurationMeasure u,
      c.2 ∈ empiricalCenterTube c.1 (Real.toNNReal ((α ^ 2)⁻¹)) δ := by
  let S : Set JointConfiguration :=
    {c | c.2 ∈ empiricalCenterTube c.1 (Real.toNNReal ((α ^ 2)⁻¹)) δ}
  have hS : MeasurableSet S := by
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro n
    exact (isOpen_empiricalCenterTube n (Real.toNNReal ((α ^ 2)⁻¹)) δ).measurableSet
  exact fiberConfigurationSupported_ae u S hS
    ((mem_centerTubeFockSpace_iff_supported α δ u).mp hu)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}

lemma densityPartitionInner_shift (α δ : ℝ) (n : ℕ) (q : Spatial.EuclideanSpace3)
    (Y : Coordinates n) :
    densityPartitionInner (Real.toNNReal ((α^2)⁻¹)) δ n (configurationShift n q Y)=
      densityPartitionInner (Real.toNNReal ((α^2)⁻¹)) δ n Y := by
  change sinePartitionFirst ((empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField)
      ⟨n,configurationShift n q Y⟩-δ/2)/(δ/2))=
    sinePartitionFirst ((empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ⟨n,Y⟩-δ/2)/(δ/2))
  rw [empiricalOrbitDistance_shift]

lemma densityPartitionOuter_shift (α δ : ℝ) (n : ℕ) (q : Spatial.EuclideanSpace3)
    (Y : Coordinates n) :
    densityPartitionOuter (Real.toNNReal ((α^2)⁻¹)) δ n (configurationShift n q Y)=
      densityPartitionOuter (Real.toNNReal ((α^2)⁻¹)) δ n Y := by
  change sinePartitionSecond ((empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField)
      ⟨n,configurationShift n q Y⟩-δ/2)/(δ/2))=
    sinePartitionSecond ((empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ⟨n,Y⟩-δ/2)/(δ/2))
  rw [empiricalOrbitDistance_shift]

def fiberDensityPartitionInnerInput (b : HilbertBasis J ℂ OneBoson)
    (α δ : ℝ) (u : (jointMomentumNumber b).domain) : (jointMomentumNumber b).domain :=
  realConfigurationFiberInput (densityPartitionInner (Real.toNNReal ((α^2)⁻¹)) δ)
    (densityPartitionInner_measurable _ _)
    (fun n Y => (configuration_partition_component_bound _ _ (densityPartition_identity _ δ n Y)).1)
    (densityPartitionInner_permutation _ _) b (densityPartitionInner_shift α δ) u

def fiberDensityPartitionOuterInput (b : HilbertBasis J ℂ OneBoson)
    (α δ : ℝ) (u : (jointMomentumNumber b).domain) : (jointMomentumNumber b).domain :=
  realConfigurationFiberInput (densityPartitionOuter (Real.toNNReal ((α^2)⁻¹)) δ)
    (densityPartitionOuter_measurable _ _)
    (fun n Y => (configuration_partition_component_bound _ _ (densityPartition_identity _ δ n Y)).2)
    (densityPartitionOuter_permutation _ _) b (densityPartitionOuter_shift α δ) u

theorem fiberDensityPartitionInputs_norm (b : HilbertBasis J ℂ OneBoson)
    (α δ : ℝ) (u : (jointMomentumNumber b).domain) :
    ‖(fiberDensityPartitionInnerInput b α δ u).val‖^2+
      ‖(fiberDensityPartitionOuterInput b α δ u).val‖^2=‖u.val‖^2 :=
  realConfigurationMultiplier_partition_norm _ _
    (densityPartitionInner_measurable _ _) (densityPartitionOuter_measurable _ _)
    (densityPartition_identity _ δ) (densityPartitionInner_permutation _ _)
    (densityPartitionOuter_permutation _ _) u.val

theorem fiberDensityPartitionOuterInput_supported (b : HilbertBasis J ℂ OneBoson)
    (α δ : ℝ) (hδ : 0 < δ) (u : (jointMomentumNumber b).domain) :
    FiberConfigurationSupported (fiberDensityPartitionOuterInput b α δ u).val
      {c | δ/2 ≤ empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c} := by
  intro n
  have hk := realConfigurationMultiplier_kernel
    (densityPartitionOuter (Real.toNNReal ((α^2)⁻¹)) δ)
    (densityPartitionOuter_measurable _ _)
    (fun n Y => (configuration_partition_component_bound _ _ (densityPartition_identity _ δ n Y)).2)
    (densityPartitionOuter_permutation _ _) u.val n
  filter_upwards [hk] with Y hY
  intro hnot
  have hd : boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField)
      (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) Y) ≤ δ/2 := (lt_of_not_ge hnot).le
  have hz := densityPartitionOuter_below _ δ hδ n Y hd
  change SpatialInteraction.physicalSector n
    (realConfigurationMultiplier _ _ _ _ u.val n) Y=0
  rw [hY,hz,Complex.ofReal_zero,zero_smul]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}

/-- A literal configuration multiplier commutes with the original number cutoff. -/
theorem realConfigurationMultiplier_cutoff (a : ∀ n, Coordinates n → ℝ)
    (ha : ∀ n, Measurable (a n)) (hb : ∀ n Y, |a n Y| ≤ 1)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)
    (N : ℕ) (u : BosonicFockSpace) :
    cutoff Sector N (realConfigurationMultiplier a ha hb hp u)=
      realConfigurationMultiplier a ha hb hp (cutoff Sector N u) := by
  ext n
  change (cutoff Sector N (fockSpatialMultiplier _ _ _ _ _ u)) n=
    fockSpatialMultiplier _ _ _ _ _ (cutoff Sector N u) n
  simp only [cutoff_apply,fockSpatialMultiplier_sector]
  by_cases h : n ≤ N <;> simp [h]

theorem fiberDensityPartitionInnerInput_cutoff (b : HilbertBasis J ℂ OneBoson)
    (α δ : ℝ) (N : ℕ) (u : (jointMomentumNumber b).domain)
    (hu : cutoff Sector N u.val=u.val) :
    cutoff Sector N (fiberDensityPartitionInnerInput b α δ u).val=
      (fiberDensityPartitionInnerInput b α δ u).val := by
  change cutoff Sector N (realConfigurationMultiplier _ _ _ _ u.val)=_
  rw [realConfigurationMultiplier_cutoff,hu]
  rfl

theorem fiberDensityPartitionOuterInput_cutoff (b : HilbertBasis J ℂ OneBoson)
    (α δ : ℝ) (N : ℕ) (u : (jointMomentumNumber b).domain)
    (hu : cutoff Sector N u.val=u.val) :
    cutoff Sector N (fiberDensityPartitionOuterInput b α δ u).val=
      (fiberDensityPartitionOuterInput b α δ u).val := by
  change cutoff Sector N (realConfigurationMultiplier _ _ _ _ u.val)=_
  rw [realConfigurationMultiplier_cutoff,hu]
  rfl

theorem fiberDensityPartitionInnerInput_supported (b : HilbertBasis J ℂ OneBoson)
    (α δ : ℝ) (hδ : 0 < δ) (u : (jointMomentumNumber b).domain) :
    FiberConfigurationSupported (fiberDensityPartitionInnerInput b α δ u).val
      {c | empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c < δ} := by
  intro n
  have hk := realConfigurationMultiplier_kernel
    (densityPartitionInner (Real.toNNReal ((α^2)⁻¹)) δ)
    (densityPartitionInner_measurable _ _)
    (fun n Y => (configuration_partition_component_bound _ _ (densityPartition_identity _ δ n Y)).1)
    (densityPartitionInner_permutation _ _) u.val n
  filter_upwards [hk] with Y hY
  intro hnot
  have hd : δ ≤ boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField)
      (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) Y) := le_of_not_gt hnot
  have hz := densityPartitionInner_above _ δ hδ n Y hd
  change SpatialInteraction.physicalSector n (realConfigurationMultiplier _ _ _ _ u.val n) Y=0
  rw [hY,hz,Complex.ofReal_zero,zero_smul]

end Spatial.Analysis

end
end
