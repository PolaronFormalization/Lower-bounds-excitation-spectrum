import ExcitationLowerBound.Center.Measure.BochnerDiagonalGraphs
import ExcitationLowerBound.Center.Measure.CenterResponseCovariance
import ExcitationLowerBound.Tube.Partition.FiberDensityPartitionCutoff
import ExcitationLowerBound.Tube.Partition.FiberConfigurationLaw
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Energy.PhysicalVariationalInputs
import StrongCoupling.Spatial.Fock.NumberConjugation
import StrongCoupling.Spatial.Occupation.OccupationActions

/-!
# Configuration Fiber Number Inputs
-/

section

noncomputable section
open Set
open scoped NNReal ContDiff Topology
namespace Spatial.Analysis

/-- Source smooth angle, zero below one half and pi/2 above one. -/
def smoothNumberPartitionAngle (t : ℝ) : ℝ := (Real.pi/2)*Real.smoothTransition (2*t-1)
def smoothNumberPartitionFirst (t : ℝ) : ℝ := Real.cos (smoothNumberPartitionAngle t)
def smoothNumberPartitionSecond (t : ℝ) : ℝ := Real.sin (smoothNumberPartitionAngle t)

lemma smoothNumberPartition_contDiff :
    ContDiff ℝ ∞ smoothNumberPartitionFirst ∧ ContDiff ℝ ∞ smoothNumberPartitionSecond := by
  constructor
  · unfold smoothNumberPartitionFirst smoothNumberPartitionAngle
    fun_prop
  · unfold smoothNumberPartitionSecond smoothNumberPartitionAngle
    fun_prop

lemma smoothNumberPartition_identity (t : ℝ) :
    smoothNumberPartitionFirst t^2+smoothNumberPartitionSecond t^2=1 :=
  Real.cos_sq_add_sin_sq _
lemma smoothNumberPartitionFirst_abs_le (t : ℝ) : |smoothNumberPartitionFirst t| ≤ 1 :=
  Real.abs_cos_le_one _
lemma smoothNumberPartitionSecond_abs_le (t : ℝ) : |smoothNumberPartitionSecond t| ≤ 1 :=
  Real.abs_sin_le_one _
lemma smoothNumberPartitionFirst_nonneg (t : ℝ) : 0 ≤ smoothNumberPartitionFirst t := by
  have hlo : 0 ≤ smoothNumberPartitionAngle t :=
    mul_nonneg (by positivity) (Real.smoothTransition.nonneg _)
  have hhi : smoothNumberPartitionAngle t ≤ Real.pi/2 := by
    exact (mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) (by positivity)).trans_eq (mul_one _)
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],hhi⟩
lemma smoothNumberPartition_below (t : ℝ) (ht : t ≤ 1/2) :
    smoothNumberPartitionFirst t=1 ∧ smoothNumberPartitionSecond t=0 := by
  have h := Real.smoothTransition.zero_of_nonpos (show 2*t-1 ≤ 0 by linarith only [ht])
  simp only [smoothNumberPartitionFirst,smoothNumberPartitionSecond,smoothNumberPartitionAngle,
    h,mul_zero,Real.cos_zero,Real.sin_zero,and_self]
lemma smoothNumberPartition_above (t : ℝ) (ht : 1 ≤ t) : smoothNumberPartitionFirst t=0 := by
  have h := Real.smoothTransition.one_of_one_le (show 1 ≤ 2*t-1 by linarith only [ht])
  simp only [smoothNumberPartitionFirst,smoothNumberPartitionAngle,h,mul_one,Real.cos_pi_div_two]

/-- Actual bounded Lipschitz constants for the source SMOOTH sine/cosine
partition, obtained on the compact transition interval. -/
theorem exists_smoothNumberPartition_lipschitz :
    ∃ Lχ Lη : ℝ≥0, LipschitzWith Lχ smoothNumberPartitionFirst ∧
      LipschitzWith Lη smoothNumberPartitionSecond := by
  obtain ⟨K,hK⟩ := (Real.smoothTransition.contDiff (n := 1)).contDiffOn.exists_lipschitzOnWith
    (by norm_num) (convex_Icc (0:ℝ) 1) isCompact_Icc
  have hglobal : LipschitzWith K Real.smoothTransition := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hK.dist_le_mul (projIcc 0 1 zero_le_one x) (projIcc 0 1 zero_le_one x).property
      (projIcc 0 1 zero_le_one y) (projIcc 0 1 zero_le_one y).property
    rw [Real.smoothTransition.projIcc,Real.smoothTransition.projIcc] at h
    have hc := (LipschitzWith.projIcc (a := (0:ℝ)) (b := 1) zero_le_one).dist_le_mul x y
    have hc' : dist ((projIcc 0 1 zero_le_one x : ℝ)) (projIcc 0 1 zero_le_one y) ≤ dist x y := by
      simpa only [NNReal.coe_one,one_mul,Subtype.dist_eq] using hc
    exact h.trans (mul_le_mul_of_nonneg_left hc' K.coe_nonneg)
  have hinput : LipschitzWith 2 (fun t : ℝ => 2*t-1) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq]
    have he : (2*x-1)-(2*y-1)=2*(x-y) := by ring
    rw [he,abs_mul]
    norm_num
  have hangle := (ContinuousLinearMap.lsmul ℝ ℝ (Real.pi/2)).lipschitzWith.comp (hglobal.comp hinput)
  exact ⟨_,_,Real.lipschitzWith_cos.comp hangle,Real.lipschitzWith_sin.comp hangle⟩

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- The source SMOOTH profile, evaluated at the original empirical distance. -/
def smoothDensityPartitionInner (α δ : ℝ) (n : ℕ) (Y : Coordinates n) : ℝ :=
  smoothNumberPartitionFirst (empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ⟨n,Y⟩/δ)
def smoothDensityPartitionOuter (α δ : ℝ) (n : ℕ) (Y : Coordinates n) : ℝ :=
  smoothNumberPartitionSecond (empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ⟨n,Y⟩/δ)

lemma smoothDensityPartition_identity (α δ : ℝ) (n : ℕ) (Y : Coordinates n) :
    smoothDensityPartitionInner α δ n Y^2+smoothDensityPartitionOuter α δ n Y^2=1 :=
  smoothNumberPartition_identity _
lemma smoothDensityPartitionInner_measurable (α δ : ℝ) (n : ℕ) :
    Measurable (smoothDensityPartitionInner α δ n) :=
  smoothNumberPartition_contDiff.1.continuous.measurable.comp
    (((empiricalOrbitDistance_measurable α (fieldDensityMeasure StrongCoupling.Pekar.centeredField)).comp
      (jointConfiguration_sigmaMk_measurable n)).div_const δ)
lemma smoothDensityPartitionOuter_measurable (α δ : ℝ) (n : ℕ) :
    Measurable (smoothDensityPartitionOuter α δ n) :=
  smoothNumberPartition_contDiff.2.continuous.measurable.comp
    (((empiricalOrbitDistance_measurable α (fieldDensityMeasure StrongCoupling.Pekar.centeredField)).comp
      (jointConfiguration_sigmaMk_measurable n)).div_const δ)
lemma smoothDensityPartitionInner_permutation (α δ : ℝ) (n : ℕ)
    (τ : Equiv.Perm (Fin n)) (Y : Coordinates n) :
    smoothDensityPartitionInner α δ n (fun i => Y (τ i))=smoothDensityPartitionInner α δ n Y := by
  unfold smoothDensityPartitionInner
  rw [empiricalOrbitDistance_permutation]
lemma smoothDensityPartitionOuter_permutation (α δ : ℝ) (n : ℕ)
    (τ : Equiv.Perm (Fin n)) (Y : Coordinates n) :
    smoothDensityPartitionOuter α δ n (fun i => Y (τ i))=smoothDensityPartitionOuter α δ n Y := by
  unfold smoothDensityPartitionOuter
  rw [empiricalOrbitDistance_permutation]
lemma smoothDensityPartitionInner_shift (α δ : ℝ) (n : ℕ) (q : Spatial.EuclideanSpace3) (Y : Coordinates n) :
    smoothDensityPartitionInner α δ n (configurationShift n q Y)=smoothDensityPartitionInner α δ n Y := by
  unfold smoothDensityPartitionInner
  rw [empiricalOrbitDistance_shift]
lemma smoothDensityPartitionOuter_shift (α δ : ℝ) (n : ℕ) (q : Spatial.EuclideanSpace3) (Y : Coordinates n) :
    smoothDensityPartitionOuter α δ n (configurationShift n q Y)=smoothDensityPartitionOuter α δ n Y := by
  unfold smoothDensityPartitionOuter
  rw [empiricalOrbitDistance_shift]
lemma smoothDensityPartitionInner_above (α δ : ℝ) (hδ : 0 < δ) (n : ℕ) (Y : Coordinates n)
    (hY : δ ≤ empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ⟨n,Y⟩) :
    smoothDensityPartitionInner α δ n Y=0 :=
  smoothNumberPartition_above _ ((le_div_iff₀ hδ).mpr (by simpa only [one_mul] using hY))
lemma smoothDensityPartitionOuter_below (α δ : ℝ) (hδ : 0 < δ) (n : ℕ) (Y : Coordinates n)
    (hY : empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ⟨n,Y⟩ ≤ δ/2) :
    smoothDensityPartitionOuter α δ n Y=0 :=
  (smoothNumberPartition_below _ ((div_le_iff₀ hδ).mpr (by linarith only [hY]))).2

/-- Actual squared increment constant for the source smooth density cutoffs. -/
theorem exists_smoothDensityPartition_increment :
    ∃ K : ℝ, 0 < K ∧ ∀ (δ : ℝ), 0 < δ → ∀ (α : ℝ) (n : ℕ) (Y : Coordinates (n+1)),
      |smoothDensityPartitionInner α δ (n+1) Y-smoothDensityPartitionInner α δ n (fun i => Y i.succ)|^2+
      |smoothDensityPartitionOuter α δ (n+1) Y-smoothDensityPartitionOuter α δ n (fun i => Y i.succ)|^2 ≤
      K*δ⁻¹^2*α⁻¹^4 := by
  obtain ⟨Lχ,Lη,hχ,hη⟩ := exists_smoothNumberPartition_lipschitz
  refine ⟨(Lχ:ℝ)^2+(Lη:ℝ)^2+1,by positivity,?_⟩
  intro δ hδ α n Y
  let d1 := empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ⟨n+1,Y⟩
  let d0 := empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ⟨n,fun i => Y i.succ⟩
  have hd : |d1-d0| ≤ (α^2)⁻¹ := by
    have h := empiricalOrbitDistance_increment n (Real.toNNReal ((α^2)⁻¹))
      (fieldDensityMeasure StrongCoupling.Pekar.centeredField) Y
    simpa only [d1,d0,empiricalOrbitDistance,scaledEmpiricalConfigurationMeasure,
      Real.coe_toNNReal _ (inv_nonneg.mpr (sq_nonneg α))] using h
  have hp : |d1/δ-d0/δ| ≤ δ⁻¹*(α^2)⁻¹ := by
    rw [←sub_div,abs_div,abs_of_pos hδ,div_eq_mul_inv]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hd (inv_nonneg.mpr hδ.le)
  have hχ' := hχ.dist_le_mul (d1/δ) (d0/δ)
  have hη' := hη.dist_le_mul (d1/δ) (d0/δ)
  rw [Real.dist_eq,Real.dist_eq] at hχ' hη'
  have hχb := hχ'.trans (mul_le_mul_of_nonneg_left hp Lχ.coe_nonneg)
  have hηb := hη'.trans (mul_le_mul_of_nonneg_left hp Lη.coe_nonneg)
  have hχs := pow_le_pow_left₀ (abs_nonneg _) hχb 2
  have hηs := pow_le_pow_left₀ (abs_nonneg _) hηb 2
  have he : (δ⁻¹*(α^2)⁻¹)^2=δ⁻¹^2*α⁻¹^4 := by rw [inv_pow]; ring
  change _ ≤ _
  calc
    _ ≤ ((Lχ:ℝ)*(δ⁻¹*(α^2)⁻¹))^2+((Lη:ℝ)*(δ⁻¹*(α^2)⁻¹))^2 := add_le_add hχs hηs
    _ = ((Lχ:ℝ)^2+(Lη:ℝ)^2)*(δ⁻¹^2*α⁻¹^4) := by simp only [mul_pow,inv_pow]; ring
    _ ≤ ((Lχ:ℝ)^2+(Lη:ℝ)^2+1)*δ⁻¹^2*α⁻¹^4 := by
      have h := mul_le_mul_of_nonneg_right
        (show (Lχ:ℝ)^2+(Lη:ℝ)^2 ≤ (Lχ:ℝ)^2+(Lη:ℝ)^2+1 by linarith)
        (mul_nonneg (sq_nonneg δ⁻¹) (by positivity : 0 ≤ α⁻¹^4))
      nlinarith only [h]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}

def smoothFiberDensityPartitionInnerInput (b : HilbertBasis J ℂ OneBoson)
    (α δ : ℝ) (u : (jointMomentumNumber b).domain) : (jointMomentumNumber b).domain :=
  realConfigurationFiberInput (smoothDensityPartitionInner α δ)
    (smoothDensityPartitionInner_measurable α δ)
    (fun n Y => (configuration_partition_component_bound _ _ (smoothDensityPartition_identity α δ n Y)).1)
    (smoothDensityPartitionInner_permutation α δ) b (smoothDensityPartitionInner_shift α δ) u

def smoothFiberDensityPartitionOuterInput (b : HilbertBasis J ℂ OneBoson)
    (α δ : ℝ) (u : (jointMomentumNumber b).domain) : (jointMomentumNumber b).domain :=
  realConfigurationFiberInput (smoothDensityPartitionOuter α δ)
    (smoothDensityPartitionOuter_measurable α δ)
    (fun n Y => (configuration_partition_component_bound _ _ (smoothDensityPartition_identity α δ n Y)).2)
    (smoothDensityPartitionOuter_permutation α δ) b (smoothDensityPartitionOuter_shift α δ) u

theorem smoothFiberDensityPartitionInputs_norm (b : HilbertBasis J ℂ OneBoson)
    (α δ : ℝ) (u : (jointMomentumNumber b).domain) :
    ‖(smoothFiberDensityPartitionInnerInput b α δ u).val‖^2+
      ‖(smoothFiberDensityPartitionOuterInput b α δ u).val‖^2=‖u.val‖^2 :=
  realConfigurationMultiplier_partition_norm _ _
    (smoothDensityPartitionInner_measurable α δ) (smoothDensityPartitionOuter_measurable α δ)
    (smoothDensityPartition_identity α δ) (smoothDensityPartitionInner_permutation α δ)
    (smoothDensityPartitionOuter_permutation α δ) u.val

theorem smoothFiberDensityPartitionOuterInput_supported (b : HilbertBasis J ℂ OneBoson)
    (α δ : ℝ) (hδ : 0 < δ) (u : (jointMomentumNumber b).domain) :
    FiberConfigurationSupported (smoothFiberDensityPartitionOuterInput b α δ u).val
      {c | δ/2 ≤ empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c} := by
  intro n
  have hk := realConfigurationMultiplier_kernel
    (smoothDensityPartitionOuter α δ)
    (smoothDensityPartitionOuter_measurable α δ)
    (fun n Y => (configuration_partition_component_bound _ _ (smoothDensityPartition_identity α δ n Y)).2)
    (smoothDensityPartitionOuter_permutation α δ) u.val n
  filter_upwards [hk] with Y hY
  intro hnot
  have hd : boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField)
      (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) Y) ≤ δ/2 := (lt_of_not_ge hnot).le
  have hz := smoothDensityPartitionOuter_below α δ hδ n Y hd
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

theorem smoothFiberDensityPartitionInnerInput_cutoff (b : HilbertBasis J ℂ OneBoson)
    (α δ : ℝ) (N : ℕ) (u : (jointMomentumNumber b).domain)
    (hu : cutoff Sector N u.val=u.val) :
    cutoff Sector N (smoothFiberDensityPartitionInnerInput b α δ u).val=
      (smoothFiberDensityPartitionInnerInput b α δ u).val := by
  change cutoff Sector N (realConfigurationMultiplier _ _ _ _ u.val)=_
  rw [realConfigurationMultiplier_cutoff,hu]
  rfl

theorem smoothFiberDensityPartitionOuterInput_cutoff (b : HilbertBasis J ℂ OneBoson)
    (α δ : ℝ) (N : ℕ) (u : (jointMomentumNumber b).domain)
    (hu : cutoff Sector N u.val=u.val) :
    cutoff Sector N (smoothFiberDensityPartitionOuterInput b α δ u).val=
      (smoothFiberDensityPartitionOuterInput b α δ u).val := by
  change cutoff Sector N (realConfigurationMultiplier _ _ _ _ u.val)=_
  rw [realConfigurationMultiplier_cutoff,hu]
  rfl

theorem smoothFiberDensityPartitionInnerInput_supported (b : HilbertBasis J ℂ OneBoson)
    (α δ : ℝ) (hδ : 0 < δ) (u : (jointMomentumNumber b).domain) :
    FiberConfigurationSupported (smoothFiberDensityPartitionInnerInput b α δ u).val
      {c | empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c < δ} := by
  intro n
  have hk := realConfigurationMultiplier_kernel
    (smoothDensityPartitionInner α δ)
    (smoothDensityPartitionInner_measurable α δ)
    (fun n Y => (configuration_partition_component_bound _ _ (smoothDensityPartition_identity α δ n Y)).1)
    (smoothDensityPartitionInner_permutation α δ) u.val n
  filter_upwards [hk] with Y hY
  intro hnot
  have hd : δ ≤ boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField)
      (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) Y) := le_of_not_gt hnot
  have hz := smoothDensityPartitionInner_above α δ hδ n Y hd
  change SpatialInteraction.physicalSector n (realConfigurationMultiplier _ _ _ _ u.val n) Y=0
  rw [hY,hz,Complex.ofReal_zero,zero_smul]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons
variable (a : ∀ n, Coordinates n → ℝ) (ha : ∀ n, Measurable (a n))
  (hb : ∀ n Y, |a n Y| ≤ 1)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)

/-- Any scalar sector diagonal commutes on its original maximal domain.
In particular this covers both N^(1/2) and (N+1)^(1/2). -/
theorem realConfigurationMultiplier_scalarDiagonal (c : ℕ → ℝ)
    (u : (scalarDiagonal Sector c).domain) :
    ∃ hM : realConfigurationMultiplier a ha hb hp u.val ∈ (scalarDiagonal Sector c).domain,
      scalarDiagonal Sector c ⟨realConfigurationMultiplier a ha hb hp u.val,hM⟩=
        realConfigurationMultiplier a ha hb hp (scalarDiagonal Sector c u) := by
  let M := realConfigurationMultiplier a ha hb hp
  let v := M (scalarDiagonal Sector c u)
  have hv (n : ℕ) : (c n:ℂ) • M u.val n=v n := by
    change (c n:ℂ) • sectorSpatialMultiplier (fun n Y => (a n Y:ℂ))
      (fun n => Complex.continuous_ofReal.measurable.comp (ha n))
      (fun n Y => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hb n Y)
      (fun n τ Y => congrArg Complex.ofReal (hp n τ Y)) n (u.val n)=_
    change _=sectorSpatialMultiplier (fun n Y => (a n Y:ℂ))
      (fun n => Complex.continuous_ofReal.measurable.comp (ha n))
      (fun n Y => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hb n Y)
      (fun n τ Y => congrArg Complex.ofReal (hp n τ Y)) n ((c n:ℂ) • u.val n)
    exact (map_smul _ _ _).symm
  have hM : M u.val ∈ (scalarDiagonal Sector c).domain := by
    change Memℓp (fun n => (c n:ℂ) • M u.val n) 2
    have he : (fun n => (c n:ℂ) • M u.val n)=(v : ∀ n, Sector n) := funext hv
    rw [he]
    exact v.property
  refine ⟨hM,?_⟩
  apply lp.ext
  funext n
  exact hv n

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons
variable (a : ∀ n, Coordinates n → ℝ) (ha : ∀ n, Measurable (a n))
  (hb : ∀ n Y, |a n Y| ≤ 1)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)

theorem realConfigurationMultiplier_phononForm_mem (u : PhononNumberFormGraph) :
    realConfigurationMultiplier a ha hb hp u.val ∈ (shiftedNumberPower Sector (1/2)).domain := by
  let v : (shiftedNumberPower Sector (1/2)).domain := u
  exact (realConfigurationMultiplier_scalarDiagonal a ha hb hp (fun n => ((n:ℝ)+1)^(1/2:ℝ)) v).choose

def realConfigurationPhononFormInput (u : PhononNumberFormGraph) : PhononNumberFormGraph :=
  ⟨realConfigurationMultiplier a ha hb hp u.val,realConfigurationMultiplier_phononForm_mem a ha hb hp u⟩

theorem realConfigurationPhononFormInput_val (u : PhononNumberFormGraph) :
    (realConfigurationPhononFormInput a ha hb hp u).val=realConfigurationMultiplier a ha hb hp u.val := rfl

theorem realConfigurationPhononFormInput_embedding (u : PhononNumberFormGraph) :
    numberDomainEmbedding (1/2) (by norm_num) (realConfigurationPhononFormInput a ha hb hp u)=
      realConfigurationMultiplier a ha hb hp (numberDomainEmbedding (1/2) (by norm_num) u) := by
  rw [numberDomainEmbedding_apply,numberDomainEmbedding_apply]
  rfl

theorem realConfigurationPhononFormInput_half_val (u : PhononNumberFormGraph) :
    (numberHalfWeightedInput (realConfigurationPhononFormInput a ha hb hp u)).val=
      realConfigurationMultiplier a ha hb hp (numberHalfWeightedInput u).val :=
  realConfigurationPhononFormInput_embedding a ha hb hp u

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}

theorem alphaFiberNumberMap_embedding (B : HilbertBasis J ℂ OneBoson) (α : ℝ) (hα : 1 ≤ α)
    (u : AlphaMomentumNumberGraph B α) :
    numberDomainEmbedding (1/2) (by norm_num) (alphaFiberNumberMap B α hα u)=alphaFiberAmbient B α u :=
  alphaFiberNumberLinear_embedding B α (by linarith) u

theorem configurationFiberNumberMap_localization
    (a : ∀ n, Coordinates n → ℝ) (ha : ∀ n, Measurable (a n))
    (hb : ∀ n Y, |a n Y| ≤ 1)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)
    (B : HilbertBasis J ℂ OneBoson) (hInv : ∀ n q Y, a n (configurationShift n q Y)=a n Y)
    (α : ℝ) (hα : 1 ≤ α) (u : (jointMomentumNumber B).domain) :
    alphaFiberNumberMap B α hα
      (fiberPhysicalGraphLift B α hα (realConfigurationFiberInput a ha hb hp B hInv u))=
      realConfigurationPhononFormInput a ha hb hp (alphaFiberNumberMap B α hα (fiberPhysicalGraphLift B α hα u)) := by
  apply Subtype.ext
  have he : numberDomainEmbedding (1/2) (by norm_num)
      (alphaFiberNumberMap B α hα (fiberPhysicalGraphLift B α hα (realConfigurationFiberInput a ha hb hp B hInv u)))=
      numberDomainEmbedding (1/2) (by norm_num)
        (realConfigurationPhononFormInput a ha hb hp (alphaFiberNumberMap B α hα (fiberPhysicalGraphLift B α hα u))) := by
    calc
      _ = alphaFiberAmbient B α (fiberPhysicalGraphLift B α hα (realConfigurationFiberInput a ha hb hp B hInv u)) :=
        alphaFiberNumberMap_embedding B α hα _
      _ = (realConfigurationFiberInput a ha hb hp B hInv u).val := fiberPhysicalGraphLift_ambient B α hα _
      _ = realConfigurationMultiplier a ha hb hp u.val := rfl
      _ = realConfigurationMultiplier a ha hb hp
          (numberDomainEmbedding (1/2) (by norm_num) (alphaFiberNumberMap B α hα (fiberPhysicalGraphLift B α hα u))) := by
        rw [alphaFiberNumberMap_embedding,fiberPhysicalGraphLift_ambient]
      _ = _ := (realConfigurationPhononFormInput_embedding a ha hb hp _).symm
  rw [numberDomainEmbedding_apply,numberDomainEmbedding_apply] at he
  change (alphaFiberNumberMap B α hα
    (fiberPhysicalGraphLift B α hα (realConfigurationFiberInput a ha hb hp B hInv u))).val=
    (realConfigurationPhononFormInput a ha hb hp (alphaFiberNumberMap B α hα (fiberPhysicalGraphLift B α hα u))).val at he
  exact he

end Spatial.Analysis

end
end
