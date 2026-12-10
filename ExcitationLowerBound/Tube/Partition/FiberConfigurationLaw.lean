import ExcitationLowerBound.Center.Measure.BochnerDiagonalGraphs
import ExcitationLowerBound.Center.Measure.CenterResponseCovariance
import ExcitationLowerBound.Center.Measure.CollectiveCenterInsertionAlgebra
import ExcitationLowerBound.Center.Measure.JointConfigurationIntegrals
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.Fourier
import StrongCoupling.Spatial.Analysis.SeriesDomination
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Fourier.ConfigurationTranslations

/-!
# Fiber Configuration Law
-/

section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators
namespace Spatial.Analysis
open Spatial.Bosons

def empiricalInsertCoordinates (n : ℕ) (p : Coordinates n × Spatial.EuclideanSpace3) : Coordinates (n+1) :=
  Fin.cons p.2 p.1

theorem continuous_empiricalInsertCoordinates (n : ℕ) : Continuous (empiricalInsertCoordinates n) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_snd
  · exact (continuous_apply j).comp continuous_fst

theorem empiricalConfigurationMeasure_insert (n : ℕ) (c : ℝ≥0)
    (p : Coordinates n × Spatial.EuclideanSpace3) :
    empiricalConfigurationMeasure c (empiricalInsertCoordinates n p)=
      empiricalConfigurationMeasure c p.1+c • Measure.dirac p.2 := by
  unfold empiricalConfigurationMeasure empiricalInsertCoordinates
  simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,smul_add]
  exact add_comm _ _

def empiricalCenterIncrement (n : ℕ) (c : ℝ≥0) (δ : ℝ)
    (p : Coordinates n × Spatial.EuclideanSpace3) : Spatial.EuclideanSpace3 :=
  empiricalCollectiveCenter (n+1) c δ (empiricalInsertCoordinates n p)-
    empiricalCollectiveCenter n c δ p.1

theorem measurable_empiricalCenterIncrement (n : ℕ) (c : ℝ≥0) (δ : ℝ)
    (hδ : 0 < δ) (hδε : δ ≤ collectiveCenterTubeRadius) :
    Measurable (empiricalCenterIncrement n c δ) :=
  ((measurable_empiricalCollectiveCenter (n+1) c δ hδ hδε).comp
    (continuous_empiricalInsertCoordinates n).measurable).sub
      ((measurable_empiricalCollectiveCenter n c δ hδ hδε).comp measurable_fst)

theorem empiricalCenterIncrement_eq (n : ℕ) (c : ℝ≥0) (δ : ℝ)
    (p : Coordinates n × Spatial.EuclideanSpace3)
    (hY : p.1 ∈ empiricalCenterTube n c δ)
    (hYa : empiricalInsertCoordinates n p ∈ empiricalCenterTube (n+1) c δ) :
    empiricalCenterIncrement n c δ p=
      collectiveCenter (empiricalConfigurationMeasure c p.1+c • Measure.dirac p.2)-
        collectiveCenter (empiricalConfigurationMeasure c p.1) := by
  classical
  simp only [empiricalCenterIncrement,empiricalCollectiveCenter,ite_eq_left hY,ite_eq_left hYa,
    empiricalConfigurationMeasure_insert]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis
open Spatial.Bosons

theorem empiricalConfigurationMeasure_head_tail (n : ℕ) (c : ℝ≥0) (Y : Coordinates (n+1)) :
    empiricalConfigurationMeasure c Y=empiricalConfigurationMeasure c (fun i => Y i.succ)+c • Measure.dirac (Y 0) := by
  have he : empiricalInsertCoordinates n ((fun i => Y i.succ),Y 0)=Y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  rw [←empiricalConfigurationMeasure_insert n c ((fun i => Y i.succ),Y 0),he]

theorem empiricalOrbitDistance_increment (n : ℕ) (c : ℝ≥0)
    (ref : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ref] (Y : Coordinates (n+1)) :
    |boundedLipschitzOrbitDistance ref (empiricalConfigurationMeasure c Y)-
      boundedLipschitzOrbitDistance ref (empiricalConfigurationMeasure c (fun i => Y i.succ))| ≤ (c:ℝ) := by
  have h := boundedLipschitzOrbitDistance_lipschitz_finite ref (empiricalConfigurationMeasure c Y)
    (empiricalConfigurationMeasure c (fun i => Y i.succ))
  rw [empiricalConfigurationMeasure_head_tail n c Y,
    boundedLipschitzDistance_symm] at h
  rw [empiricalConfigurationMeasure_head_tail n c Y]
  exact h.trans (boundedLipschitzDistance_add_atom (empiricalConfigurationMeasure c (fun i => Y i.succ)) c (Y 0))

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

def sinePartitionClip (t : ℝ) : ℝ := min 1 (max 0 t)
def sinePartitionAngle (t : ℝ) : ℝ := (Real.pi/2)*sinePartitionClip t
def sinePartitionFirst (t : ℝ) : ℝ := Real.cos (sinePartitionAngle t)
def sinePartitionSecond (t : ℝ) : ℝ := Real.sin (sinePartitionAngle t)

theorem sinePartitionClip_lipschitz : LipschitzWith 1 sinePartitionClip :=
  (LipschitzWith.id.const_max 0).const_min 1

theorem sinePartition_identity (t : ℝ) :
    sinePartitionFirst t^2+sinePartitionSecond t^2=1 := by
  exact Real.cos_sq_add_sin_sq (sinePartitionAngle t)

theorem sinePartition_left (t : ℝ) (ht : t ≤ 0) :
    sinePartitionFirst t=1 ∧ sinePartitionSecond t=0 := by
  simp only [sinePartitionFirst,sinePartitionSecond,sinePartitionAngle,sinePartitionClip,
    max_eq_left ht,min_eq_right (by norm_num : (0:ℝ) ≤ 1),mul_zero,Real.cos_zero,Real.sin_zero,and_self]

theorem sinePartition_right (t : ℝ) (ht : 1 ≤ t) :
    sinePartitionFirst t=0 ∧ sinePartitionSecond t=1 := by
  have h0 : 0 ≤ t := zero_le_one.trans ht
  simp only [sinePartitionFirst,sinePartitionSecond,sinePartitionAngle,sinePartitionClip,
    max_eq_right h0,min_eq_left ht,mul_one,Real.cos_pi_div_two,Real.sin_pi_div_two,and_self]

theorem sinePartition_increment (t s : ℝ) :
    |sinePartitionFirst t-sinePartitionFirst s|^2+
      |sinePartitionSecond t-sinePartitionSecond s|^2 ≤ Real.pi^2*|t-s|^2 := by
  have hclip : |sinePartitionClip t-sinePartitionClip s| ≤ |t-s| := by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using sinePartitionClip_lipschitz.dist_le_mul t s
  have hangle : |sinePartitionAngle t-sinePartitionAngle s| ≤ (Real.pi/2)*|t-s| := by
    unfold sinePartitionAngle
    rw [←mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ Real.pi/2)]
    exact mul_le_mul_of_nonneg_left hclip (by positivity)
  have hcos : |sinePartitionFirst t-sinePartitionFirst s| ≤ |sinePartitionAngle t-sinePartitionAngle s| := by
    simpa only [sinePartitionFirst,Real.dist_eq,NNReal.coe_one,one_mul] using
      Real.lipschitzWith_cos.dist_le_mul (sinePartitionAngle t) (sinePartitionAngle s)
  have hsin : |sinePartitionSecond t-sinePartitionSecond s| ≤ |sinePartitionAngle t-sinePartitionAngle s| := by
    simpa only [sinePartitionSecond,Real.dist_eq,NNReal.coe_one,one_mul] using
      Real.lipschitzWith_sin.dist_le_mul (sinePartitionAngle t) (sinePartitionAngle s)
  have hc := hcos.trans hangle
  have hs := hsin.trans hangle
  have hc2 := pow_le_pow_left₀ (abs_nonneg _) hc 2
  have hs2 := pow_le_pow_left₀ (abs_nonneg _) hs 2
  nlinarith [sq_nonneg (Real.pi*|t-s|)]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis
open Spatial.Bosons

def densityPartitionParameter (c : ℝ≥0) (δ : ℝ) (n : ℕ) (Y : Coordinates n) : ℝ :=
  (boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField)
    (empiricalConfigurationMeasure c Y)-δ/2)/(δ/2)

def densityPartitionInner (c : ℝ≥0) (δ : ℝ) (n : ℕ) (Y : Coordinates n) : ℝ :=
  sinePartitionFirst (densityPartitionParameter c δ n Y)

def densityPartitionOuter (c : ℝ≥0) (δ : ℝ) (n : ℕ) (Y : Coordinates n) : ℝ :=
  sinePartitionSecond (densityPartitionParameter c δ n Y)

theorem densityPartition_identity (c : ℝ≥0) (δ : ℝ) (n : ℕ) (Y : Coordinates n) :
    densityPartitionInner c δ n Y^2+densityPartitionOuter c δ n Y^2=1 :=
  sinePartition_identity _

theorem densityPartitionInner_measurable (c : ℝ≥0) (δ : ℝ) (n : ℕ) :
    Measurable (densityPartitionInner c δ n) := by
  have hd := (weightedEmpiricalOrbitDistance_continuous n (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c).measurable
  have hp : Measurable (densityPartitionParameter c δ n) :=
    (hd.sub_const _).div_const _
  unfold densityPartitionInner sinePartitionFirst sinePartitionAngle sinePartitionClip
  fun_prop

theorem densityPartitionOuter_measurable (c : ℝ≥0) (δ : ℝ) (n : ℕ) :
    Measurable (densityPartitionOuter c δ n) := by
  have hd := (weightedEmpiricalOrbitDistance_continuous n (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c).measurable
  have hp : Measurable (densityPartitionParameter c δ n) :=
    (hd.sub_const _).div_const _
  unfold densityPartitionOuter sinePartitionSecond sinePartitionAngle sinePartitionClip
  fun_prop

theorem densityPartitionInner_permutation (c : ℝ≥0) (δ : ℝ) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (Y : Coordinates n) :
    densityPartitionInner c δ n (fun i => Y (σ i))=densityPartitionInner c δ n Y := by
  unfold densityPartitionInner densityPartitionParameter
  have he : empiricalConfigurationMeasure c (fun i => Y (σ i))=empiricalConfigurationMeasure c Y := by
    convert empiricalConfigurationMeasure_permutation c Y σ using 1; rfl
  rw [he]

theorem densityPartitionOuter_permutation (c : ℝ≥0) (δ : ℝ) (n : ℕ)
    (σ : Equiv.Perm (Fin n)) (Y : Coordinates n) :
    densityPartitionOuter c δ n (fun i => Y (σ i))=densityPartitionOuter c δ n Y := by
  unfold densityPartitionOuter densityPartitionParameter
  have he : empiricalConfigurationMeasure c (fun i => Y (σ i))=empiricalConfigurationMeasure c Y := by
    convert empiricalConfigurationMeasure_permutation c Y σ using 1; rfl
  rw [he]

theorem densityPartitionInner_above (c : ℝ≥0) (δ : ℝ) (hδ : 0 < δ)
    (n : ℕ) (Y : Coordinates n)
    (hY : δ ≤ boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField) (empiricalConfigurationMeasure c Y)) :
    densityPartitionInner c δ n Y=0 := by
  apply (sinePartition_right _ ?_).1
  change 1 ≤ (_-δ/2)/(δ/2)
  apply (le_div_iff₀ (by positivity : 0 < δ/2)).mpr
  linarith only [hY]

theorem densityPartitionOuter_below (c : ℝ≥0) (δ : ℝ) (hδ : 0 < δ)
    (n : ℕ) (Y : Coordinates n)
    (hY : boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField) (empiricalConfigurationMeasure c Y) ≤ δ/2) :
    densityPartitionOuter c δ n Y=0 := by
  apply (sinePartition_left _ ?_).2
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hY) (by positivity)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem fock_real_partition_norm_sq (a b : ∀ n, Coordinates n → ℝ)
    (u v w : BosonicFockSpace)
    (hpart : ∀ n, ∀ᵐ Y ∂sectorMeasure n, (a n Y)^2+(b n Y)^2=1)
    (hv : ∀ n, ∀ᵐ Y ∂sectorMeasure n, SpatialInteraction.physicalSector n (v n) Y=
      (a n Y:ℂ) • SpatialInteraction.physicalSector n (u n) Y)
    (hw : ∀ n, ∀ᵐ Y ∂sectorMeasure n, SpatialInteraction.physicalSector n (w n) Y=
      (b n Y:ℂ) • SpatialInteraction.physicalSector n (u n) Y) :
    ‖v‖^2+‖w‖^2=‖u‖^2 := by
  have hsector (n : ℕ) : ‖v n‖^2+‖w n‖^2=‖u n‖^2 := by
    have he := l2_real_partition_norm_sq (sectorMeasure n) (a n) (b n)
      (SpatialInteraction.physicalSector n (u n)) (SpatialInteraction.physicalSector n (v n))
      (SpatialInteraction.physicalSector n (w n)) (hpart n) (hv n) (hw n)
    simpa only [LinearIsometry.norm_map] using he
  have hvS : Summable (fun n => ‖v n‖^2) := (memℓp_two_iff_sq _).mp (lp.memℓp v)
  have hwS : Summable (fun n => ‖w n‖^2) := (memℓp_two_iff_sq _).mp (lp.memℓp w)
  rw [lp_norm_sq v,lp_norm_sq w,lp_norm_sq u,←hvS.tsum_add hwS]
  exact tsum_congr hsector

theorem realConfigurationMultiplier_partition_norm
    (a b : ∀ n, Coordinates n → ℝ) (ha : ∀ n, Measurable (a n)) (hb : ∀ n, Measurable (b n))
    (hpart : ∀ n Y, (a n Y)^2+(b n Y)^2=1)
    (hpa : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)
    (hpb : ∀ n (τ : Equiv.Perm (Fin n)) Y, b n (fun i => Y (τ i))=b n Y)
    (u : BosonicFockSpace) :
    ‖realConfigurationMultiplier a ha (fun n Y => (configuration_partition_component_bound _ _ (hpart n Y)).1) hpa u‖^2+
    ‖realConfigurationMultiplier b hb (fun n Y => (configuration_partition_component_bound _ _ (hpart n Y)).2) hpb u‖^2=‖u‖^2 := by
  apply fock_real_partition_norm_sq a b
  · exact fun n => ae_of_all _ (hpart n)
  · exact realConfigurationMultiplier_kernel _ _ _ _ u
  · exact realConfigurationMultiplier_kernel _ _ _ _ u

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

/-- The literal broad-envelope representative on the original physical Fock
space: every phonon coordinate is shifted by the electron coordinate. -/
def broadEnvelopeRepresentative (b : HilbertBasis J ℂ OneBoson)
    (ξ : Lp ℂ 2 (volume : Measure Spatial.EuclideanSpace3))
    (u : BosonicFockSpace) (x : Spatial.EuclideanSpace3) : BosonicFockSpace :=
  ξ x • fockTranslation b x u

lemma broadEnvelopeRepresentative_stronglyMeasurable (b : HilbertBasis J ℂ OneBoson)
    (ξ : Lp ℂ 2 (volume : Measure Spatial.EuclideanSpace3)) (u : BosonicFockSpace) :
    StronglyMeasurable (broadEnvelopeRepresentative b ξ u) :=
  (Lp.stronglyMeasurable ξ).smul (fockTranslation_strong_continuous b u).stronglyMeasurable

lemma broadEnvelopeRepresentative_memLp (b : HilbertBasis J ℂ OneBoson)
    (ξ : Lp ℂ 2 (volume : Measure Spatial.EuclideanSpace3)) (u : BosonicFockSpace) :
    MemLp (broadEnvelopeRepresentative b ξ u) 2 volume := by
  apply (Lp.memLp ξ).of_le_mul (c := ‖u‖)
    (broadEnvelopeRepresentative_stronglyMeasurable b ξ u).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun x => by
    simp only [broadEnvelopeRepresentative,norm_smul,LinearIsometryEquiv.norm_map]
    exact (mul_comm _ _).le)

/-- Source envelope on the EXISTING electron/Fock Bochner L² carrier. -/
def broadEnvelopeVector (b : HilbertBasis J ℂ OneBoson)
    (ξ : Lp ℂ 2 (volume : Measure Spatial.EuclideanSpace3))
    (u : BosonicFockSpace) : ElectronPhononSpace :=
  (broadEnvelopeRepresentative_memLp b ξ u).toLp _

lemma broadEnvelopeVector_ae (b : HilbertBasis J ℂ OneBoson)
    (ξ : Lp ℂ 2 (volume : Measure Spatial.EuclideanSpace3)) (u : BosonicFockSpace) :
    broadEnvelopeVector b ξ u =ᵐ[volume] broadEnvelopeRepresentative b ξ u :=
  MemLp.coeFn_toLp _

lemma broadEnvelopeVector_norm (b : HilbertBasis J ℂ OneBoson)
    (ξ : Lp ℂ 2 (volume : Measure Spatial.EuclideanSpace3)) (u : BosonicFockSpace) :
    ‖broadEnvelopeVector b ξ u‖=‖ξ‖*‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [l2_norm_sq (𝕜 := ℂ)]
  calc
    _ = ∫ x, ‖ξ x‖^2*‖u‖^2 := by
      apply integral_congr_ae
      filter_upwards [broadEnvelopeVector_ae b ξ u] with x hx
      rw [hx]
      simp only [broadEnvelopeRepresentative,norm_smul,LinearIsometryEquiv.norm_map,mul_pow]
    _ = (‖ξ‖*‖u‖)^2 := by
      rw [integral_mul_const,← l2_norm_sq (𝕜 := ℂ),mul_pow]

/-- The same literal envelope is linear in the original physical Fock vector. -/
def broadEnvelopeLinear (b : HilbertBasis J ℂ OneBoson)
    (ξ : Lp ℂ 2 (volume : Measure Spatial.EuclideanSpace3)) :
    BosonicFockSpace →ₗ[ℂ] ElectronPhononSpace where
  toFun := broadEnvelopeVector b ξ
  map_add' u v := by
    apply Lp.ext
    filter_upwards [broadEnvelopeVector_ae b ξ (u+v),broadEnvelopeVector_ae b ξ u,
      broadEnvelopeVector_ae b ξ v,Lp.coeFn_add (broadEnvelopeVector b ξ u)
        (broadEnvelopeVector b ξ v)] with x ha hu hv hs
    rw [ha,hs,Pi.add_apply,hu,hv]
    simp only [broadEnvelopeRepresentative,map_add,smul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [broadEnvelopeVector_ae b ξ (c • u),broadEnvelopeVector_ae b ξ u,
      Lp.coeFn_smul c (broadEnvelopeVector b ξ u)] with x ha hu hs
    change broadEnvelopeVector b ξ (c • u) x = (c • broadEnvelopeVector b ξ u) x
    rw [ha,hs,Pi.smul_apply,hu]
    simp only [broadEnvelopeRepresentative,map_smul,smul_smul,mul_comm]

/-- Every normalized source envelope gives an isometry on the original
Fock space, before any form-domain or energy assertion is made. -/
def broadEnvelopeIsometry (b : HilbertBasis J ℂ OneBoson)
    (ξ : Lp ℂ 2 (volume : Measure Spatial.EuclideanSpace3)) (hξ : ‖ξ‖=1) :
    BosonicFockSpace →ₗᵢ[ℂ] ElectronPhononSpace where
  toLinearMap := broadEnvelopeLinear b ξ
  norm_map' u := by
    change ‖broadEnvelopeVector b ξ u‖=‖u‖
    rw [broadEnvelopeVector_norm,hξ,one_mul]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis
open Spatial.Bosons

def fiberConfigurationSectorMeasure (u : BosonicFockSpace) (n : ℕ) : Measure (Coordinates n) :=
  l2DensityMeasure (sectorMeasure n) (SpatialInteraction.physicalSector n (u n))

def fiberConfigurationMeasure (u : BosonicFockSpace) : Measure JointConfiguration :=
  Measure.sum (fun n => Measure.map (Sigma.mk n) (fiberConfigurationSectorMeasure u n))

theorem fiberConfigurationSectorMap_univ (u : BosonicFockSpace) (n : ℕ) :
    Measure.map (Sigma.mk n : Coordinates n → JointConfiguration)
      (fiberConfigurationSectorMeasure u n) univ = ENNReal.ofReal (‖u n‖^2) := by
  rw [Measure.map_apply (jointConfiguration_sigmaMk_measurable n) MeasurableSet.univ,preimage_univ]
  change l2DensityMeasure (sectorMeasure n) (SpatialInteraction.physicalSector n (u n)) univ = _
  rw [l2DensityMeasure_univ]
  exact congrArg (fun r : ℝ => ENNReal.ofReal (r^2)) ((SpatialInteraction.physicalSector n).norm_map (u n))

theorem fiberConfigurationMeasure_univ (u : BosonicFockSpace) :
    fiberConfigurationMeasure u univ = ENNReal.ofReal (‖u‖^2) := by
  rw [fiberConfigurationMeasure,Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [fiberConfigurationSectorMap_univ]
  have hs : Summable (fun n => ‖u n‖^2) := (memℓp_two_iff_sq _).mp u.property
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg ‖u n‖) hs,← lp_norm_sq u]

instance (u : BosonicFockSpace) : IsFiniteMeasure (fiberConfigurationMeasure u) where
  measure_univ_lt_top := by rw [fiberConfigurationMeasure_univ]; exact ENNReal.ofReal_lt_top

theorem fiberConfigurationMeasure_mass (u : BosonicFockSpace) :
    (fiberConfigurationMeasure u).real univ = ‖u‖^2 := by
  rw [Measure.real,fiberConfigurationMeasure_univ,ENNReal.toReal_ofReal (sq_nonneg _)]

theorem fiberConfigurationMeasure_isProbability (u : BosonicFockSpace) (hu : ‖u‖=1) :
    IsProbabilityMeasure (fiberConfigurationMeasure u) where
  measure_univ := by rw [fiberConfigurationMeasure_univ,hu,one_pow,ENNReal.ofReal_one]

end Spatial.Analysis

end
end
