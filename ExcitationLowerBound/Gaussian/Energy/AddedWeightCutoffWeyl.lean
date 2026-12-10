import ExcitationLowerBound.Coherent.Ordering.ConstantWeylNumberEnergy
import ExcitationLowerBound.Envelope.BroadEnvelopeLowerTransfer
import ExcitationLowerBound.Gaussian.Energy.GaussianLiftWeightedPairing
import ExcitationLowerBound.Gaussian.Kernel.ProductUnitaryDensityMarginal
import ExcitationLowerBound.Ground.Displacement.FreeFormRadialNumberGraph
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Classical.Hessian.Covariance
import StrongCoupling.Spatial.Analysis.L2Quotient
import StrongCoupling.Spatial.Energy.BoundedFormEvaluation
import StrongCoupling.Spatial.Energy.ConfigurationWeightedFieldDomains
import StrongCoupling.Spatial.Occupation.FiniteModeDiagonalForm

/-!
# Added Weight Cutoff Weyl
-/

section

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators

theorem gaussianLift_weighted_alpha_identity {J : Type*} (B : HilbertBasis J ℂ OneBoson)
    (α δ : ℝ) (ha : 1 ≤ α) (hδ : δ ≤ centerLiftTubeRadius)
    (hsmall : (α ^ 2)⁻¹ < collectiveCenterWorkingRadius / 4)
    (u : centerTubeFockSpace α δ) (hu : u.val ∈ (jointMomentumNumber B).domain)
    (m : ∀ n, Coordinates (n + 1) → ℂ) (hm : ∀ n, Measurable (m n))
    (r : ℝ) (hr : 0 ≤ r) (hb : ∀ n K, ‖m n K‖ ≤ r)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
      m n (coordinatePermutation (n + 1) (extendSpectator n τ) K) = m n K)
    (ht : ∀ n x K, m n (configurationShift (n + 1) x K) = m n K)
    (g : OneBoson) (N : ℕ) (hcut : cutoff Sector N u.val = u.val) :
    let hα : 0 < α := lt_of_lt_of_le zero_lt_one ha
    let T := alphaFullFormGraphMap α (ne_of_gt hα)
    let v := gaussianLiftFormInput B α δ hα hδ u hu
    let U := fiberPhysicalGraphLift B α ha ⟨u.val, hu⟩
    weightedFullAlphaAnnihilationForm m hm hr (fun n => ae_of_all _ (hb n)) hp α ha g (T v) (T v) =
      weightedFiberAnnihilationForm (gaussianLiftAdjustedWeight α m)
        (gaussianLiftAdjustedWeight_measurable α m hm) hr
        (fun n => ae_of_all _ (gaussianLiftAdjustedWeight_bound α m r hb n))
        (gaussianLiftAdjustedWeight_permutation α m hp) B α ha g U U := by
  let hα : 0 < α := lt_of_lt_of_le zero_lt_one ha
  let v := gaussianLiftFormInput B α δ hα hδ u hu
  let U := fiberPhysicalGraphLift B α ha ⟨u.val, hu⟩
  have hfull := weightedFullAlphaAnnihilationForm_original_input m hm r hr (fun n => ae_of_all _ (hb n)) hp α ha g v v
  have hfiber := weightedFiberAnnihilationForm_native (gaussianLiftAdjustedWeight α m)
    (gaussianLiftAdjustedWeight_measurable α m hm) hr
    (fun n => ae_of_all _ (gaussianLiftAdjustedWeight_bound α m r hb n))
    (gaussianLiftAdjustedWeight_permutation α m hp) B α ha g U
  have hN := gaussianLift_alphaFiber_number_input B α δ ha u hu
  change alphaFiberNumberMap B α ha U = _ at hN
  rw [hN, centerTubeNumberFormInput_embedding] at hfiber
  dsimp only
  rw [hfull, gaussianLift_weighted_annihilation_identity B α δ hα hδ hsmall u hu m hm r hr hb hp ht g N hcut]
  exact hfiber.symm

/-- General weighted singular Gaussian overlap, on the actual original
full/fiber graphs and their norm UV limits. -/
theorem gaussianLift_weighted_singular_identity {J : Type*} (B : HilbertBasis J ℂ OneBoson)
    (α δ : ℝ) (ha : 1 ≤ α) (hδ : δ ≤ centerLiftTubeRadius)
    (hsmall : (α ^ 2)⁻¹ < collectiveCenterWorkingRadius / 4)
    (u : centerTubeFockSpace α δ) (hu : u.val ∈ (jointMomentumNumber B).domain)
    (m : ∀ n, Coordinates (n + 1) → ℂ) (hm : ∀ n, Measurable (m n))
    (r : ℝ) (hr : 0 ≤ r) (hb : ∀ n K, ‖m n K‖ ≤ r)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
      m n (coordinatePermutation (n + 1) (extendSpectator n τ) K) = m n K)
    (ht : ∀ n x K, m n (configurationShift (n + 1) x K) = m n K)
    (c : ℝ) (N : ℕ) (hcut : cutoff Sector N u.val = u.val) :
    let hα : 0 < α := lt_of_lt_of_le zero_lt_one ha
    let T := alphaFullFormGraphMap α (ne_of_gt hα)
    let v := gaussianLiftFormInput B α δ hα hδ u hu
    let U := fiberPhysicalGraphLift B α ha ⟨u.val, hu⟩
    weightedFullAlphaSingularAnnihilationForm m hm hr (fun n => ae_of_all _ (hb n)) hp α ha c (T v) (T v) =
      weightedFiberSingularAnnihilationForm (gaussianLiftAdjustedWeight α m)
        (gaussianLiftAdjustedWeight_measurable α m hm) hr
        (fun n => ae_of_all _ (gaussianLiftAdjustedWeight_bound α m r hb n))
        (gaussianLiftAdjustedWeight_permutation α m hp) B
        (gaussianLiftAdjustedWeight_translation α hsmall m ht) α ha c U U := by
  let hα : 0 < α := lt_of_lt_of_le zero_lt_one ha
  let T := alphaFullFormGraphMap α (ne_of_gt hα)
  let v := gaussianLiftFormInput B α δ hα hδ u hu
  let U := fiberPhysicalGraphLift B α ha ⟨u.val, hu⟩
  have hf := weightedFullAlphaAnnihilationForm_diagonal_nat_tendsto m hm r hr
    (fun n => ae_of_all _ (hb n)) hp α ha c (T v)
  have haLimit := ((boundedFormEvaluation_continuous U U).tendsto _).comp
    (weightedFiberSingularAnnihilationForm_nat_tendsto (gaussianLiftAdjustedWeight α m)
      (gaussianLiftAdjustedWeight_measurable α m hm) hr
      (fun n => ae_of_all _ (gaussianLiftAdjustedWeight_bound α m r hb n))
      (gaussianLiftAdjustedWeight_permutation α m hp) B
      (gaussianLiftAdjustedWeight_translation α hsmall m ht) α ha c)
  have hfinite (k : ℕ) := gaussianLift_weighted_alpha_identity B α δ ha hδ hsmall u hu m hm r hr hb hp ht
    (physicalInverseNormCutoffSmearing c (positiveNatCutoff k).val (positiveNatCutoff k).property) N hcut
  exact tendsto_nhds_unique (hf.congr' (Eventually.of_forall hfinite)) haLimit

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons

/-- A native empirical tube already has a hard original number cutoff. -/
theorem centerTubeFockSpace_exists_cutoff (α δ : ℝ) (hα : 0 < α)
    (u : centerTubeFockSpace α δ) : ∃ N : ℕ, cutoff Sector N u.val = u.val := by
  obtain ⟨N, hN⟩ := (finiteSectorDomain_iff Sector u.val).mp
    (centerTubeFockSpace_finiteSector_mem α δ hα u.val u.property)
  refine ⟨N, ?_⟩
  apply lp.ext
  funext n
  rw [cutoff_apply]
  by_cases hn : n ≤ N
  · rw [ite_eq_left hn]
  · rw [ite_eq_right hn, hN n (lt_of_not_ge hn)]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators

/-- Full source tube domain: its cutoff is derived, never an added hypothesis. -/
theorem gaussianLift_tube_weighted_singular_identity {J : Type*} (B : HilbertBasis J ℂ OneBoson)
    (α δ : ℝ) (ha : 1 ≤ α) (hδ : δ ≤ centerLiftTubeRadius)
    (hsmall : (α ^ 2)⁻¹ < collectiveCenterWorkingRadius / 4)
    (u : centerTubeFockSpace α δ) (hu : u.val ∈ (jointMomentumNumber B).domain)
    (m : ∀ n, Coordinates (n + 1) → ℂ) (hm : ∀ n, Measurable (m n))
    (r : ℝ) (hr : 0 ≤ r) (hb : ∀ n K, ‖m n K‖ ≤ r)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
      m n (coordinatePermutation (n + 1) (extendSpectator n τ) K) = m n K)
    (ht : ∀ n x K, m n (configurationShift (n + 1) x K) = m n K)
    (c : ℝ) :
    let hα : 0 < α := lt_of_lt_of_le zero_lt_one ha
    let T := alphaFullFormGraphMap α (ne_of_gt hα)
    let v := gaussianLiftFormInput B α δ hα hδ u hu
    let U := fiberPhysicalGraphLift B α ha ⟨u.val, hu⟩
    weightedFullAlphaSingularAnnihilationForm m hm hr (fun n => ae_of_all _ (hb n)) hp α ha c (T v) (T v) =
      weightedFiberSingularAnnihilationForm (gaussianLiftAdjustedWeight α m)
        (gaussianLiftAdjustedWeight_measurable α m hm) hr
        (fun n => ae_of_all _ (gaussianLiftAdjustedWeight_bound α m r hb n))
        (gaussianLiftAdjustedWeight_permutation α m hp) B
        (gaussianLiftAdjustedWeight_translation α hsmall m ht) α ha c U U := by
  obtain ⟨N, hcut⟩ := centerTubeFockSpace_exists_cutoff α δ (lt_of_lt_of_le zero_lt_one ha) u
  exact gaussianLift_weighted_singular_identity B α δ ha hδ hsmall u hu m hm r hr hb hp ht c N hcut

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

def gaussianLiftScoreFieldWeight (α : ℝ) : ∀ n, Coordinates (n + 1) → ℂ :=
  configurationWeightProfile (fun n p => (centerScoreWeight n α collectiveCenterWorkingRadius p : ℂ))

def gaussianLiftRemainderFieldWeight (α : ℝ) : ∀ n, Coordinates (n + 1) → ℂ :=
  configurationWeightProfile (fun n p => (centerPairRemainder n α collectiveCenterWorkingRadius p : ℂ))

theorem gaussianLiftScoreFieldWeight_measurable (α : ℝ) (n : ℕ) : Measurable (gaussianLiftScoreFieldWeight α n) :=
  configurationWeightProfile_measurable _ (fun k => Complex.continuous_ofReal.measurable.comp
    (measurable_centerScoreWeight k α collectiveCenterWorkingRadius collectiveCenterWorkingRadius_pos
      collectiveCenterWorkingRadius_le_neumann)) n

theorem gaussianLiftRemainderFieldWeight_measurable (α : ℝ) (n : ℕ) : Measurable (gaussianLiftRemainderFieldWeight α n) :=
  configurationWeightProfile_measurable _ (fun k => Complex.continuous_ofReal.measurable.comp
    (measurable_centerPairRemainder k α collectiveCenterWorkingRadius collectiveCenterWorkingRadius_pos
      collectiveCenterWorkingRadius_le_neumann)) n

theorem gaussianLiftScoreFieldWeight_permutation (α : ℝ) (n : ℕ) (τ : Equiv.Perm (Fin n)) (K : Coordinates (n + 1)) :
    gaussianLiftScoreFieldWeight α n (coordinatePermutation (n + 1) (extendSpectator n τ) K) = gaussianLiftScoreFieldWeight α n K :=
  configurationWeightProfile_permutation _ (fun k σ Y y => congrArg Complex.ofReal
    (centerScoreWeight_permutation α collectiveCenterWorkingRadius Y y σ)) n τ K

theorem gaussianLiftRemainderFieldWeight_permutation (α : ℝ) (n : ℕ) (τ : Equiv.Perm (Fin n)) (K : Coordinates (n + 1)) :
    gaussianLiftRemainderFieldWeight α n (coordinatePermutation (n + 1) (extendSpectator n τ) K) = gaussianLiftRemainderFieldWeight α n K :=
  configurationWeightProfile_permutation _ (fun k σ Y y => congrArg Complex.ofReal
    (centerPairRemainder_permutation α collectiveCenterWorkingRadius Y y σ)) n τ K

theorem gaussianLiftScoreFieldWeight_translation (α : ℝ) (hsmall : (α ^ 2)⁻¹ < collectiveCenterWorkingRadius / 4)
    (n : ℕ) (x : Spatial.EuclideanSpace3) (K : Coordinates (n + 1)) :
    gaussianLiftScoreFieldWeight α n (configurationShift (n + 1) x K) = gaussianLiftScoreFieldWeight α n K :=
  configurationWeightProfile_translation _ (fun k a Y y => congrArg Complex.ofReal
    (centerScoreWeight_translation α collectiveCenterWorkingRadius collectiveCenterWorkingRadius_pos
      collectiveCenterWorkingRadius_le_tube hsmall Y y a)) n x K

theorem gaussianLiftRemainderFieldWeight_translation (α : ℝ) (hsmall : (α ^ 2)⁻¹ < collectiveCenterWorkingRadius / 4)
    (n : ℕ) (x : Spatial.EuclideanSpace3) (K : Coordinates (n + 1)) :
    gaussianLiftRemainderFieldWeight α n (configurationShift (n + 1) x K) = gaussianLiftRemainderFieldWeight α n K :=
  configurationWeightProfile_translation _ (fun k a Y y => congrArg Complex.ofReal
    (centerPairRemainder_translation α collectiveCenterWorkingRadius collectiveCenterWorkingRadius_pos
      collectiveCenterWorkingRadius_le_tube hsmall Y y a)) n x K

theorem gaussianLiftScoreFieldWeight_insert (α : ℝ) (n : ℕ) (p : Coordinates n × Spatial.EuclideanSpace3) :
    gaussianLiftScoreFieldWeight α n (empiricalInsertCoordinates n p) = (centerScoreWeight n α collectiveCenterWorkingRadius p : ℂ) := by
  simp only [gaussianLiftScoreFieldWeight, configurationWeightProfile, splitCoordinates_apply,
    empiricalInsertCoordinates, Fin.cons_zero, Fin.zero_succAbove, Fin.cons_succ, Prod.swap_prod_mk]

theorem gaussianLiftRemainderFieldWeight_insert (α : ℝ) (n : ℕ) (p : Coordinates n × Spatial.EuclideanSpace3) :
    gaussianLiftRemainderFieldWeight α n (empiricalInsertCoordinates n p) = (centerPairRemainder n α collectiveCenterWorkingRadius p : ℂ) := by
  simp only [gaussianLiftRemainderFieldWeight, configurationWeightProfile, splitCoordinates_apply,
    empiricalInsertCoordinates, Fin.cons_zero, Fin.zero_succAbove, Fin.cons_succ, Prod.swap_prod_mk]

/-- The exact native field coefficient decomposition, with the source scaling. -/
theorem gaussianLiftOverlapFieldWeight_decomposition (α : ℝ) (n : ℕ) (K : Coordinates (n + 1)) :
    gaussianLiftOverlapFieldWeight α n K =
      ((StrongCoupling.Pekar.fieldTranslationGramConstant / (2 * α ^ 2) : ℝ) : ℂ) * gaussianLiftScoreFieldWeight α n K +
        gaussianLiftRemainderFieldWeight α n K := by
  unfold gaussianLiftOverlapFieldWeight gaussianLiftScoreFieldWeight gaussianLiftRemainderFieldWeight configurationWeightProfile
  dsimp only [centerPairRemainder]
  rw [Complex.ofReal_sub, Complex.ofReal_mul]
  ring

theorem exists_gaussianLiftScoreRemainderFieldWeight_bounds :
    ∃ S R : ℝ, 0 ≤ S ∧ 0 < R ∧ ∀ α : ℝ, 1 ≤ α →
      α⁻¹ ^ 2 < collectiveCenterWorkingRadius / 4 → ∀ (n : ℕ) (K : Coordinates (n + 1)),
        ‖gaussianLiftScoreFieldWeight α n K‖ ≤ S ∧
          ‖gaussianLiftRemainderFieldWeight α n K‖ ≤ R * α⁻¹ ^ 4 := by
  obtain ⟨S, hS, hs⟩ := exists_centerScoreWeight_bound
  obtain ⟨R, hR, hr⟩ := exists_centerPairRemainder_sharp_bound
  refine ⟨S, R, hS, hR, ?_⟩
  intro α ha hsmall n K
  let p := Prod.swap (splitCoordinates n 0 K)
  have hscore := hs n α collectiveCenterWorkingRadius collectiveCenterWorkingRadius_le_neumann p
  constructor
  · change ‖(centerScoreWeight n α collectiveCenterWorkingRadius p : ℂ)‖ ≤ S
    rw [Complex.norm_real, Real.norm_of_nonneg hscore.1]
    exact hscore.2
  · change ‖(centerPairRemainder n α collectiveCenterWorkingRadius p : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hr α ha hsmall n p

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Bosons
open Spatial.Analysis

def addedCoordinateRealWeight (b : Spatial.EuclideanSpace3 → ℝ)
    (n : ℕ) (K : Coordinates (n+1)) : ℂ := (b (K 0) : ℂ)

lemma addedCoordinateRealWeight_measurable (b : Spatial.EuclideanSpace3 → ℝ)
    (hb : Measurable b) (n : ℕ) : Measurable (addedCoordinateRealWeight b n) :=
  Complex.measurable_ofReal.comp (hb.comp (measurable_pi_apply 0))

lemma addedCoordinateRealWeight_bound (b : Spatial.EuclideanSpace3 → ℝ)
    {r : ℝ} (hb : ∀ y, |b y| ≤ r) (n : ℕ) :
    ∀ᵐ K ∂sectorMeasure (n+1), ‖addedCoordinateRealWeight b n K‖ ≤ r :=
  Eventually.of_forall (fun K => by
    simpa only [addedCoordinateRealWeight, Complex.norm_real, Real.norm_eq_abs] using hb (K 0))

lemma addedCoordinateRealWeight_permutation (b : Spatial.EuclideanSpace3 → ℝ)
    (n : ℕ) (τ : Equiv.Perm (Fin n)) (K : Coordinates (n+1)) :
    addedCoordinateRealWeight b n (coordinatePermutation (n+1) (extendSpectator n τ) K) =
      addedCoordinateRealWeight b n K := by
  have h0 : coordinatePermutation (n+1) (extendSpectator n τ) K 0 = K 0 := by
    rw [coordinatePermutation_apply, (extendSpectator n τ).property]
  exact congrArg (fun y => (b y : ℂ)) h0

variable (b : Spatial.EuclideanSpace3 → ℝ) (hm : Measurable b)
  {r : ℝ} (hb : ∀ y, |b y| ≤ r)

def realWeightedSmearing (g : OneBoson) : OneBoson :=
  boundedMultiplier (fun y => (b y : ℂ)) (Complex.measurable_ofReal.comp hm)
    (Eventually.of_forall (fun y => by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hb y)) g

lemma realWeightedSmearing_ae (g : OneBoson) :
    realWeightedSmearing b hm hb g =ᵐ[volume] (fun y => (b y : ℂ) * g y) := by
  have hbound : ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3), ‖(b y : ℂ)‖ ≤ r :=
    Eventually.of_forall (fun y => by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hb y)
  simpa only [realWeightedSmearing, smul_eq_mul] using Filter.EventuallyEq.symm
    (boundedMultiplier_ae (fun y => (b y : ℂ)) (Complex.measurable_ofReal.comp hm) hbound g)

/-- A weight on the contracted coordinate is actual multiplication of the smearing. -/
theorem addedCoordinateRealWeight_contraction (g : OneBoson) (n : ℕ)
    (u : AmbientSector (n+1)) :
    configurationWeightedContraction (addedCoordinateRealWeight b)
      (addedCoordinateRealWeight_measurable b hm) (addedCoordinateRealWeight_bound b hb) g n u =
      kernelAnnihilationRaw (ordinaryKernel (realWeightedSmearing b hm hb g)) n u := by
  rw [SpatialInteraction.kernelAnnihilationRaw_contraction]
  apply Lp.ext
  filter_upwards [configurationWeightedContraction_integral (addedCoordinateRealWeight b)
    (addedCoordinateRealWeight_measurable b hm) (addedCoordinateRealWeight_bound b hb) g n u,
    SpatialInteraction.ambient_contraction_sections (realWeightedSmearing b hm hb g) n u] with Y hw hu
  rw [hw.2, hu.2]
  apply integral_congr_ae
  filter_upwards [realWeightedSmearing_ae b hm hb g] with y hy
  rw [hy]
  simp only [addedCoordinateRealWeight, insertCoordinate_same, map_mul, Complex.conj_ofReal]
  ring

end Spatial.Bosons

end
end

section

noncomputable section
open MeasureTheory Filter
namespace Spatial.Bosons
variable (b : Spatial.EuclideanSpace3 → ℝ) (hm : Measurable b)
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ y, |b y| ≤ r)

lemma addedCoordinateRealWeight_kernel (g : OneBoson) (n : ℕ) :
    configurationWeightedKernelAnnihilation (addedCoordinateRealWeight b)
      (addedCoordinateRealWeight_measurable b hm) (addedCoordinateRealWeight_bound b hb)
      (addedCoordinateRealWeight_permutation b) g n =
      kernelAnnihilation (ordinaryKernel (realWeightedSmearing b hm hb g)) n := by
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  change (Real.sqrt (n+1 : ℕ) : ℂ) •
    configurationWeightedContraction (addedCoordinateRealWeight b)
      (addedCoordinateRealWeight_measurable b hm) (addedCoordinateRealWeight_bound b hb) g n u = _
  rw [addedCoordinateRealWeight_contraction]
  rfl

lemma addedCoordinateRealWeight_sector (g : OneBoson) (n : ℕ) :
    configurationWeightedSectorAnnihilation (addedCoordinateRealWeight b)
      (addedCoordinateRealWeight_measurable b hm) (addedCoordinateRealWeight_bound b hb)
      (addedCoordinateRealWeight_permutation b) g n =
      sectorAnnihilation ordinarySectorKernel (ordinaryKernel (realWeightedSmearing b hm hb g)) n := by
  unfold configurationWeightedSectorAnnihilation sectorAnnihilation
  rw [addedCoordinateRealWeight_kernel]

/-- The same original number-form graph, with no cutoff or product-state restriction. -/
theorem addedCoordinateRealWeight_halfMap (g : OneBoson) (u : PhononNumberFormGraph) :
    configurationWeightedAnnihilationHalfMap (addedCoordinateRealWeight b)
      (addedCoordinateRealWeight_measurable b hm) hr (addedCoordinateRealWeight_bound b hb)
      (addedCoordinateRealWeight_permutation b) g u =
      ordinaryAnnihilationHalfMap (realWeightedSmearing b hm hb g) u := by
  rw [ordinaryAnnihilationHalfMap_apply]
  apply lp.ext
  funext n
  rw [configurationWeightedAnnihilationHalfMap_sector, ordinaryAnnihilation_apply,
    addedCoordinateRealWeight_sector]
  rfl

end Spatial.Bosons

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

variable (b : Spatial.EuclideanSpace3 → ℝ) (hm : Measurable b)
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ y, |b y| ≤ r)
local notation "A" => configurationWeightedTranslatedAnnihilation (addedCoordinateRealWeight b)
  (addedCoordinateRealWeight_measurable b hm) hr
  (addedCoordinateRealWeight_bound b hb) (addedCoordinateRealWeight_permutation b)
local notation "V" => weightedFullAnnihilationForm (addedCoordinateRealWeight b)
  (addedCoordinateRealWeight_measurable b hm) hr
  (addedCoordinateRealWeight_bound b hb) (addedCoordinateRealWeight_permutation b)

/-- Actual original annihilation kernel on the canonical form-state slices. -/
theorem addedWeightTranslatedAnnihilation_original_ae (g : OneBoson) (u : FreeFormDomain) :
    A g (freeFormNumberMap u) =ᵐ[volume]
      (fun x => ordinaryAnnihilationHalfMap (realWeightedSmearing b hm hb (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g)) (unshiftedNumberGraphFamily u x)) := by
  have hg : AEStronglyMeasurable (fun x : Spatial.EuclideanSpace3 => StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) volume :=
    ((StrongCoupling.Analysis.Sobolev.continuous_lpTranslation 2 (by norm_num)).comp
      (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have hgb : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), ‖StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g‖ ≤ ‖g‖ :=
    Eventually.of_forall (fun x => ((StrongCoupling.Analysis.Sobolev.lpTranslation 2 x).norm_map g).le)
  have h := configurationWeightedFullAnnihilation_ae (addedCoordinateRealWeight b) (addedCoordinateRealWeight_measurable b hm)
    hr (addedCoordinateRealWeight_bound b hb) (addedCoordinateRealWeight_permutation b)
    (fun x => StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) hg hgb (freeFormNumberMap u)
  change A g (freeFormNumberMap u) =ᵐ[volume]
    (fun x => configurationWeightedAnnihilationHalfMap (addedCoordinateRealWeight b)
      (addedCoordinateRealWeight_measurable b hm) hr
      (addedCoordinateRealWeight_bound b hb) (addedCoordinateRealWeight_permutation b)
      (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) (unshiftedNumberGraphFamily u x)) at h
  filter_upwards [h] with x hx
  rw [hx, addedCoordinateRealWeight_halfMap]

/-- Literal finite-smearing Weyl computation on the original full form
state, before any ultraviolet limit or Pekar-field specialization. -/
theorem addedWeightFullAnnihilationForm_weyl (f g : OneBoson) (u : FreeFormDomain) :
    V g (constantWeylFormInput f u) (constantWeylFormInput f u) = V g u u +
      ∫ x : Spatial.EuclideanSpace3, inner ℂ (realWeightedSmearing b hm hb (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g)) f * ((‖u.val x‖ ^ 2 : ℝ) : ℂ) := by
  let v := constantWeylFormInput f u
  have hiw := L2.integrable_inner (𝕜 := ℂ) v.val (A g (freeFormNumberMap v))
  have hiu := L2.integrable_inner (𝕜 := ℂ) u.val (A g (freeFormNumberMap u))
  have he : (fun x => inner ℂ (v.val x) (A g (freeFormNumberMap v) x) -
      inner ℂ (u.val x) (A g (freeFormNumberMap u) x)) =ᵐ[volume]
      (fun x => inner ℂ (realWeightedSmearing b hm hb (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g)) f * ((‖u.val x‖ ^ 2 : ℝ) : ℂ)) := by
    filter_upwards [addedWeightTranslatedAnnihilation_original_ae b hm hr hb g v,
      addedWeightTranslatedAnnihilation_original_ae b hm hr hb g u, unshiftedNumberGraphFamily_weyl_ae f u,
      unshiftedNumberGraphFamily_embedding_ae u,
      fiberWeylUnitary_ae (fun _ => f) stronglyMeasurable_const u.val] with x hv hu hW hE hval
    change inner ℂ ((fiberWeylUnitary (fun _ => f) stronglyMeasurable_const u.val) x)
      (A g (freeFormNumberMap v) x) - inner ℂ (u.val x) (A g (freeFormNumberMap u) x) = _
    have hin : inner ℂ (u.val x) (u.val x) = ((‖u.val x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_pow]
      exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (u.val x)
    rw [hval, hv, hW, weylWeightedMap_annihilation_intertwine, LinearIsometryEquiv.inner_map_map,
      inner_add_right, inner_smul_right, hE, hu, hin]
    ring
  have h := integral_congr_ae he
  rw [integral_sub hiw hiu] at h
  rw [weightedFullAnnihilationForm_apply, weightedFullAnnihilationForm_apply,
    freeFormDomainInclusion_apply, freeFormDomainInclusion_apply, L2.inner_def, L2.inner_def]
  change (∫ x, inner ℂ (v.val x) (A g (freeFormNumberMap v) x)) = _
  linear_combination h

end Spatial.Analysis

end
end
