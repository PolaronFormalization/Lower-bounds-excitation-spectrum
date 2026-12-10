import ExcitationLowerBound.Envelope.BroadEnvelopeLowerTransfer
import ExcitationLowerBound.Gaussian.Energy.CenterPairWeightSymmetry
import ExcitationLowerBound.Gaussian.Energy.ExpNegativeQuadraticRemainder
import ExcitationLowerBound.Tube.Partition.FiberAnnihilationLimitValues
import StrongCoupling.Classical.Hessian.Covariance
import StrongCoupling.Spatial.Energy.BoundedFormEvaluation
import StrongCoupling.Spatial.Energy.ConfigurationWeightedFieldTranslations
import StrongCoupling.Spatial.Fock.FiberWeyl
import StrongCoupling.Spatial.Fock.NumberConjugation

/-!
# Gaussian Lift Weighted Pairing
-/

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

def gaussianLiftOverlapFieldWeight (α : ℝ) : ∀ n, Coordinates (n + 1) → ℂ :=
  configurationWeightProfile (fun n p => (centerOverlapWeight n α collectiveCenterWorkingRadius p : ℂ))

theorem gaussianLiftOverlapFieldWeight_measurable (α : ℝ) (n : ℕ) :
    Measurable (gaussianLiftOverlapFieldWeight α n) :=
  configurationWeightProfile_measurable _ (fun k => Complex.continuous_ofReal.measurable.comp
    (measurable_centerOverlapWeight k α collectiveCenterWorkingRadius collectiveCenterWorkingRadius_pos
      collectiveCenterWorkingRadius_le_tube)) n

theorem gaussianLiftOverlapFieldWeight_permutation (α : ℝ) (n : ℕ)
    (τ : Equiv.Perm (Fin n)) (K : Coordinates (n + 1)) :
    gaussianLiftOverlapFieldWeight α n (coordinatePermutation (n + 1) (extendSpectator n τ) K) =
      gaussianLiftOverlapFieldWeight α n K :=
  configurationWeightProfile_permutation _ (fun k σ Y y => congrArg Complex.ofReal
    (centerOverlapWeight_permutation α collectiveCenterWorkingRadius Y y σ)) n τ K

theorem gaussianLiftOverlapFieldWeight_translation (α : ℝ)
    (hsmall : (α ^ 2)⁻¹ < collectiveCenterWorkingRadius / 4)
    (n : ℕ) (x : Spatial.EuclideanSpace3) (K : Coordinates (n + 1)) :
    gaussianLiftOverlapFieldWeight α n (configurationShift (n + 1) x K) =
      gaussianLiftOverlapFieldWeight α n K :=
  configurationWeightProfile_translation _ (fun k a Y y => congrArg Complex.ofReal
    (centerOverlapWeight_translation α collectiveCenterWorkingRadius collectiveCenterWorkingRadius_pos
      collectiveCenterWorkingRadius_le_tube hsmall Y y a)) n x K

theorem gaussianLiftOverlapFieldWeight_insert (α : ℝ) (n : ℕ)
    (p : Coordinates n × Spatial.EuclideanSpace3) :
    gaussianLiftOverlapFieldWeight α n (empiricalInsertCoordinates n p) =
      (centerOverlapWeight n α collectiveCenterWorkingRadius p : ℂ) := by
  simp only [gaussianLiftOverlapFieldWeight, configurationWeightProfile, splitCoordinates_apply,
    empiricalInsertCoordinates, Fin.cons_zero, Fin.zero_succAbove, Fin.cons_succ, Prod.swap_prod_mk]

/-- One constant before alpha and every native sector, with the source alpha^-2 rate. -/
theorem exists_gaussianLiftOverlapFieldWeight_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ), 1 ≤ α →
      α⁻¹ ^ 2 < collectiveCenterWorkingRadius / 4 →
      ∀ (n : ℕ) (K : Coordinates (n + 1)), ‖gaussianLiftOverlapFieldWeight α n K‖ ≤ C * α⁻¹ ^ 2 := by
  obtain ⟨S, hS, hscore⟩ := exists_centerScoreWeight_bound
  obtain ⟨R, hR, hrem⟩ := exists_centerPairRemainder_sharp_bound
  let G := StrongCoupling.Pekar.fieldTranslationGramConstant
  have hG : 0 < G := StrongCoupling.Pekar.fieldTranslationGramConstant_pos
  refine ⟨G / 2 * S + R, by positivity, ?_⟩
  intro α ha hsmall n K
  let p := Prod.swap (splitCoordinates n 0 K)
  have hα : 0 < α := lt_of_lt_of_le zero_lt_one ha
  have hα0 := ne_of_gt hα
  have hs := (hscore n α collectiveCenterWorkingRadius collectiveCenterWorkingRadius_le_neumann p).2
  have he := hrem α ha hsmall n p
  have hlin : G / (2 * α ^ 2) * centerScoreWeight n α collectiveCenterWorkingRadius p ≤
      (G / 2 * S) * α⁻¹ ^ 2 := by
    calc
      _ ≤ G / (2 * α ^ 2) * S := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by field_simp [hα0]
  have hh1 : α⁻¹ ^ 2 ≤ 1 := by
    have hsq : 1 ≤ α ^ 2 := by nlinarith only [ha]
    simpa only [inv_pow] using (inv_le_one₀ (sq_pos_of_pos hα)).mpr hsq
  have hh4 : α⁻¹ ^ 4 ≤ α⁻¹ ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hh1 (sq_nonneg α⁻¹)]
  have hRscale := mul_le_mul_of_nonneg_left hh4 hR.le
  have hupper : centerOverlapWeight n α collectiveCenterWorkingRadius p ≤ (G / 2 * S + R) * α⁻¹ ^ 2 := by
    have hl := le_abs_self (centerPairRemainder n α collectiveCenterWorkingRadius p)
    dsimp only [centerPairRemainder] at hl he
    change |centerOverlapWeight n α collectiveCenterWorkingRadius p -
      G / (2 * α ^ 2) * centerScoreWeight n α collectiveCenterWorkingRadius p| ≤ R * α⁻¹ ^ 4 at he
    change centerOverlapWeight n α collectiveCenterWorkingRadius p -
      G / (2 * α ^ 2) * centerScoreWeight n α collectiveCenterWorkingRadius p ≤
        |centerOverlapWeight n α collectiveCenterWorkingRadius p -
          G / (2 * α ^ 2) * centerScoreWeight n α collectiveCenterWorkingRadius p| at hl
    nlinarith only [hl, he, hlin, hRscale]
  change ‖(centerOverlapWeight n α collectiveCenterWorkingRadius p : ℂ)‖ ≤ _
  rw [Complex.norm_real, Real.norm_of_nonneg (centerOverlapWeight_bounds n α collectiveCenterWorkingRadius p).1]
  exact hupper

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

def centerTubeNumberFormInput (α δ : ℝ) (hα : 0 < α) (u : centerTubeFockSpace α δ) : PhononNumberFormGraph :=
  numberHalfGraphInput ⟨u.val, centerTubeFockSpace_numberPower_mem α δ hα u.val u.property (1 / 2)⟩

theorem centerTubeNumberFormInput_embedding (α δ : ℝ) (hα : 0 < α) (u : centerTubeFockSpace α δ) :
    numberDomainEmbedding (1 / 2) (by norm_num) (centerTubeNumberFormInput α δ hα u) = u.val :=
  numberHalfGraphInput_embedding _

theorem gaussianLiftOverlapFieldWeight_unit_bound (α : ℝ) (n : ℕ) (K : Coordinates (n + 1)) :
    ‖gaussianLiftOverlapFieldWeight α n K‖ ≤ 1 := by
  change ‖(centerOverlapWeight n α collectiveCenterWorkingRadius (Prod.swap (splitCoordinates n 0 K)) : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_of_nonneg (centerOverlapWeight_bounds n α collectiveCenterWorkingRadius _).1]
  exact (centerOverlapWeight_bounds n α collectiveCenterWorkingRadius _).2

/-- Exact original finite-smearing unweighted lift identity as actual
full/fiber annihilation pairings, with the literal source overlap defect. -/
theorem gaussianLift_unit_annihilation_difference {J : Type*} (B : HilbertBasis J ℂ OneBoson)
    (α δ : ℝ) (hα : 0 < α) (hδ : δ ≤ centerLiftTubeRadius)
    (hsmall : (α ^ 2)⁻¹ < collectiveCenterWorkingRadius / 4)
    (u : centerTubeFockSpace α δ) (hu : u.val ∈ (jointMomentumNumber B).domain)
    (g : OneBoson) (N : ℕ) (hcut : cutoff Sector N u.val = u.val) :
    weightedFullAnnihilationForm unitConfigurationWeight unitConfigurationWeight_measurable
      (by norm_num : (0 : ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation g
      (gaussianLiftFormInput B α δ hα hδ u hu) (gaussianLiftFormInput B α δ hα hδ u hu) =
      ⟪u.val, configurationWeightedAnnihilationHalfMap unitConfigurationWeight unitConfigurationWeight_measurable
        (by norm_num : (0 : ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation g
          (centerTubeNumberFormInput α δ hα u)⟫_ℂ -
      ⟪u.val, configurationWeightedAnnihilationHalfMap (gaussianLiftOverlapFieldWeight α)
        (gaussianLiftOverlapFieldWeight_measurable α) (by norm_num : (0 : ℝ) ≤ 1)
        (fun n => ae_of_all _ (gaussianLiftOverlapFieldWeight_unit_bound α n))
        (gaussianLiftOverlapFieldWeight_permutation α) g (centerTubeNumberFormInput α δ hα u)⟫_ℂ := by
  let V := centerTubeNumberFormInput α δ hα u
  have hV : numberDomainEmbedding (1 / 2) (by norm_num) V = u.val := centerTubeNumberFormInput_embedding α δ hα u
  have hN : cutoff Sector N (numberDomainEmbedding (1 / 2) (by norm_num) V) =
      numberDomainEmbedding (1 / 2) (by norm_num) V := by rw [hV]; exact hcut
  have h0 := configurationWeightedAnnihilation_pairing_integral_cutoff unitConfigurationWeight
    unitConfigurationWeight_measurable 1 (by norm_num) unitConfigurationWeight_bound unitConfigurationWeight_permutation g V N hN
  have hR := configurationWeightedAnnihilation_pairing_integral_cutoff (gaussianLiftOverlapFieldWeight α)
    (gaussianLiftOverlapFieldWeight_measurable α) 1 (by norm_num)
    (fun n => ae_of_all _ (gaussianLiftOverlapFieldWeight_unit_bound α n))
    (gaussianLiftOverlapFieldWeight_permutation α) g V N hN
  have hfull := gaussianLiftFullAnnihilationForm_cutoff B α δ hα hδ hsmall u hu
    unitConfigurationWeight unitConfigurationWeight_measurable 1 (by norm_num)
    (fun n K => by simpa only [unitConfigurationWeight, norm_one] using (le_refl (1 : ℝ))) unitConfigurationWeight_permutation
    (fun n x p => rfl) g N hcut
  rw [hV] at h0 hR
  simp only [unitConfigurationWeight, one_mul] at h0 hfull
  simp only [gaussianLiftOverlapFieldWeight_insert] at hR
  rw [hfull, h0, hR, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  let k := configurationSectorPairKernel g n (u.val n) (u.val (n + 1))
  have hi : Integrable k ((sectorMeasure n).prod (volume : Measure Spatial.EuclideanSpace3)) :=
    configurationSectorPairKernel_integrable g n (u.val n) (u.val (n + 1))
  have hm : Measurable (fun p : Coordinates n × Spatial.EuclideanSpace3 =>
      (centerOverlapWeight n α collectiveCenterWorkingRadius p : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_centerOverlapWeight n α collectiveCenterWorkingRadius
      collectiveCenterWorkingRadius_pos collectiveCenterWorkingRadius_le_tube)
  have hb (p : Coordinates n × Spatial.EuclideanSpace3) :
      ‖(centerOverlapWeight n α collectiveCenterWorkingRadius p : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (centerOverlapWeight_bounds n α collectiveCenterWorkingRadius p).1]
    exact (centerOverlapWeight_bounds n α collectiveCenterWorkingRadius p).2
  have hiR := hi.bdd_mul hm.aestronglyMeasurable (ae_of_all _ hb)
  have he : (fun p => ((1 - centerOverlapWeight n α collectiveCenterWorkingRadius p : ℝ) : ℂ) * k p) =
      (fun p => k p - (centerOverlapWeight n α collectiveCenterWorkingRadius p : ℂ) * k p) := by
    funext p
    rw [Complex.ofReal_sub, Complex.ofReal_one]
    ring
  change (Real.sqrt (n + 1 : ℕ) : ℂ) *
    (∫ p, ((1 - centerOverlapWeight n α collectiveCenterWorkingRadius p : ℝ) : ℂ) * k p
      ∂(sectorMeasure n).prod volume) = _
  rw [he, integral_sub hi hiR, mul_sub]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- Original alpha graph and original tube-state number inputs agree by
injectivity of the native number-domain embedding. -/
theorem gaussianLift_alphaFiber_number_input {J : Type*} (B : HilbertBasis J ℂ OneBoson)
    (α δ : ℝ) (ha : 1 ≤ α) (u : centerTubeFockSpace α δ)
    (hu : u.val ∈ (jointMomentumNumber B).domain) :
    alphaFiberNumberMap B α ha (fiberPhysicalGraphLift B α ha ⟨u.val, hu⟩) =
      centerTubeNumberFormInput α δ (lt_of_lt_of_le zero_lt_one ha) u := by
  apply numberDomainEmbedding_injective (1 / 2) (by norm_num)
  rw [alphaFiberNumberMap_embedding, fiberPhysicalGraphLift_ambient, centerTubeNumberFormInput_embedding]

/-- Actual alpha^-1 scaling is retained on both original full/fiber forms. -/
theorem gaussianLift_alpha_annihilation_difference {J : Type*} (B : HilbertBasis J ℂ OneBoson)
    (α δ : ℝ) (ha : 1 ≤ α) (hδ : δ ≤ centerLiftTubeRadius)
    (hsmall : (α ^ 2)⁻¹ < collectiveCenterWorkingRadius / 4)
    (u : centerTubeFockSpace α δ) (hu : u.val ∈ (jointMomentumNumber B).domain)
    (g : OneBoson) (N : ℕ) (hcut : cutoff Sector N u.val = u.val) :
    let hα : 0 < α := lt_of_lt_of_le zero_lt_one ha
    let T := alphaFullFormGraphMap α (ne_of_gt hα)
    let v := gaussianLiftFormInput B α δ hα hδ u hu
    let U := fiberPhysicalGraphLift B α ha ⟨u.val, hu⟩
    weightedFullAlphaAnnihilationForm unitConfigurationWeight unitConfigurationWeight_measurable
      (by norm_num : (0 : ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation α ha g (T v) (T v) =
      weightedFiberAnnihilationForm unitConfigurationWeight unitConfigurationWeight_measurable
        (by norm_num : (0 : ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation B α ha g U U -
      weightedFiberAnnihilationForm (gaussianLiftOverlapFieldWeight α) (gaussianLiftOverlapFieldWeight_measurable α)
        (by norm_num : (0 : ℝ) ≤ 1) (fun n => ae_of_all _ (gaussianLiftOverlapFieldWeight_unit_bound α n))
        (gaussianLiftOverlapFieldWeight_permutation α) B α ha g U U := by
  let hα : 0 < α := lt_of_lt_of_le zero_lt_one ha
  let v := gaussianLiftFormInput B α δ hα hδ u hu
  let U := fiberPhysicalGraphLift B α ha ⟨u.val, hu⟩
  have hfull := weightedFullAlphaAnnihilationForm_original_input unitConfigurationWeight
    unitConfigurationWeight_measurable 1 (by norm_num) unitConfigurationWeight_bound unitConfigurationWeight_permutation
    α ha g v v
  have h0 := weightedFiberAnnihilationForm_native unitConfigurationWeight unitConfigurationWeight_measurable
    (by norm_num : (0 : ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation B α ha g U
  have hR := weightedFiberAnnihilationForm_native (gaussianLiftOverlapFieldWeight α)
    (gaussianLiftOverlapFieldWeight_measurable α) (by norm_num : (0 : ℝ) ≤ 1)
    (fun n => ae_of_all _ (gaussianLiftOverlapFieldWeight_unit_bound α n))
    (gaussianLiftOverlapFieldWeight_permutation α) B α ha g U
  have hN := gaussianLift_alphaFiber_number_input B α δ ha u hu
  change alphaFiberNumberMap B α ha U = _ at hN
  rw [hN, centerTubeNumberFormInput_embedding] at h0 hR
  dsimp only
  rw [hfull, gaussianLift_unit_annihilation_difference B α δ hα hδ hsmall u hu g N hcut, h0, hR, mul_sub]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators

/-- The actual unweighted singular lift identity follows from native
operator/form-norm UV limits; no singular integral is interchanged with a limit. -/
theorem gaussianLift_singular_annihilation_difference {J : Type*} (B : HilbertBasis J ℂ OneBoson)
    (α δ : ℝ) (ha : 1 ≤ α) (hδ : δ ≤ centerLiftTubeRadius)
    (hsmall : (α ^ 2)⁻¹ < collectiveCenterWorkingRadius / 4)
    (u : centerTubeFockSpace α δ) (hu : u.val ∈ (jointMomentumNumber B).domain)
    (c : ℝ) (N : ℕ) (hcut : cutoff Sector N u.val = u.val) :
    let hα : 0 < α := lt_of_lt_of_le zero_lt_one ha
    let T := alphaFullFormGraphMap α (ne_of_gt hα)
    let v := gaussianLiftFormInput B α δ hα hδ u hu
    let U := fiberPhysicalGraphLift B α ha ⟨u.val, hu⟩
    weightedFullAlphaSingularAnnihilationForm unitConfigurationWeight unitConfigurationWeight_measurable
      (by norm_num : (0 : ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation α ha c (T v) (T v) =
      weightedFiberSingularAnnihilationForm unitConfigurationWeight unitConfigurationWeight_measurable
        (by norm_num : (0 : ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation B
        (fun n q K => rfl) α ha c U U -
      weightedFiberSingularAnnihilationForm (gaussianLiftOverlapFieldWeight α) (gaussianLiftOverlapFieldWeight_measurable α)
        (by norm_num : (0 : ℝ) ≤ 1) (fun n => ae_of_all _ (gaussianLiftOverlapFieldWeight_unit_bound α n))
        (gaussianLiftOverlapFieldWeight_permutation α) B
        (gaussianLiftOverlapFieldWeight_translation α hsmall) α ha c U U := by
  let hα : 0 < α := lt_of_lt_of_le zero_lt_one ha
  let T := alphaFullFormGraphMap α (ne_of_gt hα)
  let v := gaussianLiftFormInput B α δ hα hδ u hu
  let U := fiberPhysicalGraphLift B α ha ⟨u.val, hu⟩
  have hf := weightedFullAlphaAnnihilationForm_diagonal_nat_tendsto unitConfigurationWeight
    unitConfigurationWeight_measurable 1 (by norm_num) unitConfigurationWeight_bound unitConfigurationWeight_permutation
    α ha c (T v)
  have h0 := ((boundedFormEvaluation_continuous U U).tendsto _).comp
    (weightedFiberSingularAnnihilationForm_nat_tendsto unitConfigurationWeight unitConfigurationWeight_measurable
      (by norm_num : (0 : ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation B
      (fun n q K => rfl) α ha c)
  have hR := ((boundedFormEvaluation_continuous U U).tendsto _).comp
    (weightedFiberSingularAnnihilationForm_nat_tendsto (gaussianLiftOverlapFieldWeight α)
      (gaussianLiftOverlapFieldWeight_measurable α) (by norm_num : (0 : ℝ) ≤ 1)
      (fun n => ae_of_all _ (gaussianLiftOverlapFieldWeight_unit_bound α n))
      (gaussianLiftOverlapFieldWeight_permutation α) B
      (gaussianLiftOverlapFieldWeight_translation α hsmall) α ha c)
  have hfinite (k : ℕ) := gaussianLift_alpha_annihilation_difference B α δ ha hδ hsmall u hu
    (physicalInverseNormCutoffSmearing c (positiveNatCutoff k).val (positiveNatCutoff k).property) N hcut
  exact tendsto_nhds_unique (hf.congr' (Eventually.of_forall hfinite)) (h0.sub hR)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Literal source Gaussian overlap times an original configuration weight. -/
def gaussianLiftAdjustedWeight (α : ℝ) (m : ∀ n, Coordinates (n + 1) → ℂ)
    (n : ℕ) (K : Coordinates (n + 1)) : ℂ :=
  (1 - gaussianLiftOverlapFieldWeight α n K) * m n K

theorem gaussianLiftAdjustedWeight_measurable (α : ℝ)
    (m : ∀ n, Coordinates (n + 1) → ℂ) (hm : ∀ n, Measurable (m n)) (n : ℕ) :
    Measurable (gaussianLiftAdjustedWeight α m n) :=
  (measurable_const.sub (gaussianLiftOverlapFieldWeight_measurable α n)).mul (hm n)

theorem gaussianLiftAdjustedWeight_permutation (α : ℝ)
    (m : ∀ n, Coordinates (n + 1) → ℂ)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
      m n (coordinatePermutation (n + 1) (extendSpectator n τ) K) = m n K)
    (n : ℕ) (τ : Equiv.Perm (Fin n)) (K : Coordinates (n + 1)) :
    gaussianLiftAdjustedWeight α m n (coordinatePermutation (n + 1) (extendSpectator n τ) K) =
      gaussianLiftAdjustedWeight α m n K := by
  unfold gaussianLiftAdjustedWeight
  rw [gaussianLiftOverlapFieldWeight_permutation, hp]

theorem gaussianLiftAdjustedWeight_translation (α : ℝ)
    (hsmall : (α ^ 2)⁻¹ < collectiveCenterWorkingRadius / 4)
    (m : ∀ n, Coordinates (n + 1) → ℂ)
    (ht : ∀ n x K, m n (configurationShift (n + 1) x K) = m n K)
    (n : ℕ) (x : Spatial.EuclideanSpace3) (K : Coordinates (n + 1)) :
    gaussianLiftAdjustedWeight α m n (configurationShift (n + 1) x K) =
      gaussianLiftAdjustedWeight α m n K := by
  unfold gaussianLiftAdjustedWeight
  rw [gaussianLiftOverlapFieldWeight_translation α hsmall, ht]

theorem gaussianLiftOverlapComplement_norm_bound (α : ℝ) (n : ℕ) (K : Coordinates (n + 1)) :
    ‖1 - gaussianLiftOverlapFieldWeight α n K‖ ≤ 1 := by
  let p := Prod.swap (splitCoordinates n 0 K)
  have h := centerOverlapWeight_bounds n α collectiveCenterWorkingRadius p
  change ‖1 - (centerOverlapWeight n α collectiveCenterWorkingRadius p : ℂ)‖ ≤ 1
  have he : (1 : ℂ) - (centerOverlapWeight n α collectiveCenterWorkingRadius p : ℂ) =
      ((1 - centerOverlapWeight n α collectiveCenterWorkingRadius p : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_one]
  rw [he, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr h.2)]
  linarith only [h.1]

theorem gaussianLiftAdjustedWeight_bound (α : ℝ)
    (m : ∀ n, Coordinates (n + 1) → ℂ) (r : ℝ) (hb : ∀ n K, ‖m n K‖ ≤ r)
    (n : ℕ) (K : Coordinates (n + 1)) : ‖gaussianLiftAdjustedWeight α m n K‖ ≤ r := by
  calc
    _ = ‖1 - gaussianLiftOverlapFieldWeight α n K‖ * ‖m n K‖ := norm_mul _ _
    _ ≤ 1 * ‖m n K‖ := mul_le_mul_of_nonneg_right (gaussianLiftOverlapComplement_norm_bound α n K) (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact hb n K

theorem gaussianLiftAdjustedWeight_insert (α : ℝ)
    (m : ∀ n, Coordinates (n + 1) → ℂ) (n : ℕ)
    (p : Coordinates n × Spatial.EuclideanSpace3) :
    gaussianLiftAdjustedWeight α m n (empiricalInsertCoordinates n p) =
      ((1 - centerOverlapWeight n α collectiveCenterWorkingRadius p : ℝ) : ℂ) *
        m n (empiricalInsertCoordinates n p) := by
  unfold gaussianLiftAdjustedWeight
  rw [gaussianLiftOverlapFieldWeight_insert, Complex.ofReal_sub, Complex.ofReal_one]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- Actual original weighted finite-smearing lift identity. The output fiber
coefficient is the literal Gaussian overlap times the original weight. -/
theorem gaussianLift_weighted_annihilation_identity {J : Type*} (B : HilbertBasis J ℂ OneBoson)
    (α δ : ℝ) (hα : 0 < α) (hδ : δ ≤ centerLiftTubeRadius)
    (hsmall : (α ^ 2)⁻¹ < collectiveCenterWorkingRadius / 4)
    (u : centerTubeFockSpace α δ) (hu : u.val ∈ (jointMomentumNumber B).domain)
    (m : ∀ n, Coordinates (n + 1) → ℂ) (hm : ∀ n, Measurable (m n))
    (r : ℝ) (hr : 0 ≤ r) (hb : ∀ n K, ‖m n K‖ ≤ r)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
      m n (coordinatePermutation (n + 1) (extendSpectator n τ) K) = m n K)
    (ht : ∀ n x K, m n (configurationShift (n + 1) x K) = m n K)
    (g : OneBoson) (N : ℕ) (hcut : cutoff Sector N u.val = u.val) :
    weightedFullAnnihilationForm m hm hr (fun n => ae_of_all _ (hb n)) hp g
      (gaussianLiftFormInput B α δ hα hδ u hu) (gaussianLiftFormInput B α δ hα hδ u hu) =
      ⟪u.val, configurationWeightedAnnihilationHalfMap (gaussianLiftAdjustedWeight α m)
        (gaussianLiftAdjustedWeight_measurable α m hm) hr
        (fun n => ae_of_all _ (gaussianLiftAdjustedWeight_bound α m r hb n))
        (gaussianLiftAdjustedWeight_permutation α m hp) g (centerTubeNumberFormInput α δ hα u)⟫_ℂ := by
  let V := centerTubeNumberFormInput α δ hα u
  have hV : numberDomainEmbedding (1 / 2) (by norm_num) V = u.val := centerTubeNumberFormInput_embedding α δ hα u
  have hN : cutoff Sector N (numberDomainEmbedding (1 / 2) (by norm_num) V) =
      numberDomainEmbedding (1 / 2) (by norm_num) V := by rw [hV]; exact hcut
  have hfiber := configurationWeightedAnnihilation_pairing_integral_cutoff (gaussianLiftAdjustedWeight α m)
    (gaussianLiftAdjustedWeight_measurable α m hm) r hr
    (fun n => ae_of_all _ (gaussianLiftAdjustedWeight_bound α m r hb n))
    (gaussianLiftAdjustedWeight_permutation α m hp) g V N hN
  have hc (n : ℕ) (x : Spatial.EuclideanSpace3) (p : Coordinates n × Spatial.EuclideanSpace3) :
      m n (empiricalInsertCoordinates n (configurationShift n x p.1, p.2 - x)) =
        m n (empiricalInsertCoordinates n p) := by
    rw [← configurationShift_insert]
    exact ht n x _
  have hfull := gaussianLiftFullAnnihilationForm_cutoff B α δ hα hδ hsmall u hu m hm r hr hb hp hc g N hcut
  rw [hV] at hfiber
  simp only [gaussianLiftAdjustedWeight_insert, mul_assoc] at hfiber
  exact hfull.trans hfiber.symm

end Spatial.Analysis

end
end
