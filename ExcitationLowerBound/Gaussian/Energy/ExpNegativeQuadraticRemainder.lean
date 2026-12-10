import ExcitationLowerBound.Center.Measure.BochnerDiagonalGraphs
import ExcitationLowerBound.Center.Measure.CenterResponseCovariance
import ExcitationLowerBound.Center.Partition.ConfigurationMultiplierOperatorDifference
import ExcitationLowerBound.Center.Partition.LpTranslationDifferences
import ExcitationLowerBound.Gaussian.Energy.CenterLiftGaussianOverlap
import ExcitationLowerBound.Gaussian.Energy.GaussianLiftCenterMoment
import ExcitationLowerBound.Gaussian.Energy.GaussianLiftPairOverlap
import ExcitationLowerBound.Ground.Displacement.PhysicalEnergyWindowKinetic
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Basic

/-!
# Exp Negative Quadratic Remainder
-/

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Native Gaussian neighboring-sector averaging gives the literal source
weight (1-R), including zero extensions; base-sector support is derived
from the original tube condition when this lemma is applied. -/
theorem gaussianLiftSector_weight_identity (α δ : ℝ) (hα : 0 < α)
    (hδ : δ ≤ collectiveCenterWorkingRadius / 4)
    (hsmall : (α ^ 2)⁻¹ < collectiveCenterWorkingRadius / 4)
    (g : OneBoson) (n : ℕ) (u : Sector n) (v : Sector (n + 1))
    (hu : ∀ᵐ Y ∂sectorMeasure n,
      Y ∉ empiricalCenterTube n (Real.toNNReal ((α ^ 2)⁻¹)) δ →
        SpatialInteraction.physicalSector n u Y = 0)
    (w : Coordinates n × Spatial.EuclideanSpace3 → ℂ) (hw : Measurable w)
    (r : ℝ) (hr : ∀ p, ‖w p‖ ≤ r) :
    (∫ x : Spatial.EuclideanSpace3, ∫ p : Coordinates n × Spatial.EuclideanSpace3,
      ((centerLiftGaussian (centerLiftWidthSquared α) (x + gaussianLiftPairBaseCenter n α p) *
        centerLiftGaussian (centerLiftWidthSquared α) (x + gaussianLiftPairAddedCenter n α p) : ℝ) : ℂ) *
        (w p * configurationSectorPairKernel g n u v p) ∂(sectorMeasure n).prod volume) =
      ∫ p : Coordinates n × Spatial.EuclideanSpace3,
        ((1 - centerOverlapWeight n α collectiveCenterWorkingRadius p : ℝ) : ℂ) *
          (w p * configurationSectorPairKernel g n u v p) ∂(sectorMeasure n).prod volume := by
  have hF := gaussianLiftSector_overlap_Fubini (centerLiftWidthSquared α) (centerLiftWidthSquared_pos α hα)
    α g n u v w hw r hr
  apply hF.2.trans
  apply integral_congr_ae
  have hs := (Measure.quasiMeasurePreserving_fst (μ := sectorMeasure n)
    (ν := (volume : Measure Spatial.EuclideanSpace3))).ae hu
  filter_upwards [hs] with p hsup
  classical
  by_cases hY : p.1 ∈ empiricalCenterTube n (Real.toNNReal ((α ^ 2)⁻¹)) δ
  · have hp : p ∈ centerPairTube n (Real.toNNReal ((α ^ 2)⁻¹)) collectiveCenterWorkingRadius :=
      hY.trans_le hδ
    rw [gaussianLiftPair_overlap_eq n α hα hsmall p hp]
  · have hz := hsup hY
    simp only [configurationSectorPairKernel, hz, zero_mul, star_zero, mul_zero]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Genuine absolute native lifted neighboring-sector integral, with its
literal source overlap weight, before the finite Fock sum is taken. -/
theorem gaussianLiftNativePair_integral (α δ : ℝ) (hα : 0 < α)
    (hδ : δ ≤ collectiveCenterWorkingRadius / 4)
    (hsmall : (α ^ 2)⁻¹ < collectiveCenterWorkingRadius / 4)
    (g : OneBoson) (n : ℕ) (u : Sector n) (v : Sector (n + 1))
    (hu : ∀ᵐ Y ∂sectorMeasure n,
      Y ∉ empiricalCenterTube n (Real.toNNReal ((α ^ 2)⁻¹)) δ → SpatialInteraction.physicalSector n u Y = 0)
    (w : Coordinates n × Spatial.EuclideanSpace3 → ℂ) (hw : Measurable w)
    (r : ℝ) (hr : ∀ p, ‖w p‖ ≤ r)
    (hc : ∀ x p, w (configurationShift n x p.1, p.2 - x) = w p) :
    Integrable (gaussianLiftNativePairKernel (centerLiftWidthSquared α) (centerLiftWidthSquared_pos α hα)
      α g n u v w) (volume.prod ((sectorMeasure n).prod (volume : Measure Spatial.EuclideanSpace3))) ∧
    (∫ x : Spatial.EuclideanSpace3, ∫ p : Coordinates n × Spatial.EuclideanSpace3,
      gaussianLiftNativePairKernel (centerLiftWidthSquared α) (centerLiftWidthSquared_pos α hα)
        α g n u v w (x, p) ∂(sectorMeasure n).prod volume) =
      ∫ p : Coordinates n × Spatial.EuclideanSpace3,
        ((1 - centerOverlapWeight n α collectiveCenterWorkingRadius p : ℝ) : ℂ) *
          (w p * configurationSectorPairKernel g n u v p) ∂(sectorMeasure n).prod volume := by
  let s := centerLiftWidthSquared α
  let hs := centerLiftWidthSquared_pos α hα
  let J := gaussianLiftNativePairKernel s hs α g n u v w
  let F := gaussianLiftShearedPairKernel s α g n u v w
  have hF : Integrable F (volume.prod ((sectorMeasure n).prod (volume : Measure Spatial.EuclideanSpace3))) :=
    (gaussianLiftSector_overlap_Fubini s hs α g n u v w hw r hr).1
  have hAE : J =ᵐ[volume.prod ((sectorMeasure n).prod (volume : Measure Spatial.EuclideanSpace3))]
      (fun z => F (configurationPairShear n z)) := gaussianLiftNativePairKernel_shear_ae s hs α g n u v w hc
  have hI := ((configurationPairShear_preserving n).integrable_comp_of_integrable hF).congr hAE.symm
  refine ⟨hI, ?_⟩
  calc
    _ = ∫ z, J z ∂volume.prod ((sectorMeasure n).prod (volume : Measure Spatial.EuclideanSpace3)) :=
      (integral_prod J hI).symm
    _ = ∫ z, F (configurationPairShear n z)
        ∂volume.prod ((sectorMeasure n).prod (volume : Measure Spatial.EuclideanSpace3)) := integral_congr_ae hAE
    _ = ∫ z, F z ∂volume.prod ((sectorMeasure n).prod (volume : Measure Spatial.EuclideanSpace3)) :=
      (configurationPairShear_preserving n).integral_comp' F
    _ = ∫ x : Spatial.EuclideanSpace3, ∫ p : Coordinates n × Spatial.EuclideanSpace3,
        F (x, p) ∂(sectorMeasure n).prod volume := integral_prod F hF
    _ = _ := gaussianLiftSector_weight_identity α δ hα hδ hsmall g n u v hu w hw r hr

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Actual finite neighboring-sector averaging, keeping every sqrt(n+1)
and the vacuum sector before the original cutoff pairing is identified. -/
theorem gaussianLiftNative_finite_integral (α δ : ℝ) (hα : 0 < α)
    (hδ : δ ≤ collectiveCenterWorkingRadius / 4)
    (hsmall : (α ^ 2)⁻¹ < collectiveCenterWorkingRadius / 4)
    (g : OneBoson) (U : centerTubeFockSpace α δ) (N : ℕ)
    (w : ∀ n, Coordinates n × Spatial.EuclideanSpace3 → ℂ)
    (hw : ∀ n, Measurable (w n)) (r : ℝ) (hr : ∀ n p, ‖w n p‖ ≤ r)
    (hc : ∀ n x p, w n (configurationShift n x p.1, p.2 - x) = w n p) :
    let A := fun n (x : Spatial.EuclideanSpace3) =>
      (Real.sqrt (n + 1 : ℕ) : ℂ) *
        ∫ p : Coordinates n × Spatial.EuclideanSpace3,
          gaussianLiftNativePairKernel (centerLiftWidthSquared α) (centerLiftWidthSquared_pos α hα)
            α g n (U.val n) (U.val (n + 1)) (w n) (x, p) ∂(sectorMeasure n).prod volume
    Integrable (fun x => ∑ n ∈ Finset.range N, A n x) volume ∧
    (∫ x : Spatial.EuclideanSpace3, ∑ n ∈ Finset.range N, A n x) =
      ∑ n ∈ Finset.range N, (Real.sqrt (n + 1 : ℕ) : ℂ) *
        ∫ p : Coordinates n × Spatial.EuclideanSpace3,
          ((1 - centerOverlapWeight n α collectiveCenterWorkingRadius p : ℝ) : ℂ) *
            (w n p * configurationSectorPairKernel g n (U.val n) (U.val (n + 1)) p)
          ∂(sectorMeasure n).prod volume := by
  have hsupport := (mem_centerTubeFockSpace_iff_supported α δ U.val).mp U.property
  have hp (n : ℕ) := gaussianLiftNativePair_integral α δ hα hδ hsmall g n (U.val n) (U.val (n + 1))
    (hsupport n) (w n) (hw n) r (hr n) (hc n)
  dsimp only
  have hi (n : ℕ) : Integrable (fun x : Spatial.EuclideanSpace3 =>
      (Real.sqrt (n + 1 : ℕ) : ℂ) *
        ∫ p : Coordinates n × Spatial.EuclideanSpace3,
          gaussianLiftNativePairKernel (centerLiftWidthSquared α) (centerLiftWidthSquared_pos α hα)
            α g n (U.val n) (U.val (n + 1)) (w n) (x, p) ∂(sectorMeasure n).prod volume) volume :=
    (hp n).1.integral_prod_left.const_mul _
  refine ⟨integrable_finsetSum _ (fun n _ => hi n), ?_⟩
  rw [integral_finsetSum _ (fun n _ => hi n)]
  apply Finset.sum_congr rfl
  intro n hn
  rw [integral_const_mul, (hp n).2]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- The actual lifted original full form-domain state, constructed from the
original tube and joint kinetic/number graph. -/
def gaussianLiftFormInput {J : Type*} (B : HilbertBasis J ℂ OneBoson)
    (α δ : ℝ) (hα : 0 < α) (hδ : δ ≤ centerLiftTubeRadius)
    (u : centerTubeFockSpace α δ) (hu : u.val ∈ (jointMomentumNumber B).domain) : FreeFormDomain :=
  ⟨centerGaussianLiftAlpha α hα δ u, centerGaussianLiftAlpha_fullForm_mem α δ hα hδ B u hu⟩

theorem gaussianLiftFormInput_value {J : Type*} (B : HilbertBasis J ℂ OneBoson)
    (α δ : ℝ) (hα : 0 < α) (hδ : δ ≤ centerLiftTubeRadius)
    (u : centerTubeFockSpace α δ) (hu : u.val ∈ (jointMomentumNumber B).domain) :
    (gaussianLiftFormInput B α δ hα hδ u hu).val = centerGaussianLiftAlpha α hα δ u := rfl

/-- Original full finite-smearing interaction pairing, identified with the
actual original finite fiber kernel and the literal source overlap weight. -/
theorem gaussianLiftFullAnnihilationForm_cutoff {J : Type*} (B : HilbertBasis J ℂ OneBoson)
    (α δ : ℝ) (hα : 0 < α) (hδ : δ ≤ centerLiftTubeRadius)
    (hsmall : (α ^ 2)⁻¹ < collectiveCenterWorkingRadius / 4)
    (u : centerTubeFockSpace α δ) (hu : u.val ∈ (jointMomentumNumber B).domain)
    (m : ∀ n, Coordinates (n + 1) → ℂ) (hm : ∀ n, Measurable (m n))
    (r : ℝ) (hr : 0 ≤ r) (hb : ∀ n K, ‖m n K‖ ≤ r)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
      m n (coordinatePermutation (n + 1) (extendSpectator n τ) K) = m n K)
    (hc : ∀ n x p,
      m n (empiricalInsertCoordinates n (configurationShift n x p.1, p.2 - x)) =
        m n (empiricalInsertCoordinates n p))
    (g : OneBoson) (N : ℕ) (hcut : cutoff Sector N u.val = u.val) :
    weightedFullAnnihilationForm m hm hr (fun n => ae_of_all _ (hb n)) hp g
      (gaussianLiftFormInput B α δ hα hδ u hu) (gaussianLiftFormInput B α δ hα hδ u hu) =
      ∑ n ∈ Finset.range N, (Real.sqrt (n + 1 : ℕ) : ℂ) *
        ∫ p : Coordinates n × Spatial.EuclideanSpace3,
          ((1 - centerOverlapWeight n α collectiveCenterWorkingRadius p : ℝ) : ℂ) *
            (m n (empiricalInsertCoordinates n p) * configurationSectorPairKernel g n (u.val n) (u.val (n + 1)) p)
          ∂(sectorMeasure n).prod volume := by
  let U := gaussianLiftFormInput B α δ hα hδ u hu
  have hcutU : (cutoff Sector N).compLp U.val = U.val :=
    centerLiftExtension_cutoff (centerLiftWidthSquared α) (centerLiftWidthSquared_pos α hα) α N u.val hcut
  have hF := weightedFullAnnihilationForm_pairing_cutoff m hm r hr (fun n => ae_of_all _ (hb n)) hp g U N hcutU
  have hS := ae_all_iff.mpr (fun n => centerGaussianLift_sector_pairing_ae
    (centerLiftWidthSquared α) (centerLiftWidthSquared_pos α hα) α δ u m hm r hb hp g n)
  have hδw := hδ.trans centerLiftTubeRadius_lt_working_quarter.le
  have hNative := gaussianLiftNative_finite_integral α δ hα hδw hsmall g u N
    (fun n p => m n (empiricalInsertCoordinates n p))
    (fun n => (hm n).comp (continuous_empiricalInsertCoordinates n).measurable) r
    (fun n p => hb n _) hc
  apply hF.2.trans
  apply Eq.trans _ hNative.2
  apply integral_congr_ae
  filter_upwards [hS] with x hx
  exact Finset.sum_congr rfl (fun n _ => hx n)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
universe u
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- The actual Gaussian lift preserves the complete alpha kinetic/number
 graph norm, including the original ambient mass. -/
theorem gaussianLift_alphaGraph_norm_sq {J : Type u} (B : HilbertBasis J ℂ OneBoson)
    (α δ : ℝ) (ha : 1 ≤ α) (hδ : δ ≤ centerLiftTubeRadius)
    (u : centerTubeFockSpace α δ) (hu : u.val ∈ (jointMomentumNumber B).domain) :
    ‖alphaFullFormGraphMap α (by linarith)
      (gaussianLiftFormInput B α δ (lt_of_lt_of_le zero_lt_one ha) hδ u hu)‖ ^ 2 =
      ‖fiberPhysicalGraphLift B α ha ⟨u.val, hu⟩‖ ^ 2 := by
  let hα : 0 < α := lt_of_lt_of_le zero_lt_one ha
  let w := gaussianLiftFormInput B α δ hα hδ u hu
  let U : (jointMomentumNumber B).domain := ⟨u.val, hu⟩
  have hj := (jointMomentumNumber_domain B u.val).mp hu
  have hP : ∀ j, u.val ∈ (phononMomentum B j).domain := (Submodule.mem_iInf _).mp hj.1
  obtain ⟨hJN, hN⟩ := (gaussianLift.{u, u} α δ hα hδ u).2.1 ⟨u.val, hj.2⟩ rfl
  obtain ⟨hJP, hMom⟩ := (gaussianLift.{u, u} α δ hα hδ u).2.2.1 B hP
  have hNW : uniformRootInput w =
      (⟨centerGaussianLiftAlpha α hα δ u, hJN⟩ : (physicalNumberPower (1 / 2)).domain) :=
    Subtype.ext rfl
  have hPW : (⟨w.val, freeForm_momentum_mem (show freeFormOperator.domain from w)⟩ : freeMomentumModulus.domain) =
      ⟨centerGaussianLiftAlpha α hα δ u, hJP⟩ := Subtype.ext rfl
  have hf := alphaFullFormGraphInput_norm_sq α (ne_of_gt hα) w
  change ‖alphaFullFormGraphMap α (ne_of_gt hα) w‖ ^ 2 = ‖w.val‖ ^ 2 +
    ‖freeMomentumModulus ⟨w.val, freeForm_momentum_mem (show freeFormOperator.domain from w)⟩‖ ^ 2 +
    α⁻¹ ^ 2 * ‖freeRootNumber ⟨w.val, freeForm_rootNumber_mem (show freeFormOperator.domain from w)⟩‖ ^ 2 at hf
  rw [← uniformRootInput_action, hNW, hPW, hN, hMom] at hf
  have hm : ‖w.val‖ ^ 2 = ‖u.val‖ ^ 2 := (gaussianLift.{u, u} α δ hα hδ u).1
  rw [hm] at hf
  have hb := alphaMomentumNumberGraph_norm_sq B α (ne_of_gt hα) U
  change ‖fiberPhysicalGraphLift B α ha U‖ ^ 2 = _ at hb
  have hcomp (j : Fin 3) : jointMomentumNumber B U (.inl j) = phononMomentum B j ⟨u.val, hP j⟩ := by
    rw [jointMomentumNumber_apply]
    rfl
  have hnum : jointMomentumNumber B U (.inr ()) = phononNumberPower (1 / 2) ⟨u.val, hj.2⟩ := by
    rw [jointMomentumNumber_apply]
    rfl
  simp only [hcomp, hnum] at hb
  exact hf.trans hb.symm

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators

/-- Physical negative-cv form in the actual complete alpha graph norm. -/
theorem fullSpacePhysicalForm_diagonal_alphaGraph (α : ℝ) (ha : 1 ≤ α) (u : FreeFormDomain) :
    (fullSpacePhysicalForm α ha (show freeFormOperator.domain from u)
      (show freeFormOperator.domain from u)).re =
      ‖alphaFullFormGraphMap α (by linarith) u‖ ^ 2 - ‖u.val‖ ^ 2 -
        2 * (weightedFullAlphaSingularAnnihilationForm unitConfigurationWeight
          unitConfigurationWeight_measurable (by norm_num : (0 : ℝ) ≤ 1)
          unitConfigurationWeight_bound unitConfigurationWeight_permutation α ha (dilationAmplitude (2 * Real.pi))
          (alphaFullFormGraphMap α (by linarith) u) (alphaFullFormGraphMap α (by linarith) u)).re := by
  let T := alphaFullFormGraphMap α (by linarith : α ≠ 0) u
  have hg := graphDomain_norm_sq (alphaFullFormOperator α) (alphaFullFormOperator_closed α) T
  rw [alphaFullFormGraphMap_inclusion, freeFormDomainInclusion_apply] at hg
  have hk := alphaFullGraphAction_norm_sq α ha u
  have hq := fullSpacePhysicalForm_diagonal_graph α ha u
  change ‖T‖ ^ 2 = ‖u.val‖ ^ 2 + _ at hg
  change ‖graphAction (alphaFullFormOperator α) (alphaFullFormOperator_closed α) T‖ ^ 2 = _ at hk
  change (fullSpacePhysicalForm α ha (show freeFormOperator.domain from u)
    (show freeFormOperator.domain from u)).re = ‖T‖ ^ 2 - ‖u.val‖ ^ 2 - _
  linarith only [hg, hk, hq]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- Original hard-cutoff fiber pairing as the actual finite physical kernel
integral, preserving the native sqrt(n+1) and distinguished insertion. -/
theorem configurationWeightedAnnihilation_pairing_integral_cutoff
    (m : ∀ n, Coordinates (n + 1) → ℂ) (hm : ∀ n, Measurable (m n))
    (r : ℝ) (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n + 1), ‖m n K‖ ≤ r)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
      m n (coordinatePermutation (n + 1) (extendSpectator n τ) K) = m n K)
    (g : OneBoson) (u : PhononNumberFormGraph) (N : ℕ)
    (hcut : cutoff Sector N (numberDomainEmbedding (1 / 2) (by norm_num) u) =
      numberDomainEmbedding (1 / 2) (by norm_num) u) :
    let U := numberDomainEmbedding (1 / 2) (by norm_num) u
    ⟪U, configurationWeightedAnnihilationHalfMap m hm hr hb hp g u⟫_ℂ =
      ∑ n ∈ Finset.range N, (Real.sqrt (n + 1 : ℕ) : ℂ) *
        ∫ p : Coordinates n × Spatial.EuclideanSpace3,
          m n (empiricalInsertCoordinates n p) * configurationSectorPairKernel g n (U n) (U (n + 1)) p
          ∂(sectorMeasure n).prod volume := by
  dsimp only
  apply (configurationWeightedAnnihilation_pairing_cutoff m hm r hr hb hp g u N hcut).trans
  apply Finset.sum_congr rfl
  intro n hn
  apply (configurationWeightedSectorAnnihilation_pairing_integral m hm r hb hp g n _ _).trans
  apply congrArg (fun z : ℂ => (Real.sqrt (n + 1 : ℕ) : ℂ) * z)
  apply integral_congr_ae
  let V : BosonicFockSpace := numberDomainEmbedding (1 / 2) (by norm_num) u
  exact ae_of_all _ (fun p => congrArg
    (fun K : Coordinates (n + 1) => m n K * configurationSectorPairKernel g n (V n) (V (n + 1)) p)
    (configurationInsertion_eq_empiricalInsertCoordinates n p))

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

/-- Difference of squared norms, with the exact product of first-order bounds. -/
theorem abs_norm_sq_sub_norm_sq_le {E : Type*} [NormedAddCommGroup E] (x y : E) :
    |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ ‖x - y‖ * (‖x‖ + ‖y‖) := by
  calc
    _ = |(‖x‖ - ‖y‖) * (‖x‖ + ‖y‖)| := by congr 1; ring
    _ = |‖x‖ - ‖y‖| * (‖x‖ + ‖y‖) := by
      rw [abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y))]
    _ ≤ _ := mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le x y)
      (add_nonneg (norm_nonneg x) (norm_nonneg y))

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

/-- An O(h²) vector increment error gives the exact O(h³) square error. -/
theorem smallIncrement_norm_control {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d b : E) (h B R : ℝ) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hb : ‖b‖ ≤ B) (he : ‖d - h • b‖ ≤ R * h ^ 2) :
    ‖d‖ ≤ (B + R) * h ∧
      |‖d‖ ^ 2 - h ^ 2 * ‖b‖ ^ 2| ≤ R * (2 * B + R) * h ^ 3 := by
  have hn : ‖h • b‖ = h * ‖b‖ := by rw [norm_smul, Real.norm_of_nonneg hh]
  have hnb : ‖h • b‖ ≤ h * B := by rw [hn]; exact mul_le_mul_of_nonneg_left hb hh
  have hh2 : h ^ 2 ≤ h := by nlinarith only [mul_le_mul_of_nonneg_left hh1 hh]
  have hrh := mul_le_mul_of_nonneg_left hh2 hR
  have hd : ‖d‖ ≤ (B + R) * h := by
    have ht := norm_add_le (d - h • b) (h • b)
    rw [sub_add_cancel] at ht
    nlinarith only [ht, he, hnb, hrh]
  have hsum : ‖d‖ + ‖h • b‖ ≤ (2 * B + R) * h := by linarith only [hd, hnb]
  refine ⟨hd, ?_⟩
  calc
    _ = |‖d‖ ^ 2 - ‖h • b‖ ^ 2| := by rw [hn, mul_pow]
    _ ≤ ‖d - h • b‖ * (‖d‖ + ‖h • b‖) := abs_norm_sq_sub_norm_sq_le d (h • b)
    _ ≤ (R * h ^ 2) * ((2 * B + R) * h) :=
      mul_le_mul he hsum (add_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg hR (sq_nonneg _))
    _ = _ := by ring

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

/-- The sharp source negative-exponential remainder, valid for every s>=0. -/
theorem expNegative_quadratic_remainder (s : ℝ) (hs : 0 ≤ s) :
    |1 - Real.exp (-s) - s| ≤ s ^ 2 / 2 := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => 1 - t + t ^ 2 / 2 - Real.exp (-t))
      (-1 + x + Real.exp (-x)) x := by
    convert (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).add
      (((hasDerivAt_id x).pow 2).div_const 2)).sub
        ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg) using 1
    · rfl
    · dsimp; ring
  have hm := monotone_of_hasDerivAt_nonneg hd (fun x => by
    change 0 ≤ -1 + x + Real.exp (-x)
    have h := Real.add_one_le_exp (-x)
    linarith only [h])
  have hh := hm hs
  norm_num at hh
  have hl := Real.add_one_le_exp (-s)
  apply abs_le.mpr
  constructor <;> linarith only [hh, hl, sq_nonneg s]

end Spatial.Analysis

end
end
