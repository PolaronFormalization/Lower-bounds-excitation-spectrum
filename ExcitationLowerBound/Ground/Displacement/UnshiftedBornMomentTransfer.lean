import ExcitationLowerBound.Center.Measure.JointConfigurationIntegrals
import ExcitationLowerBound.Ground.Displacement.CenteringDensityObservable
import ExcitationLowerBound.Ground.Displacement.L2TranslationPeriods
import ExcitationLowerBound.Ground.Displacement.UnshiftedCenteredSupport
import ExcitationLowerBound.Ground.Displacement.GaussianLiftScoreObservable
import ExcitationLowerBound.Ground.Displacement.RealGaussianMomentRatios
import ExcitationLowerBound.Moments.ConcentrationRateBudget
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Probability.FiniteBoundedLipschitzDistance

/-!
# Born Moment Transfer
-/

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis
open Spatial.Bosons

theorem centeredEmpirical_translated_overlap_sum {n : ℕ} (α : ℝ) (Y : Coordinates n)
    (q : Spatial.EuclideanSpace3) :
    pekarTranslatedOverlap (centeredEmpiricalConfigurationMeasure α Y) q =
      ((Real.toNNReal ((α^2)⁻¹)):ℝ)*∑ i : Fin n,
        pekarFieldSquareValue (Y i-collectiveCenter (scaledEmpiricalConfigurationMeasure α Y)+q) := by
  rw [pekarTranslatedOverlap_eq_shift]
  unfold centeredEmpiricalConfigurationMeasure
  change (∫ y, pekarFieldSquareValue (y+q) ∂Measure.map
    (fun y => y+(-collectiveCenter (scaledEmpiricalConfigurationMeasure α Y)))
      (scaledEmpiricalConfigurationMeasure α Y)) = _
  obtain ⟨A,L,hA,hL⟩ := pekarFieldSquareValue_bounded_lipschitz
  have hm : Measurable (fun y : Spatial.EuclideanSpace3 => y+(-collectiveCenter (scaledEmpiricalConfigurationMeasure α Y))) :=
    (continuous_id.add continuous_const).measurable
  have hf : AEStronglyMeasurable (fun y : Spatial.EuclideanSpace3 => pekarFieldSquareValue (y+q))
      (Measure.map (fun y => y+(-collectiveCenter (scaledEmpiricalConfigurationMeasure α Y)))
        (scaledEmpiricalConfigurationMeasure α Y)) :=
    (hL.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  rw [integral_map hm.aemeasurable hf]
  unfold scaledEmpiricalConfigurationMeasure empiricalConfigurationMeasure
  rw [integral_smul_nnreal_measure,
    integral_finsetSum_measure (fun i _ => integrable_dirac (by simp))]
  simp only [integral_dirac,NNReal.smul_def,smul_eq_mul,sub_eq_add_neg]

def centeredEmpiricalGaussianPolynomialPositive {n : ℕ} (α s lam γ : ℝ) (Y : Coordinates n) : ℝ :=
  ∫ q, max (pekarCenteringPolynomial lam γ
    (centerScoreMap (translatedProbabilityMeasure q (centeredEmpiricalConfigurationMeasure α Y)) 0)
    (pekarTranslatedOverlap (centeredEmpiricalConfigurationMeasure α Y) q)) 0*centerLiftGaussian s q^2

theorem measurable_centeredEmpirical_translated_overlap (α : ℝ) (n : ℕ) :
    Measurable (fun p : Coordinates n × Spatial.EuclideanSpace3 =>
      pekarTranslatedOverlap (centeredEmpiricalConfigurationMeasure α p.1) p.2) := by
  simp_rw [centeredEmpirical_translated_overlap_sum]
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro i _
  obtain ⟨A,L,hA,hL⟩ := pekarFieldSquareValue_bounded_lipschitz
  exact hL.continuous.measurable.comp
    ((((measurable_pi_apply i).comp measurable_fst).sub
      ((measurable_canonicalEmpiricalCenter α n).comp measurable_fst)).add measurable_snd)

theorem measurable_centeredEmpiricalGaussianPolynomialPositive (α s lam γ : ℝ) (n : ℕ) :
    Measurable (centeredEmpiricalGaussianPolynomialPositive (n := n) α s lam γ) := by
  have hm : Measurable (fun p : Coordinates n × Spatial.EuclideanSpace3 =>
      max (pekarCenteringPolynomial lam γ
        (centerScoreMap (translatedProbabilityMeasure p.2 (centeredEmpiricalConfigurationMeasure α p.1)) 0)
        (pekarTranslatedOverlap (centeredEmpiricalConfigurationMeasure α p.1) p.2)) 0*
          centerLiftGaussian s p.2^2) :=
    (((pekarCenteringPolynomial_continuous lam γ).measurable.comp
      ((measurable_centeredEmpirical_translated_score α n).prodMk
        (measurable_centeredEmpirical_translated_overlap α n))).max measurable_const).mul
      (((centerLiftGaussian_contDiff s).continuous.measurable.comp measurable_snd).pow_const 2)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Spatial.EuclideanSpace3))).measurable

theorem centeredEmpiricalGaussianPolynomialPositive_nonneg {n : ℕ} (α s lam γ : ℝ) (Y : Coordinates n) :
    0 ≤ centeredEmpiricalGaussianPolynomialPositive α s lam γ Y := by
  apply integral_nonneg
  intro q
  exact mul_nonneg (le_max_right _ _) (sq_nonneg _)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis
open Spatial.Bosons

theorem measurable_jointConfigurationCenteringPolynomial (α lam γ : ℝ) :
    Measurable (fun c : JointConfiguration =>
      centeringDensityObservable lam γ (scaledEmpiricalConfigurationMeasure α c.2)) := by
  apply jointConfiguration_measurable
  intro n
  have hS : Measurable (fun Y : Coordinates n =>
      centerScoreMap (scaledEmpiricalConfigurationMeasure α Y) 0) := by
    have hs : Measurable (fun Y : Coordinates n => ∑ i : Fin n, pekarTranslationScoreVector (Y i)) := by
      apply Finset.measurable_sum
      intro i _
      exact pekarTranslationScoreVector_contDiff.continuous.measurable.comp (measurable_pi_apply i)
    have he : (fun Y : Coordinates n => centerScoreMap (scaledEmpiricalConfigurationMeasure α Y) 0) =
      fun Y => ((Real.toNNReal ((α^2)⁻¹)):ℝ) • ∑ i : Fin n, pekarTranslationScoreVector (Y i) := by
      funext Y
      simp only [scaledEmpiricalConfigurationMeasure,centerScoreMap_empirical,sub_zero]
    rw [he]
    convert hs.const_smul ((Real.toNNReal ((α^2)⁻¹)):ℝ) using 1
  have hT : Measurable (fun Y : Coordinates n => ∫ y, pekarFieldSquareValue y
      ∂scaledEmpiricalConfigurationMeasure α Y) := by
    have he : (fun Y : Coordinates n => ∫ y, pekarFieldSquareValue y
        ∂scaledEmpiricalConfigurationMeasure α Y) =
        fun Y => ((Real.toNNReal ((α^2)⁻¹)):ℝ) * ∑ i : Fin n, pekarFieldSquareValue (Y i) := by
      funext Y
      unfold scaledEmpiricalConfigurationMeasure empiricalConfigurationMeasure
      rw [integral_smul_nnreal_measure,
        integral_finsetSum_measure (fun i _ => integrable_dirac (by simp))]
      simp only [integral_dirac,NNReal.smul_def,smul_eq_mul]
    rw [he]
    apply Measurable.const_mul
    apply Finset.measurable_sum
    intro i _
    obtain ⟨A,L,hA,hL⟩ := pekarFieldSquareValue_bounded_lipschitz
    exact hL.continuous.measurable.comp (measurable_pi_apply i)
  change Measurable (fun Y : Coordinates n => pekarCenteringPolynomial lam γ
    (centerScoreMap (scaledEmpiricalConfigurationMeasure α Y) 0)
    (∫ y, pekarFieldSquareValue y ∂scaledEmpiricalConfigurationMeasure α Y))
  unfold pekarCenteringPolynomial
  exact (hS.norm.pow_const 2).add
    ((measurable_const.mul ((hT.sub measurable_const).pow_const 2)).mul
      (((hT.sub measurable_const).pow_const 2).sub measurable_const))

/-- The original source P4 has a global scalar lower bound, so integrability
of its positive part suffices on every finite original Born law. -/
theorem pekarCenteringPolynomial_lower (lam γ : ℝ) (hlam : 0 ≤ lam)
    (z : Spatial.EuclideanSpace3) (t : ℝ) :
    -(lam*γ^4) ≤ pekarCenteringPolynomial lam γ z t := by
  have h := mul_nonneg hlam (sq_nonneg ((t-pekarFieldFourthMoment)^2-γ^2/2))
  have hγ := mul_nonneg hlam (sq_nonneg (γ^2))
  unfold pekarCenteringPolynomial
  nlinarith only [h,hγ,sq_nonneg ‖z‖]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Source centered preparation gives BOTH original Born-law moments;
P4 integrability uses its proved global lower bound, not positivity. -/
theorem unshiftedCentered_polynomial_moments (lam δ a0 C α a : ℝ)
    (hlam : 0 ≤ lam) (hδ : 0 < δ) (hδtube : δ ≤ collectiveCenterTubeRadius)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (haa : a ≤ a0)
    (hbound : ∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν],
      boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν < δ →
      ‖collectiveCenter ν‖ ≤ a →
      ‖centerScoreMap ν 0‖^2 ≤ C*a^2 ∧
      centeringDensityObservable lam condensationPolynomialGamma ν ≤ C*a^2)
    (U : ElectronPhononSpace) (hU : ‖U‖=1)
    (hsupport : JointConfigurationSupported U {c |
      empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c < δ ∧
      ‖collectiveCenter (scaledEmpiricalConfigurationMeasure α c.2)‖ ≤ a}) :
    Integrable (jointConfigurationScoreSquared α) (jointConfigurationMeasure U) ∧
    (∫ c, jointConfigurationScoreSquared α c ∂jointConfigurationMeasure U) ≤ C*a^2 ∧
    Integrable (fun c : JointConfiguration => centeringDensityObservable lam condensationPolynomialGamma
      (scaledEmpiricalConfigurationMeasure α c.2)) (jointConfigurationMeasure U) ∧
    (∫ c : JointConfiguration, centeringDensityObservable lam condensationPolynomialGamma
      (scaledEmpiricalConfigurationMeasure α c.2) ∂jointConfigurationMeasure U) ≤ C*a^2 := by
  let := jointConfigurationMeasure_isProbability U hU
  have hae := jointConfigurationSupported_ae_centered α δ a hδ hδtube U hsupport
  have hb : ∀ᵐ c ∂jointConfigurationMeasure U,
      jointConfigurationScoreSquared α c ≤ C*a^2 ∧
      centeringDensityObservable lam condensationPolynomialGamma
        (scaledEmpiricalConfigurationMeasure α c.2) ≤ C*a^2 := by
    filter_upwards [hae] with c hc
    let : IsFiniteMeasure (scaledEmpiricalConfigurationMeasure α c.2) := by
      unfold scaledEmpiricalConfigurationMeasure
      infer_instance
    exact hbound _ hc.1 hc.2
  have hs : Integrable (jointConfigurationScoreSquared α) (jointConfigurationMeasure U) := by
    apply (integrable_const (C*a^2)).mono' (measurable_jointConfigurationScoreSquared α).aestronglyMeasurable
    filter_upwards [hb] with c hc
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hc.1
  have hP : Integrable (fun c : JointConfiguration => centeringDensityObservable lam condensationPolynomialGamma
      (scaledEmpiricalConfigurationMeasure α c.2)) (jointConfigurationMeasure U) := by
    apply (integrable_const (C*a^2+lam*condensationPolynomialGamma^4)).mono'
      (measurable_jointConfigurationCenteringPolynomial α lam condensationPolynomialGamma).aestronglyMeasurable
    filter_upwards [hb] with c hc
    rw [Real.norm_eq_abs]
    have hu := hc.2
    have hl := pekarCenteringPolynomial_lower lam condensationPolynomialGamma hlam
      (centerScoreMap (scaledEmpiricalConfigurationMeasure α c.2) 0)
      (∫ y, pekarFieldSquareValue y ∂scaledEmpiricalConfigurationMeasure α c.2)
    change -(lam*condensationPolynomialGamma^4) ≤ centeringDensityObservable lam condensationPolynomialGamma
      (scaledEmpiricalConfigurationMeasure α c.2) at hl
    exact abs_le.mpr ⟨by nlinarith [mul_nonneg hC (sq_nonneg a)],
      by nlinarith [mul_nonneg hlam (by positivity : 0 ≤ condensationPolynomialGamma^4)]⟩
  refine ⟨hs,?_,hP,?_⟩
  · have h := integral_mono_ae hs (integrable_const (C*a^2)) (hb.mono (fun _ h => h.1))
    simpa only [integral_const,probReal_univ,one_smul] using h
  · have h := integral_mono_ae hP (integrable_const (C*a^2)) (hb.mono (fun _ h => h.2))
    simpa only [integral_const,probReal_univ,one_smul] using h

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- Source acyclic centered preparation: the same normalized original state
has energy within D alpha^-2 of the actual bottom and both centered moments.
All constants precede alpha, and no coarse lower bound is used. -/
theorem exists_centeredApproximateBottom_moments (lam : ℝ) (hlam : 0 ≤ lam) :
    ∃ C0 D A : ℝ, 0 < C0 ∧ 0 < D ∧ 1 ≤ A ∧
      ∀ (α : ℝ) (ha : 1 ≤ α), A ≤ α → ∃ U : FreeFormDomain,
        ‖U.val‖=1 ∧ (cutoff Sector ⌊C0*α^2⌋₊).compLp U.val=U.val ∧
        (fullSpacePhysicalForm α ha (show freeFormOperator.domain from U)
          (show freeFormOperator.domain from U)).re ≤ fullSpacePhysicalBottom α ha+D*α⁻¹^2 ∧
        (∫ c, jointConfigurationScoreSquared α c ∂jointConfigurationMeasure U.val) ≤ D*α⁻¹^2 ∧
        (∫ c : JointConfiguration, centeringDensityObservable lam condensationPolynomialGamma
          (scaledEmpiricalConfigurationMeasure α c.2) ∂jointConfigurationMeasure U.val) ≤ D*α⁻¹^2 := by
  obtain ⟨δ,a0,Cp,hδ,hδR,ha0,hCp,hpoly⟩ := exists_centeredTube_polynomial_bound lam hlam
  obtain ⟨C0,Ce,A0,hC0,hCe,hA0,hprep⟩ := exists_integratedCenterLocalization_radius δ hδ hδR
  let D := Ce+Cp+1
  let A := max A0 a0⁻¹
  have hD : 0 < D := by dsimp only [D]; positivity
  have hCeD : Ce ≤ D := by dsimp only [D]; linarith only [hCp]
  have hCpD : Cp ≤ D := by dsimp only [D]; linarith only [hCe]
  refine ⟨C0,D,A,hC0,hD,hA0.trans (le_max_left _ _),?_⟩
  intro α ha hlarge
  have hp : 0 < α := lt_of_lt_of_le zero_lt_one ha
  have hia : α⁻¹ ≤ a0 := inv_le_of_inv_le₀ ha0 ((le_max_right _ _).trans hlarge)
  have hi : 0 ≤ α⁻¹ := inv_nonneg.mpr hp.le
  obtain ⟨U,hU,hE,hwin,hsupport⟩ := hprep α ha ((le_max_left _ _).trans hlarge)
  have hδtube : δ ≤ collectiveCenterTubeRadius := by
    have h := collectiveCenterWorkingRadius_le_tube
    have hR := collectiveCenterWorkingRadius_pos
    linarith only [hδR,h,hR]
  have hbound : ∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν],
      boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν < δ →
      ‖collectiveCenter ν‖ ≤ α⁻¹ →
      ‖centerScoreMap ν 0‖^2 ≤ Cp*α⁻¹^2 ∧
      centeringDensityObservable lam condensationPolynomialGamma ν ≤ Cp*α⁻¹^2 := by
    intro ν hν hd hb
    exact hpoly ν α⁻¹ hi hia hd hb
  obtain ⟨_,hscore,_,hP⟩ := unshiftedCentered_polynomial_moments lam δ a0 Cp α α⁻¹
    hlam hδ hδtube hCp.le hi hia hbound U.val hU hsupport
  have hCpRate := mul_le_mul_of_nonneg_right hCpD (sq_nonneg α⁻¹)
  have hCeRate := mul_le_mul_of_nonneg_right hCeD (sq_nonneg α⁻¹)
  refine ⟨U,hU,cutoff_of_physicalSectorWindow (C0*α^2)
    (mul_nonneg hC0.le (sq_nonneg α)) U.val hwin,?_,hscore.trans hCpRate,hP.trans hCpRate⟩
  linarith only [hE,hCeRate]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- A single actual bounded-Borel kernel budget BEFORE all measures/states,
for all four literal source kernels. -/
theorem exists_centeringDensityKernel_bounds (lam γ : ℝ) :
    ∃ B : ℝ, 0 < B ∧
      (Measurable (centeringDensityKernelOne lam γ pekarFieldSquareValue) ∧
        ∀ Y, |centeringDensityKernelOne lam γ pekarFieldSquareValue Y| ≤ B) ∧
      (Measurable (centeringDensityKernelTwo lam γ pekarTranslationScore pekarFieldSquareValue) ∧
        ∀ Y, |centeringDensityKernelTwo lam γ pekarTranslationScore pekarFieldSquareValue Y| ≤ B) ∧
      (Measurable (centeringDensityKernelThree lam pekarFieldSquareValue) ∧
        ∀ Y, |centeringDensityKernelThree lam pekarFieldSquareValue Y| ≤ B) ∧
      (Measurable (centeringDensityKernelFour lam pekarFieldSquareValue) ∧
        ∀ Y, |centeringDensityKernelFour lam pekarFieldSquareValue Y| ≤ B) := by
  obtain ⟨S, A, hS, hA, hbS, hbA⟩ := exists_centeringDensity_scalar_bounds
  have hm : Measurable pekarFieldSquareValue := by
    exact pekarFieldConvolutionRepresentative_contDiff.continuous.measurable.pow_const 2
  have hp (k : ℕ) : Measurable (densityPowerKernel k pekarFieldSquareValue) :=
    densityProductKernel_measurable _ (fun _ => hm)
  have hs (k : ℕ) (c : ℝ) (Y : Coordinates k) :
      |c * densityPowerKernel k pekarFieldSquareValue Y| ≤ |c| * A ^ k := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (densityProductKernel_bound _ A hA (fun _ => hbA) Y) (abs_nonneg c)
  let U1 := |centeringDensityCoefficientOne lam γ| * A ^ 1
  let U2 := 3 * S ^ 2 + |centeringDensityCoefficientTwo lam γ| * A ^ 2
  let U3 := |centeringDensityCoefficientThree lam| * A ^ 3
  let U4 := |lam| * A ^ 4
  have h1 : 0 ≤ U1 := by dsimp only [U1]; positivity
  have h2 : 0 ≤ U2 := by dsimp only [U2]; positivity
  have h3 : 0 ≤ U3 := by dsimp only [U3]; positivity
  have h4 : 0 ≤ U4 := by dsimp only [U4]; positivity
  let B := 1 + U1 + U2 + U3 + U4
  have hB : 0 < B := by dsimp only [B]; linarith
  have hu1 : U1 ≤ B := by dsimp only [B]; linarith
  have hu2 : U2 ≤ B := by dsimp only [B]; linarith
  have hu3 : U3 ≤ B := by dsimp only [B]; linarith
  have hu4 : U4 ≤ B := by dsimp only [B]; linarith
  refine ⟨B, hB, ⟨measurable_const.mul (hp 1), ?_⟩,
    ⟨centeringDensityKernelTwo_measurable lam γ _ _
      (fun j => (pekarTranslationScore_contDiff j).continuous.measurable) hm, ?_⟩,
    ⟨measurable_const.mul (hp 3), ?_⟩, ⟨measurable_const.mul (hp 4), ?_⟩⟩
  · intro Y
    exact (hs 1 (centeringDensityCoefficientOne lam γ) Y).trans hu1
  · intro Y
    exact (centeringDensityKernelTwo_bound lam γ _ _ S A hS hA hbS hbA Y).trans hu2
  · intro Y
    exact (hs 3 (centeringDensityCoefficientThree lam) Y).trans hu3
  · intro Y
    exact (hs 4 lam Y).trans hu4

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem integrable_const_add_four {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (c : ℝ) (f1 f2 f3 f4 : X → ℝ) (h1 : Integrable f1 μ) (h2 : Integrable f2 μ)
    (h3 : Integrable f3 μ) (h4 : Integrable f4 μ) :
    Integrable (fun x => c + f1 x + f2 x + f3 x + f4 x) μ ∧
      (∫ x, c + f1 x + f2 x + f3 x + f4 x ∂μ) =
        c + (∫ x, f1 x ∂μ) + (∫ x, f2 x ∂μ) + (∫ x, f3 x ∂μ) + (∫ x, f4 x ∂μ) := by
  have h0 : Integrable (fun _ : X => c) μ := integrable_const c
  refine ⟨(((h0.add h1).add h2).add h3).add h4, ?_⟩
  have he1 : (∫ x, c + f1 x ∂μ) = c + ∫ x, f1 x ∂μ := by
    calc
      _ = (∫ _x : X, c ∂μ) + ∫ x, f1 x ∂μ := integral_add h0 h1
      _ = _ := by simp only [integral_const, probReal_univ, one_smul]
  have he2 : (∫ x, c + f1 x + f2 x ∂μ) = c + (∫ x, f1 x ∂μ) + ∫ x, f2 x ∂μ :=
    (integral_add (h0.add h1) h2).trans (congrArg (fun t : ℝ => t + ∫ x, f2 x ∂μ) he1)
  have he3 : (∫ x, c + f1 x + f2 x + f3 x ∂μ) =
      c + (∫ x, f1 x ∂μ) + (∫ x, f2 x ∂μ) + ∫ x, f3 x ∂μ :=
    (integral_add ((h0.add h1).add h2) h3).trans (congrArg (fun t : ℝ => t + ∫ x, f3 x ∂μ) he2)
  exact (integral_add (((h0.add h1).add h2).add h3) h4).trans
    (congrArg (fun t : ℝ => t + ∫ x, f4 x ∂μ) he3)

theorem centering_four_moment_error (c a1 a2 a3 a4 b1 b2 b3 b4 E : ℝ)
    (h1 : |a1 - b1| ≤ E) (h2 : |a2 - b2| ≤ E) (h3 : |a3 - b3| ≤ E) (h4 : |a4 - b4| ≤ E) :
    |(c + a1 + a2 + a3 + a4) - (c + b1 + b2 + b3 + b4)| ≤ 4 * E := by
  have he : (c + a1 + a2 + a3 + a4) - (c + b1 + b2 + b3 + b4) =
      ((a1 - b1) + (a2 - b2) + (a3 - b3)) + (a4 - b4) := by ring
  rw [he]
  have ht := abs_add_le ((a1 - b1) + (a2 - b2) + (a3 - b3)) (a4 - b4)
  have ht' := abs_add_le ((a1 - b1) + (a2 - b2)) (a3 - b3)
  have ht'' := abs_add_le (a1 - b1) (a2 - b2)
  linarith

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- Native physical multiplier expectation becomes the original Born-law
moment, on the same actual cutoff. This generic opaque adapter keeps the
state/form implementation out of the four-kernel assembly's kernel checks. -/
theorem unshiftedBornMomentTransfer (α A : ℝ) (k N : ℕ) (F : Coordinates k → ℝ)
    (hF : Measurable F) (hA : 0 ≤ A) (hb : ∀ z, |F z| ≤ A)
    (u : ElectronPhononSpace) (hcut : (cutoff Sector N).compLp u = u)
    (μ : Measure Spatial.EuclideanSpace3) (E : ℝ)
    (h : Integrable (fun q => fieldDensityPolynomial F (StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField)) μ ∧
      |(inner ℂ u ((empiricalPolynomialCutoffAction α A k N F hF hA hb).compLpL 2 volume u)).re -
        (∫ q, fieldDensityPolynomial F (StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField) ∂μ)| ≤ E) :
    Integrable (fun cfg : JointConfiguration => densityPolynomialObservable F
      (scaledEmpiricalConfigurationMeasure α cfg.2)) (jointConfigurationMeasure u) ∧
    Integrable (fun q => fieldDensityPolynomial F (StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField)) μ ∧
    |(∫ cfg : JointConfiguration, densityPolynomialObservable F
        (scaledEmpiricalConfigurationMeasure α cfg.2) ∂jointConfigurationMeasure u) -
      (∫ q, fieldDensityPolynomial F (StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField) ∂μ)| ≤ E := by
  have he := jointConfiguration_empirical_expectation α A k N F hF hA hb u hcut
  have hi : (inner ℂ u ((empiricalPolynomialCutoffAction α A k N F hF hA hb).compLpL 2 volume u)).re =
      ∫ cfg : JointConfiguration, densityPolynomialObservable F
        (scaledEmpiricalConfigurationMeasure α cfg.2) ∂jointConfigurationMeasure u := he.2
  have hr := h.2
  rw [hi] at hr
  exact ⟨he.1, h.1, hr⟩

end Spatial.Analysis

end
end
