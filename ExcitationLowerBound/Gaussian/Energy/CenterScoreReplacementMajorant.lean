import Mathlib.Algebra.Order.Chebyshev
import ExcitationLowerBound.Center.Geometry.CenterFixedPointMap
import ExcitationLowerBound.Center.Measure.JointConfigurationIntegrals
import ExcitationLowerBound.Gaussian.Energy.CenterLiftGaussianOverlap
import ExcitationLowerBound.Gaussian.Energy.GaussianLiftDisplacedControl
import ExcitationLowerBound.Gaussian.Energy.JointConfigurationResponse
import ExcitationLowerBound.Gaussian.Kernel.GaussianAveraging
import ExcitationLowerBound.Ground.Displacement.NumberProfileMultiplier
import StrongCoupling.Analysis.Sobolev.Derivatives
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Hessian.Covariance
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.SmoothTestDensity

/-!
# Center Score Replacement Majorant
-/

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis

theorem spatialOperator_norm_sq_le_entries
    (A : Spatial.EuclideanSpace3 →L[ℝ] Spatial.EuclideanSpace3) :
    ‖A‖^2 ≤ 9*∑ j : Fin 3, ∑ i : Fin 3, |A (momentumAxis j) i|^2 := by
  have h1 := pow_le_pow_left₀ (norm_nonneg A) (spatialOperator_norm_le_sum_entries A) 2
  have h2 : (∑ j : Fin 3, ∑ i : Fin 3, |A (momentumAxis j) i|)^2 ≤
      3*∑ j : Fin 3, (∑ i : Fin 3, |A (momentumAxis j) i|)^2 := by
    simpa only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : Fin 3 => ∑ i : Fin 3, |A (momentumAxis j) i|))
  have h3 (j : Fin 3) : (∑ i : Fin 3, |A (momentumAxis j) i|)^2 ≤
      3*∑ i : Fin 3, |A (momentumAxis j) i|^2 := by
    simpa only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin 3 => |A (momentumAxis j) i|))
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) => h3 j)
  rw [← Finset.mul_sum] at hsum
  nlinarith only [h1,h2,hsum]

/-- Finite coordinate variances control the original three-dimensional
operator norm, including its integrability. -/
theorem integral_spatialOperator_norm_sq_le {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (A : X → Spatial.EuclideanSpace3 →L[ℝ] Spatial.EuclideanSpace3)
    (hA : Measurable A) (K : ℝ)
    (hentries : ∀ i j : Fin 3,
      Integrable (fun x => |A x (momentumAxis j) i|^2) μ ∧
        (∫ x, |A x (momentumAxis j) i|^2 ∂μ) ≤ K) :
    Integrable (fun x => ‖A x‖^2) μ ∧ (∫ x, ‖A x‖^2 ∂μ) ≤ 81*K := by
  have hi (j : Fin 3) : Integrable (fun x => ∑ i : Fin 3, |A x (momentumAxis j) i|^2) μ :=
    integrable_finsetSum _ (fun i _ => (hentries i j).1)
  have hs : Integrable (fun x => ∑ j : Fin 3, ∑ i : Fin 3, |A x (momentumAxis j) i|^2) μ :=
    integrable_finsetSum _ (fun j _ => hi j)
  have hN : Integrable (fun x => ‖A x‖^2) μ := by
    apply (hs.const_mul 9).mono' (hA.norm.pow_const 2).aestronglyMeasurable
    exact ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖A x‖)] using spatialOperator_norm_sq_le_entries (A x))
  refine ⟨hN,?_⟩
  calc
    _ ≤ ∫ x, 9*(∑ j : Fin 3, ∑ i : Fin 3, |A x (momentumAxis j) i|^2) ∂μ :=
      integral_mono_ae hN (hs.const_mul 9) (ae_of_all _ (fun x => spatialOperator_norm_sq_le_entries (A x)))
    _ = 9*(∑ j : Fin 3, ∑ i : Fin 3, ∫ x, |A x (momentumAxis j) i|^2 ∂μ) := by
      rw [integral_const_mul,integral_finsetSum _ (fun j _ => hi j)]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      exact integral_finsetSum _ (fun i _ => (hentries i j).1)
    _ ≤ 9*(∑ j : Fin 3, ∑ i : Fin 3, K) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro j _
      exact Finset.sum_le_sum (fun i _ => (hentries i j).2)
    _ = 81*K := by simp; ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- The calibrated derivatives in the existing density variance estimate
control the uncentered original response operator in mean square. -/
theorem exists_response_densityVariance_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (C α : ℝ) (Ψ : FreeFormDomain),
      DensityObservableVarianceConclusion C α Ψ →
      Integrable (fun c => ‖jointConfigurationResponse α c-ContinuousLinearMap.id ℝ Spatial.EuclideanSpace3‖^2)
        (jointConfigurationMeasure Ψ.val) ∧
      (∫ c, ‖jointConfigurationResponse α c-ContinuousLinearMap.id ℝ Spatial.EuclideanSpace3‖^2
        ∂jointConfigurationMeasure Ψ.val) ≤ K*C*densityObservableRate α := by
  obtain ⟨S,hS,hbound⟩ := exists_jointConfigurationResponse_entry_bound
  refine ⟨81*S^2,by positivity,?_⟩
  intro C α Ψ hvar
  let A := fun c => jointConfigurationResponse α c-ContinuousLinearMap.id ℝ Spatial.EuclideanSpace3
  have hA : Measurable A := (measurable_jointConfigurationResponse α).sub measurable_const
  have hentries (i j : Fin 3) :
      Integrable (fun c => |A c (momentumAxis j) i|^2) (jointConfigurationMeasure Ψ.val) ∧
      (∫ c, |A c (momentumAxis j) i|^2 ∂jointConfigurationMeasure Ψ.val) ≤ S^2*C*densityObservableRate α := by
    have hg : Measurable (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] (pekarTranslationScore i)) :=
      (coordinateWordDerivative_contDiff_infty _ (pekarTranslationScore_contDiff i) [j]).continuous.measurable
    have hv := hvar _ hg S hS (hbound i j)
    have he : (fun c => |A c (momentumAxis j) i|^2) =
        fun c : JointConfiguration => |(∫ y, StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] (pekarTranslationScore i) y
          ∂scaledEmpiricalConfigurationMeasure α c.2)-
          (∫ y, StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] (pekarTranslationScore i) y ∂fieldDensityMeasure StrongCoupling.Pekar.centeredField)|^2 := by
      funext c
      let : IsFiniteMeasure (scaledEmpiricalConfigurationMeasure α c.2) := by
        unfold scaledEmpiricalConfigurationMeasure
        infer_instance
      change |centerResponseOperator (scaledEmpiricalConfigurationMeasure α c.2) 0 (momentumAxis j) i-
        momentumAxis j i|^2 = _
      rw [centerResponseOperator_entry,integral_pekarTranslationScore_first_reference]
      simp only [sub_zero,momentumAxis,EuclideanSpace.single,PiLp.single_apply]
    rw [he]
    exact hv
  have h := integral_spatialOperator_norm_sq_le (jointConfigurationMeasure Ψ.val) A hA
    (S^2*C*densityObservableRate α) hentries
  refine ⟨h.1,?_⟩
  exact h.2.trans_eq (by ring)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Spatial.Analysis
open Spatial.Bosons

def jointConfigurationCenterSquared (α : ℝ) (c : JointConfiguration) : ℝ :=
  ‖collectiveCenter (scaledEmpiricalConfigurationMeasure α c.2)‖^2

theorem measurable_jointConfigurationCenterSquared (α : ℝ) :
    Measurable (jointConfigurationCenterSquared α) := by
  apply jointConfiguration_measurable
  intro n
  exact (measurable_canonicalEmpiricalCenter α n).norm.pow_const 2

/-- The Gaussian center moment on the actual original configuration Born law. -/
theorem centerGaussianLiftBorn_center_moment (s : ℝ) (hs : 0 < s) (α δ : ℝ)
    (hδ : δ ≤ centerLiftTubeRadius) (u : centerTubeFockSpace α δ) :
    Integrable (jointConfigurationCenterSquared α)
      (jointConfigurationMeasure (centerGaussianLift s hs α δ u)) ∧
    (∫ c, jointConfigurationCenterSquared α c
      ∂jointConfigurationMeasure (centerGaussianLift s hs α δ u)) = (3*s/2)*‖u.val‖^2 := by
  have hpos (c : JointConfiguration) : 0 ≤ jointConfigurationCenterSquared α c := sq_nonneg _
  have hm := measurable_jointConfigurationCenterSquared α
  have he : (∫⁻ c, ENNReal.ofReal (jointConfigurationCenterSquared α c)
      ∂jointConfigurationMeasure (centerGaussianLift s hs α δ u)) =
      ENNReal.ofReal ((3*s/2)*‖u.val‖^2) := by
    rw [jointConfigurationMeasure_lintegral_joint _ _ hm.ennreal_ofReal]
    calc
      _ = ∑' n, ∫⁻ p : Spatial.EuclideanSpace3 × Coordinates n,
          ENNReal.ofReal (centerGaussianLiftCenterMomentDensity s hs α δ u n p)
            ∂(volume.prod (sectorMeasure n)) := by
        apply tsum_congr
        intro n
        apply lintegral_congr
        intro p
        dsimp only [jointConfigurationCenterSquared,centerGaussianLiftCenterMomentDensity,
          scaledEmpiricalConfigurationMeasure]
        rw [ENNReal.ofReal_mul (sq_nonneg _)]
      _ = _ := centerGaussianLift_center_moment_lintegral s hs α δ hδ u
  have hi : Integrable (jointConfigurationCenterSquared α)
      (jointConfigurationMeasure (centerGaussianLift s hs α δ u)) := by
    refine ⟨hm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hpos _)]
    rw [he]
    exact ENNReal.ofReal_lt_top
  refine ⟨hi,?_⟩
  have hreal := congrArg ENNReal.toReal
    ((ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hpos)).trans he)
  have hn : 0 ≤ (3*s/2)*‖u.val‖^2 := by positivity
  simpa only [ENNReal.toReal_ofReal (integral_nonneg hpos),
    ENNReal.toReal_ofReal hn] using hreal

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- The original lifted response differs from its uncentered derivative
integral by a uniform O(alpha^-2) mean-square error. -/
theorem exists_gaussianLift_responseCenterDifference :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ (α δ : ℝ) (ha : 1 ≤ α), δ ≤ centerLiftTubeRadius →
      ∀ u : centerTubeFockSpace α δ, ‖u.val‖=1 →
      Integrable (fun c => ‖jointConfigurationCenteredResponse α c-jointConfigurationResponse α c‖^2)
        (jointConfigurationMeasure (centerGaussianLiftAlpha α (lt_of_lt_of_le zero_lt_one ha) δ u)) ∧
      (∫ c, ‖jointConfigurationCenteredResponse α c-jointConfigurationResponse α c‖^2
        ∂jointConfigurationMeasure (centerGaussianLiftAlpha α (lt_of_lt_of_le zero_lt_one ha) δ u)) ≤ T*α⁻¹^2 := by
  obtain ⟨K,hK,hbound⟩ := centerResponseOperator_parameter_constant
  let M : ℝ := ‖StrongCoupling.Pekar.centeredField‖^2+centerLiftTubeRadius
  have hM : 0 ≤ M := add_nonneg (sq_nonneg _) centerLiftTubeRadius_pos.le
  let T : ℝ := (K*M)^2*(3*(2*StrongCoupling.Pekar.fieldTranslationGramConstant)⁻¹/2)
  have hT : 0 ≤ T := by
    have hG := StrongCoupling.Pekar.fieldTranslationGramConstant_pos
    dsimp only [T]
    positivity
  refine ⟨T,hT,?_⟩
  intro α δ ha hδ u hunit
  have hα : 0 < α := lt_of_lt_of_le zero_lt_one ha
  let U := centerGaussianLiftAlpha α hα δ u
  let μ := jointConfigurationMeasure U
  have hcenter := centerGaussianLiftBorn_center_moment (centerLiftWidthSquared α)
    (centerLiftWidthSquared_pos α hα) α δ hδ u
  have hcut := jointConfigurationMeasure_ae_cutoff U ⌊M*α^2⌋₊
    (centerGaussianLiftAlpha_fixed_cutoff α δ hα hδ u)
  have hmass : ∀ᵐ c ∂μ, (scaledEmpiricalConfigurationMeasure α c.2).real Set.univ ≤ M := by
    filter_upwards [hcut] with c hc
    have hn : (c.1:ℝ) ≤ M*α^2 :=
      (Nat.cast_le.mpr hc).trans (Nat.floor_le (mul_nonneg hM (sq_nonneg _)))
    rw [scaledEmpiricalConfigurationMeasure_mass]
    calc
      _ ≤ (M*α^2)*(α^2)⁻¹ := mul_le_mul_of_nonneg_right hn (inv_nonneg.mpr (sq_nonneg _))
      _ = M := by rw [mul_assoc,mul_inv_cancel₀ (ne_of_gt (sq_pos_of_pos hα)),mul_one]
  have hAE : ∀ᵐ c ∂μ,
      ‖jointConfigurationCenteredResponse α c-jointConfigurationResponse α c‖^2 ≤
        (K*M)^2*jointConfigurationCenterSquared α c := by
    filter_upwards [hmass] with c hc
    let : IsFiniteMeasure (scaledEmpiricalConfigurationMeasure α c.2) := by
      unfold scaledEmpiricalConfigurationMeasure
      infer_instance
    have hb := hbound (scaledEmpiricalConfigurationMeasure α c.2)
      (collectiveCenter (scaledEmpiricalConfigurationMeasure α c.2)) 0
    rw [dist_zero_right] at hb
    have hb' : ‖jointConfigurationCenteredResponse α c-jointConfigurationResponse α c‖ ≤
        K*M*‖collectiveCenter (scaledEmpiricalConfigurationMeasure α c.2)‖ := by
      rw [jointConfigurationCenteredResponse_eq]
      exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hK) (norm_nonneg _))
    exact (pow_le_pow_left₀ (norm_nonneg _) hb' 2).trans_eq (by
      dsimp only [jointConfigurationCenterSquared]
      ring)
  have hm := ((measurable_jointConfigurationCenteredResponse α).sub
    (measurable_jointConfigurationResponse α)).norm.pow_const 2
  have hi : Integrable (fun c => ‖jointConfigurationCenteredResponse α c-jointConfigurationResponse α c‖^2) μ := by
    apply (hcenter.1.const_mul ((K*M)^2)).mono' hm.aestronglyMeasurable
    filter_upwards [hAE] with c hc
    simpa only [Real.norm_eq_abs,Pi.sub_apply,abs_of_nonneg (sq_nonneg ‖jointConfigurationCenteredResponse α c-jointConfigurationResponse α c‖)] using hc
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ c, (K*M)^2*jointConfigurationCenterSquared α c ∂μ :=
      integral_mono_ae hi (hcenter.1.const_mul _) hAE
    _ = (K*M)^2*((3*centerLiftWidthSquared α/2)*‖u.val‖^2) := by
      rw [integral_const_mul]
      exact congrArg (fun r : ℝ => (K*M)^2*r) hcenter.2
    _ = T*α⁻¹^2 := by
      rw [hunit,one_pow,mul_one,centerLiftWidthSquared_factor]
      dsimp only [T]
      ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

def jointConfigurationResponseDeviation (α : ℝ) (c : JointConfiguration) : ℝ :=
  ‖jointConfigurationCenteredResponse α c-ContinuousLinearMap.id ℝ Spatial.EuclideanSpace3‖^2

theorem measurable_jointConfigurationResponseDeviation (α : ℝ) :
    Measurable (jointConfigurationResponseDeviation α) :=
  ((measurable_jointConfigurationCenteredResponse α).sub measurable_const).norm.pow_const 2

/-- Mean-square control of the source A on the original lifted Born law. -/
theorem exists_gaussianLift_centeredResponse_variance {J : Type*}
    (B : HilbertBasis J ℂ OneBoson) (D₀ : ℝ) :
    ∃ ε A C : ℝ, 0 < ε ∧ ε ≤ centerLiftTubeRadius ∧ 1 ≤ A ∧ 0 < C ∧
      ∀ (α δ : ℝ) (ha : 1 ≤ α), A ≤ α → (hδ : δ ≤ centerLiftTubeRadius) → δ ≤ ε →
      ∀ (u : centerTubeFockSpace α δ) (hu : u.val ∈ (jointMomentumNumber B).domain),
      ‖u.val‖=1 →
      (zeroMomentumPhysicalForm B α ha ⟨u.val,hu⟩ ⟨u.val,hu⟩).re ≤ StrongCoupling.Pekar.massEnergy 1+D₀*α⁻¹^2 →
      Integrable (jointConfigurationResponseDeviation α)
        (jointConfigurationMeasure (centerGaussianLiftAlpha α (lt_of_lt_of_le zero_lt_one ha) δ u)) ∧
      (∫ c, jointConfigurationResponseDeviation α c
        ∂jointConfigurationMeasure (centerGaussianLiftAlpha α (lt_of_lt_of_le zero_lt_one ha) δ u)) ≤ C*densityObservableRate α := by
  obtain ⟨ε,A,V,hε,hεtube,hA,hV,hvariance⟩ := exists_gaussianLift_densityVariance B D₀
  obtain ⟨K,hK,hraw⟩ := exists_response_densityVariance_bound
  obtain ⟨T,hT,hdifference⟩ := exists_gaussianLift_responseCenterDifference
  let C : ℝ := 2*T+2*K*V+1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨ε,A,C,hε,hεtube,hA,hC,?_⟩
  intro α δ ha hα hδ hδε u hu hunit henergy
  let μ := jointConfigurationMeasure (centerGaussianLiftAlpha α (lt_of_lt_of_le zero_lt_one ha) δ u)
  let X := fun c => ‖jointConfigurationCenteredResponse α c-jointConfigurationResponse α c‖^2
  let Y := fun c => ‖jointConfigurationResponse α c-ContinuousLinearMap.id ℝ Spatial.EuclideanSpace3‖^2
  have hX := hdifference α δ ha hδ u hunit
  have hY := hraw V α (gaussianLiftFormInput B α δ (lt_of_lt_of_le zero_lt_one ha) hδ u hu)
    (hvariance α δ ha hα hδ hδε u hu hunit henergy)
  change Integrable X μ ∧ (∫ c, X c ∂μ) ≤ T*α⁻¹^2 at hX
  change Integrable Y μ ∧ (∫ c, Y c ∂μ) ≤ K*V*densityObservableRate α at hY
  have hpoint (c : JointConfiguration) : jointConfigurationResponseDeviation α c ≤ 2*X c+2*Y c := by
    have he : jointConfigurationCenteredResponse α c-ContinuousLinearMap.id ℝ Spatial.EuclideanSpace3 =
        (jointConfigurationCenteredResponse α c-jointConfigurationResponse α c)+
        (jointConfigurationResponse α c-ContinuousLinearMap.id ℝ Spatial.EuclideanSpace3) := by abel
    have hn := norm_add_le (jointConfigurationCenteredResponse α c-jointConfigurationResponse α c)
      (jointConfigurationResponse α c-ContinuousLinearMap.id ℝ Spatial.EuclideanSpace3)
    rw [← he] at hn
    have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
    have hsq := sq_nonneg (‖jointConfigurationCenteredResponse α c-jointConfigurationResponse α c‖-
      ‖jointConfigurationResponse α c-ContinuousLinearMap.id ℝ Spatial.EuclideanSpace3‖)
    dsimp only [jointConfigurationResponseDeviation,X,Y]
    nlinarith only [hs,hsq]
  have hmajor : Integrable (fun c => 2*X c+2*Y c) μ := (hX.1.const_mul 2).add (hY.1.const_mul 2)
  have hi : Integrable (jointConfigurationResponseDeviation α) μ := by
    apply hmajor.mono' (measurable_jointConfigurationResponseDeviation α).aestronglyMeasurable
    filter_upwards [] with c
    have hn : 0 ≤ jointConfigurationResponseDeviation α c := sq_nonneg _
    simpa only [Real.norm_eq_abs,abs_of_nonneg hn] using hpoint c
  refine ⟨hi,?_⟩
  have hupper := integral_mono_ae hi hmajor (ae_of_all _ hpoint)
  rw [integral_add (hX.1.const_mul 2) (hY.1.const_mul 2),integral_const_mul,integral_const_mul] at hupper
  have hrate := mul_le_mul_of_nonneg_left (inv_sq_le_densityObservableRate α ha) hT
  have hr : 0 ≤ densityObservableRate α := Real.rpow_nonneg (by linarith) _
  dsimp only [C]
  nlinarith only [hupper,hX.2,hY.2,hrate,hr]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Bounded output majorant obtained from BOTH source replacement bounds.
Its L2 norm is controlled by the original response and center moments. -/
def centerScoreReplacementMajorant (α : ℝ) (n : ℕ) (Y : Coordinates n) : ℝ :=
  min (‖jointConfigurationCenteredResponse α ⟨n,Y⟩-ContinuousLinearMap.id ℝ Spatial.EuclideanSpace3‖+
    ‖collectiveCenter (scaledEmpiricalConfigurationMeasure α Y)‖) 1

theorem centerScoreReplacementMajorant_nonneg (α : ℝ) (n : ℕ) (Y : Coordinates n) :
    0 ≤ centerScoreReplacementMajorant α n Y :=
  le_min (add_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one

theorem centerScoreReplacementMajorant_bound (α : ℝ) (n : ℕ) (Y : Coordinates n) :
    |centerScoreReplacementMajorant α n Y| ≤ 1 := by
  rw [abs_of_nonneg (centerScoreReplacementMajorant_nonneg α n Y)]
  exact min_le_right _ _

theorem centerScoreReplacementMajorant_measurable (α : ℝ) (n : ℕ) :
    Measurable (centerScoreReplacementMajorant α n) := by
  have hA : Measurable (fun Y : Coordinates n => jointConfigurationCenteredResponse α ⟨n,Y⟩-
      ContinuousLinearMap.id ℝ Spatial.EuclideanSpace3) :=
    ((measurable_jointConfigurationCenteredResponse α).comp
      (jointConfiguration_sigmaMk_measurable n)).sub measurable_const
  exact (hA.norm.add (measurable_canonicalEmpiricalCenter α n).norm).min measurable_const

theorem centerScoreReplacementMajorant_permutation (α : ℝ) (n : ℕ)
    (τ : Equiv.Perm (Fin n)) (Y : Coordinates n) :
    centerScoreReplacementMajorant α n (fun i => Y (τ i))=centerScoreReplacementMajorant α n Y := by
  unfold centerScoreReplacementMajorant
  rw [jointConfigurationCenteredResponse_eq,jointConfigurationCenteredResponse_eq]
  simp only [scaledEmpiricalConfigurationMeasure]
  have hperm : empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) (fun i => Y (τ i)) =
      empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) Y :=
    empiricalConfigurationMeasure_permutation _ Y τ
  rw [hperm]

theorem centerScoreReplacementMajorant_square_bound (α : ℝ) (c : JointConfiguration) :
    centerScoreReplacementMajorant α c.1 c.2^2 ≤
      2*jointConfigurationResponseDeviation α c+2*jointConfigurationCenterSquared α c := by
  have hn := centerScoreReplacementMajorant_nonneg α c.1 c.2
  have hb : centerScoreReplacementMajorant α c.1 c.2 ≤
      ‖jointConfigurationCenteredResponse α c-ContinuousLinearMap.id ℝ Spatial.EuclideanSpace3‖+
      ‖collectiveCenter (scaledEmpiricalConfigurationMeasure α c.2)‖ := min_le_left _ _
  have hs := sq_nonneg (‖jointConfigurationCenteredResponse α c-ContinuousLinearMap.id ℝ Spatial.EuclideanSpace3‖-
    ‖collectiveCenter (scaledEmpiricalConfigurationMeasure α c.2)‖)
  dsimp only [jointConfigurationResponseDeviation,jointConfigurationCenterSquared]
  nlinarith only [hn,hb,hs]

theorem exists_centerScoreWeight_majorantReplacement :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (n : ℕ) (Y : Coordinates n),
      Y ∈ empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) (collectiveCenterWorkingRadius/4) →
      ∀ y : Spatial.EuclideanSpace3,
        |centerScoreWeight n α collectiveCenterWorkingRadius (Y,y)-pekarScoreSquare y| ≤
          C*centerScoreReplacementMajorant α n Y := by
  obtain ⟨C,hC,hbound⟩ := exists_centerScoreWeight_replacement
  refine ⟨C,hC,?_⟩
  intro α n Y hY y
  have h := hbound α n Y hY y
  have he : collectiveCenterResponse (scaledEmpiricalConfigurationMeasure α Y)-1 =
      jointConfigurationCenteredResponse α ⟨n,Y⟩-ContinuousLinearMap.id ℝ Spatial.EuclideanSpace3 := by
    rw [jointConfigurationCenteredResponse_eq]
    rfl
  rw [he] at h
  unfold centerScoreReplacementMajorant
  by_cases hsum : ‖jointConfigurationCenteredResponse α ⟨n,Y⟩-ContinuousLinearMap.id ℝ Spatial.EuclideanSpace3‖+
      ‖collectiveCenter (scaledEmpiricalConfigurationMeasure α Y)‖ ≤ 1
  · rw [min_eq_left hsum]
    exact h.1
  · rw [min_eq_right (le_of_not_ge hsum),mul_one]
    exact h.2

end Spatial.Analysis

end
end
