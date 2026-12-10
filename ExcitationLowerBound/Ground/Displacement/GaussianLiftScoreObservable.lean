import ExcitationLowerBound.Center.Measure.CenteredEmpiricalMeasure
import ExcitationLowerBound.Center.Partition.EmpiricalCenterWorkingIncrement
import ExcitationLowerBound.Ground.Displacement.CenteredScoreGaussianAlphaError
import ExcitationLowerBound.Ground.Displacement.RealGaussianMomentRatios
import ExcitationLowerBound.Tube.Partition.FiberDensityPartitionCutoff
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.SmoothTestDensity

/-!
# Gaussian Lift Score Observable
-/

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis
open Spatial.Bosons

def centeredEmpiricalGaussianScoreIntegral {n : ℕ} (α s : ℝ) (Y : Coordinates n) : ℝ :=
  ∫ q : Spatial.EuclideanSpace3,
    ‖centerScoreMap (translatedProbabilityMeasure q (centeredEmpiricalConfigurationMeasure α Y)) 0‖^2*
      centerLiftGaussian s q^2

def centeredEmpiricalGaussianScoreError {n : ℕ} (α : ℝ) (Y : Coordinates n) : ℝ :=
  centeredEmpiricalGaussianScoreIntegral α (centerLiftWidthSquared α) Y-
    (centerLiftWidthSquared α/2)*LinearMap.trace ℝ Spatial.EuclideanSpace3
      ((centerResponseOperator (centeredEmpiricalConfigurationMeasure α Y) 0).adjoint.comp
        (centerResponseOperator (centeredEmpiricalConfigurationMeasure α Y) 0)).toLinearMap

theorem measurable_centeredEmpirical_translated_score (α : ℝ) (n : ℕ) :
    Measurable (fun p : Coordinates n × Spatial.EuclideanSpace3 =>
      centerScoreMap (translatedProbabilityMeasure p.2 (centeredEmpiricalConfigurationMeasure α p.1)) 0) := by
  let c := Real.toNNReal ((α^2)⁻¹)
  let B : Coordinates n → Spatial.EuclideanSpace3 := fun Y =>
    collectiveCenter (scaledEmpiricalConfigurationMeasure α Y)
  have hB : Measurable B := measurable_canonicalEmpiricalCenter α n
  have hs : Measurable (fun p : Coordinates n × Spatial.EuclideanSpace3 =>
      ∑ i : Fin n, pekarTranslationScoreVector (p.1 i-(B p.1-p.2))) := by
    apply Finset.measurable_sum
    intro i _
    exact pekarTranslationScoreVector_contDiff.continuous.measurable.comp
      (((measurable_pi_apply i).comp measurable_fst).sub ((hB.comp measurable_fst).sub measurable_snd))
  have he : (fun p : Coordinates n × Spatial.EuclideanSpace3 =>
      centerScoreMap (translatedProbabilityMeasure p.2 (centeredEmpiricalConfigurationMeasure α p.1)) 0) =
      (fun p => (c:ℝ) • ∑ i : Fin n, pekarTranslationScoreVector (p.1 i-(B p.1-p.2))) := by
    funext p
    exact (centeredEmpiricalConfigurationMeasure_translated_score α p.1 p.2).trans
      (centerScoreMap_empirical c p.1 (B p.1-p.2))
  rw [he]
  convert hs.const_smul (c:ℝ) using 1

theorem measurable_centeredEmpiricalGaussianScoreIntegral (α s : ℝ) (n : ℕ) :
    Measurable (centeredEmpiricalGaussianScoreIntegral (n := n) α s) := by
  have hm : Measurable (fun p : Coordinates n × Spatial.EuclideanSpace3 =>
      ‖centerScoreMap (translatedProbabilityMeasure p.2 (centeredEmpiricalConfigurationMeasure α p.1)) 0‖^2*
        centerLiftGaussian s p.2^2) :=
    ((measurable_centeredEmpirical_translated_score α n).norm.pow_const 2).mul
      (((centerLiftGaussian_contDiff s).continuous.measurable.comp measurable_snd).pow_const 2)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Spatial.EuclideanSpace3))).measurable

theorem measurable_centeredEmpirical_response (α : ℝ) (n : ℕ) :
    Measurable (fun Y : Coordinates n => centerResponseOperator (centeredEmpiricalConfigurationMeasure α Y) 0) := by
  let c := Real.toNNReal ((α^2)⁻¹)
  have he : (fun Y : Coordinates n => centerResponseOperator (centeredEmpiricalConfigurationMeasure α Y) 0) =
      empiricalCenterResponseRaw n c collectiveCenterTubeRadius := by
    funext Y
    rw [centeredEmpiricalConfigurationMeasure_response]
    unfold empiricalCenterResponseRaw
    rw [empiricalCollectiveCenter_full_tube_eq]
    rfl
  rw [he]
  exact measurable_empiricalCenterResponseRaw n c collectiveCenterTubeRadius
    collectiveCenter_choice_spec.2.2.1 (le_refl _)

theorem measurable_centeredEmpiricalGaussianScoreError (α : ℝ) (n : ℕ) :
    Measurable (centeredEmpiricalGaussianScoreError (n := n) α) := by
  have hTr : Measurable (fun Y : Coordinates n =>
      LinearMap.trace ℝ Spatial.EuclideanSpace3
        ((centerResponseOperator (centeredEmpiricalConfigurationMeasure α Y) 0).adjoint.comp
          (centerResponseOperator (centeredEmpiricalConfigurationMeasure α Y) 0)).toLinearMap) := by
    simp_rw [spatial_trace_adjoint_comp]
    apply Finset.measurable_sum
    intro j _
    let E := ContinuousLinearMap.apply ℝ Spatial.EuclideanSpace3 (momentumAxis j)
    exact ((E.continuous.measurable.comp (measurable_centeredEmpirical_response α n)).norm.pow_const 2)
  exact (measurable_centeredEmpiricalGaussianScoreIntegral α (centerLiftWidthSquared α) n).sub
    (hTr.const_mul (centerLiftWidthSquared α/2))

theorem exists_centeredEmpiricalGaussianScoreError_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (n : ℕ) (Y : Coordinates n), 1 ≤ α →
      Y ∈ empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) centerLiftTubeRadius →
      |centeredEmpiricalGaussianScoreError α Y| ≤ C*α⁻¹^3 := by
  let M : ℝ := ‖StrongCoupling.Pekar.centeredField‖^2+centerLiftTubeRadius
  have hM : 0 ≤ M := add_nonneg (sq_nonneg _) centerLiftTubeRadius_pos.le
  obtain ⟨C,hC,hbound⟩ := centeredScore_gaussian_alpha_error M hM
  refine ⟨C,hC,?_⟩
  intro α n Y hα hY
  have hmass := centeredEmpiricalConfigurationMeasure_mass_bound α centerLiftTubeRadius Y (le_refl _) hY
  have hzero := centeredEmpiricalConfigurationMeasure_score_zero α centerLiftTubeRadius Y (le_refl _) hY
  exact (hbound (centeredEmpiricalConfigurationMeasure α Y) α hα hmass hzero).2

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped Classical
namespace Spatial.Analysis
open Spatial.Bosons

def fiberGaussianScoreError (α : ℝ) (c : JointConfiguration) : ℝ :=
  centeredEmpiricalGaussianScoreError α c.2

def fiberTubeGaussianScoreError (α : ℝ) (c : JointConfiguration) : ℝ :=
  if c.2 ∈ empiricalCenterTube c.1 (Real.toNNReal ((α^2)⁻¹)) centerLiftTubeRadius then
    fiberGaussianScoreError α c else 0

theorem measurable_fiberGaussianScoreError (α : ℝ) : Measurable (fiberGaussianScoreError α) :=
  jointConfiguration_measurable _ (fun n => measurable_centeredEmpiricalGaussianScoreError α n)

theorem measurable_fiberTubeGaussianScoreError (α : ℝ) : Measurable (fiberTubeGaussianScoreError α) := by
  apply jointConfiguration_measurable
  intro n
  exact (measurable_centeredEmpiricalGaussianScoreError α n).piecewise
    (isOpen_empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) centerLiftTubeRadius).measurableSet measurable_const

theorem fiberGaussianScoreError_ae_tube (α δ : ℝ) (hδ : δ ≤ centerLiftTubeRadius)
    (u : BosonicFockSpace) (hu : u ∈ centerTubeFockSpace α δ) :
    fiberTubeGaussianScoreError α =ᵐ[fiberConfigurationMeasure u] fiberGaussianScoreError α := by
  filter_upwards [fiberConfigurationMeasure_ae_centerTube α δ u hu] with c hc
  have hfull : c.2 ∈ empiricalCenterTube c.1 (Real.toNNReal ((α^2)⁻¹)) centerLiftTubeRadius :=
    lt_of_lt_of_le hc hδ
  simp only [fiberTubeGaussianScoreError,ite_eq_left hfull]

theorem exists_fiberGaussianScoreError_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ (α δ : ℝ) (u : BosonicFockSpace), 1 ≤ α → δ ≤ centerLiftTubeRadius →
      u ∈ centerTubeFockSpace α δ →
      Integrable (fiberGaussianScoreError α) (fiberConfigurationMeasure u) ∧
      |∫ c, fiberGaussianScoreError α c ∂fiberConfigurationMeasure u| ≤ C*α⁻¹^3*‖u‖^2 := by
  obtain ⟨C,hC,hbound⟩ := exists_centeredEmpiricalGaussianScoreError_bound
  refine ⟨C,hC,?_⟩
  intro α δ u hα hδ hu
  have hαpos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hpoint (c : JointConfiguration) : |fiberTubeGaussianScoreError α c| ≤ C*α⁻¹^3 := by
    by_cases hc : c.2 ∈ empiricalCenterTube c.1 (Real.toNNReal ((α^2)⁻¹)) centerLiftTubeRadius
    · simpa only [fiberTubeGaussianScoreError,ite_eq_left hc,fiberGaussianScoreError] using
        hbound α c.1 c.2 hα hc
    · simp only [fiberTubeGaussianScoreError,ite_eq_right hc,abs_zero]
      positivity
  have hI : Integrable (fiberTubeGaussianScoreError α) (fiberConfigurationMeasure u) := by
    apply (integrable_const (C*α⁻¹^3)).mono' (measurable_fiberTubeGaussianScoreError α).aestronglyMeasurable
    exact ae_of_all _ (fun c => by simpa only [Real.norm_eq_abs] using hpoint c)
  have he := fiberGaussianScoreError_ae_tube α δ hδ u hu
  refine ⟨hI.congr he,?_⟩
  have hAE : ∀ᵐ c ∂fiberConfigurationMeasure u, ‖fiberGaussianScoreError α c‖ ≤ C*α⁻¹^3 := by
    filter_upwards [he] with c hc
    rw [Real.norm_eq_abs,← hc]
    exact hpoint c
  have hnorm := norm_integral_le_of_norm_le_const (μ := fiberConfigurationMeasure u)
    (f := fiberGaussianScoreError α) hAE
  simpa only [Real.norm_eq_abs,fiberConfigurationMeasure_mass] using hnorm

theorem exists_fiberGaussianScoreError_unitSphere :
    ∃ C : ℝ, 0 < C ∧ ∀ (α δ : ℝ) (u : BosonicFockSpace), 1 ≤ α → δ ≤ centerLiftTubeRadius →
      u ∈ centerTubeFockSpace α δ → ‖u‖=1 →
      Integrable (fiberGaussianScoreError α) (fiberConfigurationMeasure u) ∧
      |∫ c, fiberGaussianScoreError α c ∂fiberConfigurationMeasure u| ≤ C*α⁻¹^3 := by
  obtain ⟨C,hC,hbound⟩ := exists_fiberGaussianScoreError_uniform
  refine ⟨C,hC,?_⟩
  intro α δ u hα hδ hu hnorm
  have h := hbound α δ u hα hδ hu
  exact ⟨h.1,by simpa only [hnorm,one_pow,mul_one] using h.2⟩

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis
open Spatial.Bosons

/-- Squared Hilbert--Schmidt norm of the original centered response matrix. -/
def fiberResponseTrace (α : ℝ) (c : JointConfiguration) : ℝ :=
  LinearMap.trace ℝ Spatial.EuclideanSpace3
    ((centerResponseOperator (centeredEmpiricalConfigurationMeasure α c.2) 0).adjoint.comp
      (centerResponseOperator (centeredEmpiricalConfigurationMeasure α c.2) 0)).toLinearMap

theorem fiberResponseTrace_nonneg (α : ℝ) (c : JointConfiguration) :
    0 ≤ fiberResponseTrace α c := by
  rw [fiberResponseTrace, spatial_trace_adjoint_comp]
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem measurable_fiberResponseTrace (α : ℝ) : Measurable (fiberResponseTrace α) := by
  apply jointConfiguration_measurable
  intro n
  simp only [fiberResponseTrace, spatial_trace_adjoint_comp]
  apply Finset.measurable_sum
  intro j _
  let E := ContinuousLinearMap.apply ℝ Spatial.EuclideanSpace3 (momentumAxis j)
  exact ((E.continuous.measurable.comp (measurable_centeredEmpirical_response α n)).norm.pow_const 2)

/-- One response-trace bound holds on every original tube-space Born law. -/
theorem exists_fiberResponseTrace_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (α δ : ℝ) (u : BosonicFockSpace), δ ≤ centerLiftTubeRadius →
      u ∈ centerTubeFockSpace α δ →
      Integrable (fiberResponseTrace α) (fiberConfigurationMeasure u) ∧
      (∫ c, fiberResponseTrace α c ∂fiberConfigurationMeasure u) ≤ C*‖u‖^2 := by
  obtain ⟨L,hL,hresponse⟩ := centerResponseOperator_mass_constant
  let M : ℝ := ‖StrongCoupling.Pekar.centeredField‖^2+centerLiftTubeRadius
  have hM : 0 ≤ M := add_nonneg (sq_nonneg _) centerLiftTubeRadius_pos.le
  let C : ℝ := 3*(L*M)^2+1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro α δ u hδ hu
  have hAE : ∀ᵐ c ∂fiberConfigurationMeasure u, ‖fiberResponseTrace α c‖ ≤ C := by
    filter_upwards [fiberConfigurationMeasure_ae_centerTube α δ u hu] with c hc
    let A := centerResponseOperator (centeredEmpiricalConfigurationMeasure α c.2) 0
    have hb : ‖A‖ ≤ L*M :=
      (hresponse (centeredEmpiricalConfigurationMeasure α c.2) 0).trans
        (mul_le_mul_of_nonneg_left (centeredEmpiricalConfigurationMeasure_mass_bound α δ c.2 hδ hc) hL)
    have hcol (j : Fin 3) : ‖A (momentumAxis j)‖^2 ≤ (L*M)^2 := by
      have hn : ‖A (momentumAxis j)‖ ≤ L*M := by
        have hn := A.le_opNorm (momentumAxis j)
        simpa only [momentumAxis_norm, mul_one] using hn.trans
          (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
      exact pow_le_pow_left₀ (norm_nonneg _) hn 2
    rw [Real.norm_eq_abs, abs_of_nonneg (fiberResponseTrace_nonneg α c),
      fiberResponseTrace, spatial_trace_adjoint_comp]
    have hs := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) => hcol j)
    have hs' : (∑ j : Fin 3, ‖A (momentumAxis j)‖^2) ≤ 3*(L*M)^2 := by
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] using hs
    exact hs'.trans (by dsimp only [C]; linarith)
  have hi : Integrable (fiberResponseTrace α) (fiberConfigurationMeasure u) :=
    (integrable_const C).mono' (measurable_fiberResponseTrace α).aestronglyMeasurable hAE
  have hn := norm_integral_le_of_norm_le_const (μ := fiberConfigurationMeasure u)
    (f := fiberResponseTrace α) hAE
  refine ⟨hi,?_⟩
  have hb : |∫ c, fiberResponseTrace α c ∂fiberConfigurationMeasure u| ≤ C*‖u‖^2 := by
    simpa only [Real.norm_eq_abs,fiberConfigurationMeasure_mass] using hn
  exact (le_abs_self _).trans hb

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

def fiberGaussianScoreIntegral (α : ℝ) (c : JointConfiguration) : ℝ :=
  centeredEmpiricalGaussianScoreIntegral α (centerLiftWidthSquared α) c.2

theorem measurable_fiberGaussianScoreIntegral (α : ℝ) :
    Measurable (fiberGaussianScoreIntegral α) :=
  jointConfiguration_measurable _ (fun n =>
    measurable_centeredEmpiricalGaussianScoreIntegral α (centerLiftWidthSquared α) n)

theorem fiberGaussianScoreIntegral_nonneg (α : ℝ) (c : JointConfiguration) :
    0 ≤ fiberGaussianScoreIntegral α c := by
  apply integral_nonneg
  intro q
  exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem fiberGaussianScoreIntegral_decomposition (α : ℝ) :
    fiberGaussianScoreIntegral α = fun c => fiberGaussianScoreError α c+
      (centerLiftWidthSquared α/2)*fiberResponseTrace α c := by
  funext c
  dsimp only [fiberGaussianScoreIntegral,fiberGaussianScoreError,
    centeredEmpiricalGaussianScoreError,fiberResponseTrace]
  ring

/-- Actual fiber-law integrability and sharp trace error, before any lift transport. -/
theorem exists_fiberGaussianScoreIntegral_trace_error :
    ∃ C : ℝ, 0 < C ∧ ∀ (α δ : ℝ) (u : BosonicFockSpace), 1 ≤ α → δ ≤ centerLiftTubeRadius →
      u ∈ centerTubeFockSpace α δ →
      Integrable (fiberGaussianScoreIntegral α) (fiberConfigurationMeasure u) ∧
      |(∫ c, fiberGaussianScoreIntegral α c ∂fiberConfigurationMeasure u)-
        (centerLiftWidthSquared α/2)*(∫ c, fiberResponseTrace α c ∂fiberConfigurationMeasure u)|
          ≤ C*α⁻¹^3*‖u‖^2 := by
  obtain ⟨C,hC,herror⟩ := exists_fiberGaussianScoreError_uniform
  obtain ⟨T,hT,htrace⟩ := exists_fiberResponseTrace_bound
  refine ⟨C,hC,?_⟩
  intro α δ u hα hδ hu
  obtain ⟨hE,hEb⟩ := herror α δ u hα hδ hu
  have hTr := (htrace α δ u hδ hu).1
  rw [fiberGaussianScoreIntegral_decomposition]
  refine ⟨hE.add (hTr.const_mul _),?_⟩
  rw [integral_add hE (hTr.const_mul _), integral_const_mul]
  simpa only [add_sub_cancel_right] using hEb

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators
namespace Spatial.Analysis
open Spatial.Bosons

def jointConfigurationScoreSquared (α : ℝ) (c : JointConfiguration) : ℝ :=
  ‖centerScoreMap (scaledEmpiricalConfigurationMeasure α c.2) 0‖^2

theorem measurable_jointConfigurationScoreSquared (α : ℝ) :
    Measurable (jointConfigurationScoreSquared α) := by
  apply jointConfiguration_measurable
  intro n
  have he : (fun Y : Coordinates n => jointConfigurationScoreSquared α ⟨n,Y⟩) =
      fun Y => ‖((Real.toNNReal ((α^2)⁻¹)):ℝ) • ∑ i : Fin n, pekarTranslationScoreVector (Y i)‖^2 := by
    funext Y
    simp only [jointConfigurationScoreSquared,scaledEmpiricalConfigurationMeasure,
      centerScoreMap_empirical,sub_zero]
  rw [he]
  apply Measurable.pow_const
  apply Measurable.norm
  have hs : Measurable (fun Y : Coordinates n => ∑ i : Fin n, pekarTranslationScoreVector (Y i)) := by
    apply Finset.measurable_sum
    intro i _
    exact pekarTranslationScoreVector_contDiff.continuous.measurable.comp (measurable_pi_apply i)
  convert hs.const_smul ((Real.toNNReal ((α^2)⁻¹)):ℝ) using 1

theorem gaussianRecenteredObservable_score_ae (α δ : ℝ) (hα : 1 ≤ α)
    (hδ : δ ≤ centerLiftTubeRadius) (u : centerTubeFockSpace α δ) :
    gaussianRecenteredObservable (centerLiftWidthSquared α) α
      (fun c => ENNReal.ofReal (jointConfigurationScoreSquared α c)) =ᵐ[fiberConfigurationMeasure u.val]
        fun c => ENNReal.ofReal (fiberGaussianScoreIntegral α c) := by
  let M : ℝ := ‖StrongCoupling.Pekar.centeredField‖^2+centerLiftTubeRadius
  have hM : 0 ≤ M := add_nonneg (sq_nonneg _) centerLiftTubeRadius_pos.le
  obtain ⟨C,hC,hbound⟩ := centeredScore_gaussian_alpha_error M hM
  filter_upwards [fiberConfigurationMeasure_ae_centerTube α δ u.val u.property] with c hc
  have hi := (hbound (centeredEmpiricalConfigurationMeasure α c.2) α hα
    (centeredEmpiricalConfigurationMeasure_mass_bound α δ c.2 hδ hc)
    (centeredEmpiricalConfigurationMeasure_score_zero α δ c.2 hδ hc)).1
  change (∫⁻ q : Spatial.EuclideanSpace3,
    ENNReal.ofReal (jointConfigurationScoreSquared α
      ⟨c.1,fun i => c.2 i+(q-collectiveCenter
        (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) c.2))⟩) *
      ENNReal.ofReal (centerLiftGaussian (centerLiftWidthSquared α) q^2)) = _
  have he (q : Spatial.EuclideanSpace3) := centerLiftChangeOfVariables_empirical α c.1 (q,c.2)
  simp only [centerLiftChangeOfVariables_inverse] at he
  have hp (q : Spatial.EuclideanSpace3) :
      jointConfigurationScoreSquared α
        ⟨c.1,fun i => c.2 i+(q-collectiveCenter
          (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) c.2))⟩ =
      ‖centerScoreMap (translatedProbabilityMeasure q (centeredEmpiricalConfigurationMeasure α c.2)) 0‖^2 := by
    unfold jointConfigurationScoreSquared scaledEmpiricalConfigurationMeasure
    rw [he q]
    rfl
  simp_rw [hp, ← ENNReal.ofReal_mul (sq_nonneg _)]
  exact (ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all _ (fun q => mul_nonneg (sq_nonneg _) (sq_nonneg _)))).symm

/-- The original lifted score expectation equals the proved original fiber Gaussian average. -/
theorem gaussianLift_score_integral (α δ : ℝ) (hα : 1 ≤ α)
    (hδ : δ ≤ centerLiftTubeRadius) (u : centerTubeFockSpace α δ) :
    Integrable (jointConfigurationScoreSquared α)
      (jointConfigurationMeasure (centerGaussianLiftAlpha α (lt_of_lt_of_le zero_lt_one hα) δ u)) ∧
      (∫ c, jointConfigurationScoreSquared α c
        ∂jointConfigurationMeasure (centerGaussianLiftAlpha α (lt_of_lt_of_le zero_lt_one hα) δ u)) =
      ∫ c, fiberGaussianScoreIntegral α c ∂fiberConfigurationMeasure u.val := by
  obtain ⟨C,hC,hbound⟩ := exists_fiberGaussianScoreIntegral_trace_error
  exact gaussianLiftBorn_nonnegative_integral (centerLiftWidthSquared α)
    (centerLiftWidthSquared_pos α (lt_of_lt_of_le zero_lt_one hα)) α δ u
    (jointConfigurationScoreSquared α) (measurable_jointConfigurationScoreSquared α)
    (fun c => sq_nonneg _) (fiberGaussianScoreIntegral α)
    (hbound α δ u.val hα hδ u.property).1
    (ae_of_all _ (fiberGaussianScoreIntegral_nonneg α))
    (gaussianRecenteredObservable_score_ae α δ hα hδ u)

end Spatial.Analysis

end
end
