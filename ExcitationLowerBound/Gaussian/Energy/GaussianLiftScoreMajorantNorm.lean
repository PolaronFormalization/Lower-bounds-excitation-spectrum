import ExcitationLowerBound.Center.Partition.ConfigurationMultiplierOperatorDifference
import ExcitationLowerBound.Gaussian.Energy.AddedWeightCutoffWeyl
import ExcitationLowerBound.Gaussian.Energy.CenterScoreReplacementMajorant
import ExcitationLowerBound.Gaussian.Energy.ExpNegativeQuadraticRemainder
import ExcitationLowerBound.Ground.Displacement.CenteredScoreGaussianAlphaError
import ExcitationLowerBound.Ground.Displacement.RealGaussianMomentRatios
import ExcitationLowerBound.Moments.ProbabilityQuadraticBounds
import ExcitationLowerBound.Tube.Partition.RealConfigurationKernel
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Hessian.Covariance
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Basic

/-!
# Gaussian Lift Score Majorant Norm
-/

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Literal difference of the original source score weight and |f(y)|². -/
def gaussianLiftScoreDifferenceWeight (α : ℝ) (n : ℕ) (K : Coordinates (n+1)) : ℂ :=
  gaussianLiftScoreFieldWeight α n K-addedCoordinateRealWeight pekarScoreSquare n K

def gaussianLiftScoreDifferenceBound : ℝ := gaussianLiftScoreFieldBound+pekarScoreSquareBound

theorem gaussianLiftScoreDifferenceBound_nonneg : 0 ≤ gaussianLiftScoreDifferenceBound :=
  add_nonneg gaussianLiftScoreFieldBound_nonneg pekarScoreSquareBound_nonneg

theorem gaussianLiftScoreDifferenceWeight_measurable (α : ℝ) (n : ℕ) :
    Measurable (gaussianLiftScoreDifferenceWeight α n) :=
  (gaussianLiftScoreFieldWeight_measurable α n).sub (addedCoordinateRealWeight_measurable pekarScoreSquare pekarScoreSquare_measurable n)

theorem gaussianLiftScoreDifferenceWeight_bound (α : ℝ) (n : ℕ) (K : Coordinates (n+1)) :
    ‖gaussianLiftScoreDifferenceWeight α n K‖ ≤ gaussianLiftScoreDifferenceBound := by
  have hm : ‖addedCoordinateRealWeight pekarScoreSquare n K‖ ≤ pekarScoreSquareBound := by
    simpa only [addedCoordinateRealWeight,Complex.norm_real,Real.norm_eq_abs] using pekarScoreSquare_bound (K 0)
  exact (norm_sub_le _ _).trans (add_le_add (gaussianLiftScoreFieldWeight_bound α n K) hm)

theorem gaussianLiftScoreDifferenceWeight_permutation (α : ℝ) (n : ℕ) (τ : Equiv.Perm (Fin n))
    (K : Coordinates (n+1)) :
    gaussianLiftScoreDifferenceWeight α n (coordinatePermutation (n+1) (extendSpectator n τ) K)=
      gaussianLiftScoreDifferenceWeight α n K := by
  unfold gaussianLiftScoreDifferenceWeight
  rw [gaussianLiftScoreFieldWeight_permutation,addedCoordinateRealWeight_permutation]

theorem gaussianLiftScoreDifferenceWeight_insert (α : ℝ) (n : ℕ)
    (p : Coordinates n × Spatial.EuclideanSpace3) :
    gaussianLiftScoreDifferenceWeight α n (empiricalInsertCoordinates n p)=
      ((centerScoreWeight n α collectiveCenterWorkingRadius p-pekarScoreSquare p.2:ℝ):ℂ) := by
  unfold gaussianLiftScoreDifferenceWeight
  rw [gaussianLiftScoreFieldWeight_insert]
  simp only [addedCoordinateRealWeight,empiricalInsertCoordinates,Fin.cons_zero,Complex.ofReal_sub]

/-- Output majorant for the same native difference coefficient. -/
theorem exists_gaussianLiftScoreDifferenceWeight_majorant :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (n : ℕ) (Y : Coordinates n),
      Y ∈ empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) (collectiveCenterWorkingRadius/4) →
      ∀ y : Spatial.EuclideanSpace3,
      ‖gaussianLiftScoreDifferenceWeight α n ((splitCoordinates n 0).symm (y,Y))‖ ≤
        C*centerScoreReplacementMajorant α n Y := by
  obtain ⟨C,hC,hbound⟩ := exists_centerScoreWeight_majorantReplacement
  refine ⟨C,hC,?_⟩
  intro α n Y hY y
  rw [configurationInsertion_eq_empiricalInsertCoordinates n (Y,y),gaussianLiftScoreDifferenceWeight_insert]
  simpa only [Complex.norm_real,Real.norm_eq_abs] using hbound α n Y hY y

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Spatial.Analysis
open Spatial.Bosons

/-- Invariant nonnegative observables retain their actual original Born
expectation; integrability is transported back from the physical lift. -/
theorem gaussianLiftBorn_invariant_integral (s : ℝ) (hs : 0 < s) (α δ : ℝ)
    (u : centerTubeFockSpace α δ) (f : JointConfiguration → ℝ)
    (hf : Measurable f) (hn : ∀ c, 0 ≤ f c)
    (havg : gaussianRecenteredObservable s α (fun c => ENNReal.ofReal (f c)) =ᵐ[fiberConfigurationMeasure u.val]
      fun c => ENNReal.ofReal (f c))
    (hfull : Integrable f (jointConfigurationMeasure (centerGaussianLift s hs α δ u))) :
    Integrable f (fiberConfigurationMeasure u.val) ∧
      (∫ c, f c ∂jointConfigurationMeasure (centerGaussianLift s hs α δ u)) =
        ∫ c, f c ∂fiberConfigurationMeasure u.val := by
  have he : (∫⁻ c, ENNReal.ofReal (f c)
      ∂jointConfigurationMeasure (centerGaussianLift s hs α δ u)) =
      ∫⁻ c, ENNReal.ofReal (f c) ∂fiberConfigurationMeasure u.val := by
    rw [gaussianLiftBorn_lintegral_average s hs α δ u _ hf.ennreal_ofReal]
    exact lintegral_congr_ae havg
  have hfullreal := ofReal_integral_eq_lintegral_ofReal hfull (ae_of_all _ hn)
  have hi : Integrable f (fiberConfigurationMeasure u.val) := by
    refine ⟨hf.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_eq_abs,abs_of_nonneg (hn _)]
    rw [← he,← hfullreal]
    exact ENNReal.ofReal_lt_top
  refine ⟨hi,?_⟩
  have hreal := congrArg ENNReal.toReal
    (hfullreal.trans (he.trans (ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)).symm))
  simpa only [ENNReal.toReal_ofReal (integral_nonneg hn)] using hreal

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Spatial.Analysis
open Spatial.Bosons

theorem jointConfigurationCenteredResponse_shift (α δ : ℝ) (c : JointConfiguration)
    (hδ : δ ≤ centerLiftTubeRadius)
    (hc : c.2 ∈ empiricalCenterTube c.1 (Real.toNNReal ((α^2)⁻¹)) δ)
    (a : Spatial.EuclideanSpace3) :
    jointConfigurationCenteredResponse α ⟨c.1,fun i => c.2 i+a⟩ = jointConfigurationCenteredResponse α c := by
  let ν := scaledEmpiricalConfigurationMeasure α c.2
  have hν : ν ∈ collectiveCenterTube := by
    refine ⟨?_,lt_of_lt_of_le hc (hδ.trans centerLiftTubeRadius_le_full)⟩
    unfold ν scaledEmpiricalConfigurationMeasure
    infer_instance
  let : IsFiniteMeasure ν := hν.1
  rw [jointConfigurationCenteredResponse_eq,jointConfigurationCenteredResponse_eq]
  change centerResponseOperator
    (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) (fun i => c.2 i+a))
    (collectiveCenter (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) (fun i => c.2 i+a))) =
    centerResponseOperator ν (collectiveCenter ν)
  rw [empiricalConfigurationMeasure_translation]
  change centerResponseOperator (translatedProbabilityMeasure a ν)
    (collectiveCenter (translatedProbabilityMeasure a ν)) = _
  rw [collectiveCenter_translate ν hν a,centerResponseOperator_translate]

theorem gaussianRecenteredObservable_responseDeviation (s : ℝ) (hs : 0 < s) (α δ : ℝ)
    (hδ : δ ≤ centerLiftTubeRadius) (u : centerTubeFockSpace α δ) :
    gaussianRecenteredObservable s α (fun c => ENNReal.ofReal (jointConfigurationResponseDeviation α c))
      =ᵐ[fiberConfigurationMeasure u.val]
        fun c => ENNReal.ofReal (jointConfigurationResponseDeviation α c) := by
  have hmass : (∫⁻ q : Spatial.EuclideanSpace3, ENNReal.ofReal (centerLiftGaussian s q^2)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (centerLiftGaussian_sq_integrable s hs)
      (ae_of_all _ (fun q => sq_nonneg _)),centerLiftGaussian_integral_sq s hs,ENNReal.ofReal_one]
  filter_upwards [fiberConfigurationMeasure_ae_centerTube α δ u.val u.property] with c hc
  have hp (q : Spatial.EuclideanSpace3) : jointConfigurationResponseDeviation α
      ⟨c.1,fun i => c.2 i+(q-collectiveCenter (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) c.2))⟩ =
      jointConfigurationResponseDeviation α c := by
    dsimp only [jointConfigurationResponseDeviation]
    rw [jointConfigurationCenteredResponse_shift α δ c hδ hc]
  dsimp only [gaussianRecenteredObservable]
  simp_rw [hp]
  rw [lintegral_const_mul _ (((centerLiftGaussian_contDiff s).continuous.measurable.pow_const 2).ennreal_ofReal),hmass,mul_one]

/-- Source invariant-expectation identity for the actual full and fiber Born laws. -/
theorem gaussianLift_responseDeviation_integral (s : ℝ) (hs : 0 < s) (α δ : ℝ)
    (hδ : δ ≤ centerLiftTubeRadius) (u : centerTubeFockSpace α δ)
    (hi : Integrable (jointConfigurationResponseDeviation α)
      (jointConfigurationMeasure (centerGaussianLift s hs α δ u))) :
    Integrable (jointConfigurationResponseDeviation α) (fiberConfigurationMeasure u.val) ∧
      (∫ c, jointConfigurationResponseDeviation α c ∂jointConfigurationMeasure (centerGaussianLift s hs α δ u)) =
      ∫ c, jointConfigurationResponseDeviation α c ∂fiberConfigurationMeasure u.val :=
  gaussianLiftBorn_invariant_integral s hs α δ u (jointConfigurationResponseDeviation α)
    (measurable_jointConfigurationResponseDeviation α) (fun c => sq_nonneg _)
    (gaussianRecenteredObservable_responseDeviation s hs α δ hδ u) hi

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- First source CenterResponseEstimate bound, on the original zero-momentum
fiber law and the original translation-invariant response at its center. -/
theorem centerResponse_meanSquare {J : Type*} (B : HilbertBasis J ℂ OneBoson) (D₀ : ℝ) :
    ∃ ε A C : ℝ, 0 < ε ∧ ε ≤ centerLiftTubeRadius ∧ 1 ≤ A ∧ 0 < C ∧
      ∀ (α δ : ℝ) (ha : 1 ≤ α), A ≤ α → (hδ : δ ≤ centerLiftTubeRadius) → δ ≤ ε →
      ∀ (u : centerTubeFockSpace α δ) (hu : u.val ∈ (jointMomentumNumber B).domain),
      ‖u.val‖=1 →
      (zeroMomentumPhysicalForm B α ha ⟨u.val,hu⟩ ⟨u.val,hu⟩).re ≤ StrongCoupling.Pekar.massEnergy 1+D₀*α⁻¹^2 →
      Integrable (jointConfigurationResponseDeviation α) (fiberConfigurationMeasure u.val) ∧
      (∫ c, jointConfigurationResponseDeviation α c ∂fiberConfigurationMeasure u.val) ≤ C*densityObservableRate α := by
  obtain ⟨ε,A,C,hε,hεtube,hA,hC,hbound⟩ := exists_gaussianLift_centeredResponse_variance B D₀
  refine ⟨ε,A,C,hε,hεtube,hA,hC,?_⟩
  intro α δ ha hα hδ hδε u hu hunit henergy
  have hfull := hbound α δ ha hα hδ hδε u hu hunit henergy
  have hinvariant := gaussianLift_responseDeviation_integral (centerLiftWidthSquared α)
    (centerLiftWidthSquared_pos α (lt_of_lt_of_le zero_lt_one ha)) α δ hδ u hfull.1
  refine ⟨hinvariant.1,?_⟩
  rw [← hinvariant.2]
  exact hfull.2

end Spatial.Analysis

end
end

section

noncomputable section
open scoped BigOperators
namespace Spatial.Analysis

/-- Uniform response boundedness turns its source trace error into a first
operator-norm moment, with the exact reference trace three. -/
theorem spatialResponse_trace_deviation
    (A : Spatial.EuclideanSpace3 →L[ℝ] Spatial.EuclideanSpace3) (M : ℝ) (hA : ‖A‖ ≤ M) :
    |LinearMap.trace ℝ Spatial.EuclideanSpace3 (A.adjoint.comp A).toLinearMap-3| ≤
      3*(M+1)*‖A-ContinuousLinearMap.id ℝ Spatial.EuclideanSpace3‖ := by
  have hcol (j : Fin 3) : ‖A (momentumAxis j)‖ ≤ M := by
    have h := A.le_opNorm (momentumAxis j)
    rw [momentumAxis_norm,mul_one] at h
    exact h.trans hA
  have hdiff (j : Fin 3) : ‖A (momentumAxis j)-momentumAxis j‖ ≤
      ‖A-ContinuousLinearMap.id ℝ Spatial.EuclideanSpace3‖ := by
    have h := (A-ContinuousLinearMap.id ℝ Spatial.EuclideanSpace3).le_opNorm (momentumAxis j)
    simpa only [sub_apply,ContinuousLinearMap.id_apply,momentumAxis_norm,mul_one] using h
  have hj (j : Fin 3) : |‖A (momentumAxis j)‖^2-1| ≤
      ‖A-ContinuousLinearMap.id ℝ Spatial.EuclideanSpace3‖*(M+1) := by
    have h := abs_norm_sq_sub_norm_sq_le (A (momentumAxis j)) (momentumAxis j)
    rw [momentumAxis_norm,one_pow] at h
    exact h.trans (mul_le_mul (hdiff j) (by linarith only [hcol j])
      (add_nonneg (norm_nonneg _) zero_le_one) (norm_nonneg _))
  rw [spatial_trace_adjoint_comp]
  have he : (∑ j : Fin 3, ‖A (momentumAxis j)‖^2)-3 =
      ∑ j : Fin 3, (‖A (momentumAxis j)‖^2-1) := by simp [Finset.sum_sub_distrib]
  rw [he]
  calc
    _ ≤ ∑ j : Fin 3, |‖A (momentumAxis j)‖^2-1| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin 3, ‖A-ContinuousLinearMap.id ℝ Spatial.EuclideanSpace3‖*(M+1) :=
      Finset.sum_le_sum (fun j _ => hj j)
    _ = _ := by simp; ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Cauchy--Schwarz on the original fiber probability law, using the original
uniform response/mass bounds. No deterministic response closeness is assumed. -/
theorem exists_fiber_traceDeviation :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ (α δ : ℝ) (hδ : δ ≤ centerLiftTubeRadius)
      (u : centerTubeFockSpace α δ), ‖u.val‖=1 →
      Integrable (jointConfigurationResponseDeviation α) (fiberConfigurationMeasure u.val) →
      |(∫ c, fiberResponseTrace α c ∂fiberConfigurationMeasure u.val)-3| ≤
        T*Real.sqrt (∫ c, jointConfigurationResponseDeviation α c ∂fiberConfigurationMeasure u.val) := by
  obtain ⟨L,hL,hresponse⟩ := centerResponseOperator_mass_constant
  obtain ⟨R,hR,htrace⟩ := exists_fiberResponseTrace_bound
  let M : ℝ := ‖StrongCoupling.Pekar.centeredField‖^2+centerLiftTubeRadius
  have hM : 0 ≤ M := add_nonneg (sq_nonneg _) centerLiftTubeRadius_pos.le
  let T : ℝ := 3*(L*M+1)
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  refine ⟨T,hT,?_⟩
  intro α δ hδ u hunit hdev
  let μ := fiberConfigurationMeasure u.val
  let f := fun c => ‖jointConfigurationCenteredResponse α c-ContinuousLinearMap.id ℝ Spatial.EuclideanSpace3‖
  let : IsProbabilityMeasure μ := fiberConfigurationMeasure_isProbability u.val hunit
  have hfmeas : Measurable f := ((measurable_jointConfigurationCenteredResponse α).sub measurable_const).norm
  have hmem : MemLp f 2 μ :=
    (memLp_two_iff_integrable_sq hfmeas.aestronglyMeasurable).mpr hdev
  have hfirst := probability_abs_integral_le_sqrt_square μ f hmem
  have hn (c : JointConfiguration) : 0 ≤ f c := norm_nonneg _
  have hfirstI : Integrable f μ := by simpa only [abs_of_nonneg (hn _)] using hfirst.1
  have hfirstB : (∫ c, f c ∂μ) ≤ Real.sqrt (∫ c, jointConfigurationResponseDeviation α c ∂μ) := by
    simpa only [abs_of_nonneg (hn _),f,jointConfigurationResponseDeviation] using hfirst.2
  have hAE : ∀ᵐ c ∂μ, ‖fiberResponseTrace α c-3‖ ≤ T*f c := by
    filter_upwards [fiberConfigurationMeasure_ae_centerTube α δ u.val u.property] with c hc
    have hb : ‖jointConfigurationCenteredResponse α c‖ ≤ L*M :=
      (hresponse (centeredEmpiricalConfigurationMeasure α c.2) 0).trans
        (mul_le_mul_of_nonneg_left (centeredEmpiricalConfigurationMeasure_mass_bound α δ c.2 hδ hc) hL)
    have h := spatialResponse_trace_deviation (jointConfigurationCenteredResponse α c) (L*M) hb
    simpa only [Real.norm_eq_abs,fiberResponseTrace,jointConfigurationCenteredResponse,T,f] using h
  have htr := (htrace α δ u.val hδ u.property).1
  have hsub : Integrable (fun c => fiberResponseTrace α c-3) μ := htr.sub (integrable_const 3)
  have hmono := integral_mono_ae hsub.norm (hfirstI.const_mul T) hAE
  have habs := (norm_integral_le_integral_norm (f := fun c => fiberResponseTrace α c-3) (μ := μ)).trans hmono
  rw [integral_const_mul] at habs
  have hconst : (∫ c, (3:ℝ) ∂μ)=3 := by simp
  rw [integral_sub htr (integrable_const 3),hconst,Real.norm_eq_abs] at habs
  exact habs.trans (mul_le_mul_of_nonneg_left hfirstB hT)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem sqrt_densityObservableRate (α : ℝ) (hα : 0 ≤ α) :
    Real.sqrt (densityObservableRate α) = α ^ (-(1:ℝ)/29) := by
  rw [densityObservableRate,Real.sqrt_eq_rpow,← Real.rpow_mul hα]
  congr 1
  ring

/-- The source trace correction, on the original fiber unit sphere. -/
theorem centerResponse_traceMean {J : Type*} (B : HilbertBasis J ℂ OneBoson) (D₀ : ℝ) :
    ∃ ε A C : ℝ, 0 < ε ∧ ε ≤ centerLiftTubeRadius ∧ 1 ≤ A ∧ 0 < C ∧
      ∀ (α δ : ℝ) (ha : 1 ≤ α), A ≤ α → (hδ : δ ≤ centerLiftTubeRadius) → δ ≤ ε →
      ∀ (u : centerTubeFockSpace α δ) (hu : u.val ∈ (jointMomentumNumber B).domain),
      ‖u.val‖=1 →
      (zeroMomentumPhysicalForm B α ha ⟨u.val,hu⟩ ⟨u.val,hu⟩).re ≤ StrongCoupling.Pekar.massEnergy 1+D₀*α⁻¹^2 →
      |(∫ c, fiberResponseTrace α c ∂fiberConfigurationMeasure u.val)-3| ≤ C*α^(-(1:ℝ)/29) := by
  obtain ⟨ε,A,C,hε,hεtube,hA,hC,hbound⟩ := centerResponse_meanSquare B D₀
  obtain ⟨T,hT,htrace⟩ := exists_fiber_traceDeviation
  refine ⟨ε,A,T*Real.sqrt C+1,hε,hεtube,hA,by positivity,?_⟩
  intro α δ ha hα hδ hδε u hu hunit henergy
  have hdev := hbound α δ ha hα hδ hδε u hu hunit henergy
  have ht := htrace α δ hδ u hunit hdev.1
  have hs := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdev.2) hT
  rw [Real.sqrt_mul hC.le,sqrt_densityObservableRate α (by linarith)] at hs
  have hr : 0 ≤ α^(-(1:ℝ)/29) := Real.rpow_nonneg (by linarith) _
  nlinarith only [ht,hs,hr]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- A bounded multiplier on the original Fock space, obtained from the
source's two simultaneous replacement bounds. -/
def centerScoreReplacementMultiplier (α : ℝ) : BosonicFockSpace →L[ℂ] BosonicFockSpace :=
  SpatialInteraction.boundedFockAction (centerScoreReplacementMajorant α)
    (centerScoreReplacementMajorant_measurable α) 1 zero_le_one
    (centerScoreReplacementMajorant_bound α) (centerScoreReplacementMajorant_permutation α)

/-- The actual physical output majorant has the source alpha^-1/29 L2 bound,
using the original-law response variance and exact Gaussian center moment. -/
theorem exists_gaussianLift_scoreMajorant_norm {J : Type*} (B : HilbertBasis J ℂ OneBoson) (D₀ : ℝ) :
    ∃ ε A C : ℝ, 0 < ε ∧ ε ≤ centerLiftTubeRadius ∧ 1 ≤ A ∧ 0 < C ∧
      ∀ (α δ : ℝ) (ha : 1 ≤ α), A ≤ α → (hδ : δ ≤ centerLiftTubeRadius) → δ ≤ ε →
      ∀ (u : centerTubeFockSpace α δ) (hu : u.val ∈ (jointMomentumNumber B).domain),
      ‖u.val‖=1 →
      (zeroMomentumPhysicalForm B α ha ⟨u.val,hu⟩ ⟨u.val,hu⟩).re ≤ StrongCoupling.Pekar.massEnergy 1+D₀*α⁻¹^2 →
      ‖(centerScoreReplacementMultiplier α).compLp
        (centerGaussianLiftAlpha α (lt_of_lt_of_le zero_lt_one ha) δ u)‖ ≤ C*α^(-(1:ℝ)/29) := by
  obtain ⟨ε,A,V,hε,hεtube,hA,hV,hvariance⟩ := exists_gaussianLift_centeredResponse_variance B D₀
  let k : ℝ := 3*(2*StrongCoupling.Pekar.fieldTranslationGramConstant)⁻¹/2
  have hk : 0 ≤ k := by
    have hG := StrongCoupling.Pekar.fieldTranslationGramConstant_pos
    dsimp only [k]
    positivity
  let D : ℝ := 2*V+2*k+1
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨ε,A,Real.sqrt D+1,hε,hεtube,hA,by positivity,?_⟩
  intro α δ ha hα hδ hδε u hu hunit henergy
  let U := centerGaussianLiftAlpha α (lt_of_lt_of_le zero_lt_one ha) δ u
  let μ := jointConfigurationMeasure U
  let Q := (centerScoreReplacementMultiplier α).compLp U
  let f := fun c : JointConfiguration => centerScoreReplacementMajorant α c.1 c.2^2
  have hv := hvariance α δ ha hα hδ hδε u hu hunit henergy
  have hc := centerGaussianLiftBorn_center_moment (centerLiftWidthSquared α)
    (centerLiftWidthSquared_pos α (lt_of_lt_of_le zero_lt_one ha)) α δ hδ u
  change Integrable (jointConfigurationResponseDeviation α) μ ∧
    (∫ c, jointConfigurationResponseDeviation α c ∂μ) ≤ V*densityObservableRate α at hv
  change Integrable (jointConfigurationCenterSquared α) μ ∧
    (∫ c, jointConfigurationCenterSquared α c ∂μ) = (3*centerLiftWidthSquared α/2)*‖u.val‖^2 at hc
  have hfmeas : Measurable f := (jointConfiguration_measurable _ (centerScoreReplacementMajorant_measurable α)).pow_const 2
  have hfbound (c : JointConfiguration) : |f c| ≤ 1 := by
    have h := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (centerScoreReplacementMajorant_bound α c.1 c.2)
    simpa only [f,sq_abs,one_pow,abs_of_nonneg (sq_nonneg (centerScoreReplacementMajorant α c.1 c.2))] using h
  have hfI : Integrable f μ := jointConfigurationMeasure_integrable U f hfmeas 1 hfbound
  have hupper := integral_mono_ae hfI ((hv.1.const_mul 2).add (hc.1.const_mul 2))
    (ae_of_all _ (centerScoreReplacementMajorant_square_bound α))
  simp only [Pi.add_apply] at hupper
  rw [integral_add (hv.1.const_mul 2) (hc.1.const_mul 2),integral_const_mul,integral_const_mul] at hupper
  have hcvalue : (∫ c, jointConfigurationCenterSquared α c ∂μ)=k*α⁻¹^2 := by
    have h := hc.2
    rw [hunit,one_pow,mul_one,centerLiftWidthSquared_factor] at h
    exact h.trans (by dsimp only [k]; ring)
  have hnorm : (∫ c, f c ∂μ)=‖Q‖^2 :=
    jointConfigurationMeasure_boundedFockAction_norm_sq (centerScoreReplacementMajorant α)
      (centerScoreReplacementMajorant_measurable α) 1 zero_le_one
      (centerScoreReplacementMajorant_bound α) (centerScoreReplacementMajorant_permutation α) U
  have hrate := mul_le_mul_of_nonneg_left (inv_sq_le_densityObservableRate α ha) hk
  have hr : 0 ≤ densityObservableRate α := Real.rpow_nonneg (by linarith) _
  have hQ : ‖Q‖^2 ≤ D*densityObservableRate α := by
    rw [hnorm,hcvalue] at hupper
    dsimp only [D]
    nlinarith only [hupper,hv.2,hrate,hr]
  have hsqrt := Real.sqrt_le_sqrt hQ
  rw [Real.sqrt_sq (norm_nonneg Q),Real.sqrt_mul hD.le,
    sqrt_densityObservableRate α (by linarith)] at hsqrt
  have hr' : 0 ≤ α^(-(1:ℝ)/29) := Real.rpow_nonneg (by linarith) _
  change ‖Q‖ ≤ (Real.sqrt D+1)*α^(-(1:ℝ)/29)
  nlinarith only [hsqrt,hr']

end Spatial.Analysis

end
end
