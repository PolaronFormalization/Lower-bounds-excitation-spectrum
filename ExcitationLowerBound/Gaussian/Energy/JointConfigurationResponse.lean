import ExcitationLowerBound.Center.Geometry.CenterFixedPointMap
import ExcitationLowerBound.Center.Measure.CollectiveCenterWorkingRadius
import ExcitationLowerBound.Center.Partition.EmpiricalCenterWorkingIncrement
import ExcitationLowerBound.Gaussian.Energy.AddedWeightCutoffWeyl
import ExcitationLowerBound.Gaussian.Energy.ExpNegativeQuadraticRemainder
import ExcitationLowerBound.Gaussian.Energy.GaussianLiftDisplacedControl
import ExcitationLowerBound.Gaussian.Energy.PekarScoreSquareCutoffWeyl
import ExcitationLowerBound.Gaussian.Energy.PekarScoreSquareDisplacedEvaluation
import ExcitationLowerBound.Ground.Displacement.GaussianLiftScoreObservable
import ExcitationLowerBound.Ground.Displacement.PhysicalNumberProfileGraphs
import StrongCoupling.Analysis.Sobolev.Derivatives
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Hessian.Covariance
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.MatrixNeumannInverse
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Energy.WeightedFiberCutoffForms

/-!
# Joint Configuration Response
-/

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators

/-- Original displaced-state error estimate with the literal number graph,
kinetic energy and electron excitation, before specializing their rates. -/
theorem pekarScoreSquareFullSingular_displaced_bound
    (α : ℝ) (ha : 1 ≤ α) (Ψ : FreeFormDomain)
    (hn : ‖(pekarDisplacedFormInput α Ψ).val‖=1)
    (V : ℝ) (hV : 0 ≤ V)
    (hb : ∀ x, ‖pekarScoreSquareScalarPotential (dilationAmplitude (2*Real.pi)) x‖ ≤ V) :
    let T := alphaFullFormGraphMap α (by linarith : α ≠ 0)
    let w := pekarDisplacedFormInput α Ψ
    ‖weightedFullAlphaSingularAnnihilationForm (addedCoordinateRealWeight pekarScoreSquare)
      (addedCoordinateRealWeight_measurable pekarScoreSquare pekarScoreSquare_measurable)
      pekarScoreSquareBound_nonneg (addedCoordinateRealWeight_bound pekarScoreSquare pekarScoreSquare_bound)
      (addedCoordinateRealWeight_permutation pekarScoreSquare) α ha (dilationAmplitude (2*Real.pi))
      (T Ψ) (T Ψ)-((3/(4*StrongCoupling.Pekar.fieldTranslationGramConstant) : ℝ) : ℂ)‖ ≤
      weightedPhysicalFieldConstant (dilationAmplitude (2*Real.pi))*pekarScoreSquareBound*
        (α⁻¹*‖freeFormNumberMap w‖)*
        (‖freeMomentumModulus ⟨w.val,freeForm_momentum_mem
          (show freeFormOperator.domain from w)⟩‖+1) +
      3*V*‖physicalElectronExcitationProjection
        (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) w.val‖ := by
  let w := pekarDisplacedFormInput α Ψ
  let T := alphaFullFormGraphMap α (by linarith : α ≠ 0)
  let U := pekarScoreSquareScalarPotential (dilationAmplitude (2*Real.pi))
  have hp := boundedPotentialExpectation_projection U
    (pekarScoreSquareScalarPotential_continuous _).measurable V hV hb
    (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) StrongCoupling.Pekar.centeredMinimizer_mass w.val hn
  rw [pekarScoreSquareScalarPotential_reference] at hp
  have hf := weightedFullSingular_original_physical_bound (addedCoordinateRealWeight pekarScoreSquare)
    (addedCoordinateRealWeight_measurable pekarScoreSquare pekarScoreSquare_measurable)
    pekarScoreSquareBound pekarScoreSquareBound_nonneg
    (addedCoordinateRealWeight_bound pekarScoreSquare pekarScoreSquare_bound)
    (addedCoordinateRealWeight_permutation pekarScoreSquare) α ha (dilationAmplitude (2*Real.pi)) w
  rw [hn] at hf
  dsimp only
  rw [pekarScoreSquareFullSingular_displaced α ha (dilationAmplitude (2*Real.pi)) Ψ]
  rw [add_sub_assoc]
  exact (norm_add_le _ _).trans (add_le_add hf hp)

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators

/-- Source evaluation of the fixed added-coordinate score on the original
Gaussian lift, with the original energy window and small tube chosen first. -/
theorem exists_gaussianLift_fixedScoreEvaluation {J : Type*} (B : HilbertBasis J ℂ OneBoson) (D₀ : ℝ) :
    ∃ ε A C : ℝ, 0 < ε ∧ ε ≤ centerLiftTubeRadius ∧ 1 ≤ A ∧ 0 < C ∧
      ∀ (α δ : ℝ) (ha : 1 ≤ α), A ≤ α → (hδ : δ ≤ centerLiftTubeRadius) → δ ≤ ε →
      ∀ (u : centerTubeFockSpace α δ) (hu : u.val ∈ (jointMomentumNumber B).domain),
      ‖u.val‖=1 →
      (zeroMomentumPhysicalForm B α ha ⟨u.val,hu⟩ ⟨u.val,hu⟩).re ≤ StrongCoupling.Pekar.massEnergy 1+D₀*α⁻¹^2 →
      let Ψ := gaussianLiftFormInput B α δ (lt_of_lt_of_le zero_lt_one ha) hδ u hu
      let T := alphaFullFormGraphMap α (by linarith : α ≠ 0)
      ‖weightedFullAlphaSingularAnnihilationForm (addedCoordinateRealWeight pekarScoreSquare)
        (addedCoordinateRealWeight_measurable pekarScoreSquare pekarScoreSquare_measurable)
        pekarScoreSquareBound_nonneg (addedCoordinateRealWeight_bound pekarScoreSquare pekarScoreSquare_bound)
        (addedCoordinateRealWeight_permutation pekarScoreSquare) α ha (dilationAmplitude (2*Real.pi))
        (T Ψ) (T Ψ)-((3/(4*StrongCoupling.Pekar.fieldTranslationGramConstant) : ℝ) : ℂ)‖ ≤ C*α^(-(1:ℝ)/58) := by
  obtain ⟨ε,A,K,hε,hεtube,hA,hK,hcontrol⟩ := exists_gaussianLift_displacedControl B D₀
  let cv := dilationAmplitude (2*Real.pi)
  obtain ⟨V,hV,hpotential⟩ := pekarScoreSquareScalarPotential_bounded cv
  let F := weightedPhysicalFieldConstant cv*pekarScoreSquareBound
  have hF : 0 ≤ F := by
    dsimp only [F,weightedPhysicalFieldConstant]
    exact mul_nonneg (by positivity) pekarScoreSquareBound_nonneg
  let C := F*K*(K+1)+3*V*K+1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨ε,A,C,hε,hεtube,hA,hC,?_⟩
  intro α δ ha hα hδ hδε u hu hunit henergy
  let Ψ := gaussianLiftFormInput B α δ (lt_of_lt_of_le zero_lt_one ha) hδ u hu
  let w := pekarDisplacedFormInput α Ψ
  obtain ⟨hn,hN,hP,hQ⟩ := hcontrol α δ ha hα hδ hδε u hu hunit henergy
  have hbound := pekarScoreSquareFullSingular_displaced_bound α ha Ψ hn V hV hpotential
  have hrate : α^(-(1:ℝ)/29) ≤ α^(-(1:ℝ)/58) :=
    Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
  have hNK : α⁻¹*‖freeFormNumberMap w‖ ≤ K*α^(-(1:ℝ)/58) :=
    hN.trans (mul_le_mul_of_nonneg_left hrate hK.le)
  have hkin : ‖freeMomentumModulus ⟨w.val,freeForm_momentum_mem
      (show freeFormOperator.domain from w)⟩‖+1 ≤ K+1 := by linarith only [hP]
  have hmain : F*(α⁻¹*‖freeFormNumberMap w‖)*
      (‖freeMomentumModulus ⟨w.val,freeForm_momentum_mem
        (show freeFormOperator.domain from w)⟩‖+1) ≤ F*K*(K+1)*α^(-(1:ℝ)/58) := by
    have hh := mul_le_mul
      (mul_le_mul_of_nonneg_left hNK hF) hkin (by positivity)
      (mul_nonneg hF (mul_nonneg hK.le (Real.rpow_nonneg (by linarith) _)))
    exact hh.trans_eq (by ring)
  have hprojection := mul_le_mul_of_nonneg_left hQ (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hV)
  have hsum := add_le_add hmain hprojection
  exact hbound.trans (hsum.trans (by
    dsimp only [C]
    nlinarith only [Real.rpow_nonneg (by linarith : 0 ≤ α) (-(1:ℝ)/58)]))

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

/-- Source inverse-response deviation, for the original Neumann inverse. -/
theorem responseNeumannInverse_sub_one_bound (A : ResponseOperator)
    (hA : ‖A-1‖ ≤ (1/2:ℝ)) :
    ‖responseNeumannInverse A-1‖ ≤ 2*‖A-1‖ := by
  have he : responseNeumannInverse A-1=responseNeumannInverse A*(1-A) := by
    rw [mul_sub,mul_one,response_neumannInverse_mul A hA]
  calc
    _ = ‖responseNeumannInverse A*(1-A)‖ := congrArg norm he
    _ ≤ ‖responseNeumannInverse A‖*‖1-A‖ := norm_mul_le _ _
    _ = ‖responseNeumannInverse A‖*‖A-1‖ := by rw [norm_sub_rev 1 A]
    _ ≤ _ := mul_le_mul_of_nonneg_right (responseNeumannInverse_norm A hA) (norm_nonneg _)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

/-- Source score replacement, on the fixed original center tube. Both the
small-error bound and a global uniform bound precede the measure and y. -/
theorem exists_centerScore_inverseReplacement :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν],
      boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν < collectiveCenterWorkingRadius/4 →
      ∀ y : Spatial.EuclideanSpace3,
      |‖collectiveCenterResponseInverse ν (pekarTranslationScoreVector (y-collectiveCenter ν))‖^2-
        ‖pekarTranslationScoreVector y‖^2| ≤
        C*(‖collectiveCenterResponse ν-1‖+‖collectiveCenter ν‖) ∧
      |‖collectiveCenterResponseInverse ν (pekarTranslationScoreVector (y-collectiveCenter ν))‖^2-
        ‖pekarTranslationScoreVector y‖^2| ≤ C := by
  obtain ⟨S,hS,hscore⟩ := exists_pekarTranslationScoreVector_bound
  obtain ⟨L,hL⟩ := exists_pekarTranslationScoreVector_lipschitz
  let C : ℝ := 6*S^2+3*S*(L:ℝ)+5*S^2+1
  have hC : 0 < C := by dsimp only [C]; positivity
  have hSL : 0 ≤ S*(L:ℝ) := mul_nonneg hS L.coe_nonneg
  have h6 : 6*S^2 ≤ C := by dsimp only [C]; linarith only [sq_nonneg S,hSL]
  have h3 : 3*S*(L:ℝ) ≤ C := by dsimp only [C]; nlinarith only [sq_nonneg S]
  have h5 : 5*S^2 ≤ C := by dsimp only [C]; linarith only [sq_nonneg S,hSL]
  refine ⟨C,hC,?_⟩
  intro ν hν horbit y
  let := hν
  have hδ : collectiveCenterWorkingRadius/4 ≤ collectiveCenterNeumannRadius := by
    have h := collectiveCenterWorkingRadius_le_neumann
    have hp := collectiveCenterWorkingRadius_pos
    linarith only [h,hp]
  have hA := collectiveCenterNeumannRadius_spec.2.2 ν (horbit.trans_le hδ)
  have hInv : ‖collectiveCenterResponseInverse ν‖ ≤ 2 := responseNeumannInverse_norm _ hA
  have hInvDiff : ‖collectiveCenterResponseInverse ν-1‖ ≤ 2*‖collectiveCenterResponse ν-1‖ :=
    responseNeumannInverse_sub_one_bound _ hA
  let z := pekarTranslationScoreVector (y-collectiveCenter ν)
  let x := collectiveCenterResponseInverse ν z
  have hz : ‖z‖ ≤ S := hscore _
  have hy : ‖pekarTranslationScoreVector y‖ ≤ S := hscore _
  have hx : ‖x‖ ≤ 2*S :=
    ((collectiveCenterResponseInverse ν).le_opNorm z).trans
      (mul_le_mul hInv hz (norm_nonneg _) (by norm_num))
  have hshift : ‖z-pekarTranslationScoreVector y‖ ≤ (L:ℝ)*‖collectiveCenter ν‖ := by
    have h := hL.norm_sub_le (y-collectiveCenter ν) y
    have he : (y-collectiveCenter ν)-y = -collectiveCenter ν := by abel
    simpa only [he,norm_neg] using h
  have hfirst : ‖(collectiveCenterResponseInverse ν-1) z‖ ≤ 2*‖collectiveCenterResponse ν-1‖*S :=
    ((collectiveCenterResponseInverse ν-1).le_opNorm z).trans
      (mul_le_mul hInvDiff hz (norm_nonneg _) (by positivity))
  have hdiff : ‖x-pekarTranslationScoreVector y‖ ≤
      2*‖collectiveCenterResponse ν-1‖*S+(L:ℝ)*‖collectiveCenter ν‖ := by
    have he : x-pekarTranslationScoreVector y =
        (collectiveCenterResponseInverse ν-1) z+(z-pekarTranslationScoreVector y) := by
      dsimp only [x]
      simp only [sub_apply,one_apply_eq_self]
      abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add hfirst hshift)
  have hsq := abs_norm_sq_sub_norm_sq_le x (pekarTranslationScoreVector y)
  have hsum : ‖x‖+‖pekarTranslationScoreVector y‖ ≤ 3*S := by linarith only [hx,hy]
  have hsharp := hsq.trans (mul_le_mul hdiff hsum
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity))
  have h6' := mul_le_mul_of_nonneg_right h6 (norm_nonneg (collectiveCenterResponse ν-1))
  have h3' := mul_le_mul_of_nonneg_right h3 (norm_nonneg (collectiveCenter ν))
  refine ⟨?_,?_⟩
  · change |‖x‖^2-‖pekarTranslationScoreVector y‖^2| ≤ _
    nlinarith only [hsharp,h6',h3']
  · have h := abs_sub (‖x‖^2) (‖pekarTranslationScoreVector y‖^2)
    simp only [abs_of_nonneg (sq_nonneg ‖x‖),
      abs_of_nonneg (sq_nonneg ‖pekarTranslationScoreVector y‖)] at h
    change |‖x‖^2-‖pekarTranslationScoreVector y‖^2| ≤ C
    nlinarith only [h,hx,hy,hS,norm_nonneg x,norm_nonneg (pekarTranslationScoreVector y),h5]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- One bound for the fixed original score coefficient, independent of coupling. -/
def gaussianLiftScoreFieldBound : ℝ := exists_centerScoreWeight_bound.choose

theorem gaussianLiftScoreFieldBound_nonneg : 0 ≤ gaussianLiftScoreFieldBound :=
  exists_centerScoreWeight_bound.choose_spec.1

theorem gaussianLiftScoreFieldWeight_bound (α : ℝ) (n : ℕ) (K : Coordinates (n+1)) :
    ‖gaussianLiftScoreFieldWeight α n K‖ ≤ gaussianLiftScoreFieldBound := by
  let p := Prod.swap (splitCoordinates n 0 K)
  have h := exists_centerScoreWeight_bound.choose_spec.2 n α collectiveCenterWorkingRadius
    collectiveCenterWorkingRadius_le_neumann p
  change ‖(centerScoreWeight n α collectiveCenterWorkingRadius p : ℂ)‖ ≤ gaussianLiftScoreFieldBound
  rw [Complex.norm_real,Real.norm_of_nonneg h.1]
  exact h.2

/-- The source score-weighted singular annihilation form on the original
alpha-weighted fiber graph. Its alpha^-1 normalization is the native one. -/
def gaussianLiftScoreSingularForm {J : Type*} (B : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (ha : 1 ≤ α) (hsmall : (α^2)⁻¹ < collectiveCenterWorkingRadius/4) :
    BoundedForm (AlphaMomentumNumberGraph B α) :=
  weightedFiberSingularAnnihilationForm (gaussianLiftScoreFieldWeight α)
    (gaussianLiftScoreFieldWeight_measurable α) gaussianLiftScoreFieldBound_nonneg
    (fun n => ae_of_all _ (gaussianLiftScoreFieldWeight_bound α n))
    (gaussianLiftScoreFieldWeight_permutation α) B (gaussianLiftScoreFieldWeight_translation α hsmall)
    α ha (dilationAmplitude (2*Real.pi))

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- On the actual source tube, the native score coefficient is the literal
inverse-response score appearing in the manuscript. -/
theorem centerScoreWeight_on_tube (α : ℝ) (n : ℕ) (Y : Coordinates n)
    (hY : Y ∈ empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) (collectiveCenterWorkingRadius/4))
    (y : Spatial.EuclideanSpace3) :
    centerScoreWeight n α collectiveCenterWorkingRadius (Y,y) =
      ‖collectiveCenterResponseInverse (scaledEmpiricalConfigurationMeasure α Y)
        (pekarTranslationScoreVector (y-collectiveCenter (scaledEmpiricalConfigurationMeasure α Y)))‖^2 := by
  classical
  have hfull : Y ∈ empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) collectiveCenterWorkingRadius :=
    lt_of_lt_of_le hY (show collectiveCenterWorkingRadius/4 ≤ collectiveCenterWorkingRadius by
      have hp := collectiveCenterWorkingRadius_pos
      linarith only [hp])
  have hp : (Y,y) ∈ centerPairTube n (Real.toNNReal ((α^2)⁻¹)) collectiveCenterWorkingRadius := hY
  simp only [centerScoreWeight,ite_eq_left hp,empiricalCenterInverse,ite_eq_left hfull,
    empiricalCollectiveCenter,scaledEmpiricalConfigurationMeasure]

/-- The same native weight admits the source response/center control and a
uniform bound. No replacement coefficient is assumed or substituted. -/
theorem exists_centerScoreWeight_replacement :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (n : ℕ) (Y : Coordinates n),
      Y ∈ empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) (collectiveCenterWorkingRadius/4) →
      ∀ y : Spatial.EuclideanSpace3,
      |centerScoreWeight n α collectiveCenterWorkingRadius (Y,y)-pekarScoreSquare y| ≤
        C*(‖collectiveCenterResponse (scaledEmpiricalConfigurationMeasure α Y)-1‖+
          ‖collectiveCenter (scaledEmpiricalConfigurationMeasure α Y)‖) ∧
      |centerScoreWeight n α collectiveCenterWorkingRadius (Y,y)-pekarScoreSquare y| ≤ C := by
  obtain ⟨C,hC,hbound⟩ := exists_centerScore_inverseReplacement
  refine ⟨C,hC,?_⟩
  intro α n Y hY y
  let : IsFiniteMeasure (scaledEmpiricalConfigurationMeasure α Y) := by
    unfold scaledEmpiricalConfigurationMeasure
    infer_instance
  rw [centerScoreWeight_on_tube α n Y hY y]
  exact hbound (scaledEmpiricalConfigurationMeasure α Y) hY y

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- Centered density variance for the Born law of Ψ,
with the exact essential norm for every bounded Borel representative. -/
theorem centeredDensityVariance (C₀ D lam : ℝ) (hC₀ : 0 < C₀) (hD : 0 < D)
    (hlam : 0 < lam) (hcap : lam ≤ condensationPolynomialLambdaThreshold) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (ha : 1 ≤ α) (Ψ : FreeFormDomain),
      ‖Ψ.val‖ = 1 → (cutoff Sector ⌊C₀ * α ^ 2⌋₊).compLp Ψ.val = Ψ.val →
      (fullSpacePhysicalForm α ha (show freeFormOperator.domain from Ψ)
        (show freeFormOperator.domain from Ψ)).re ≤ StrongCoupling.Pekar.massEnergy 1 + D * α⁻¹ ^ 2 →
      (∫ cfg : JointConfiguration, centeringDensityObservable lam condensationPolynomialGamma
          (scaledEmpiricalConfigurationMeasure α cfg.2) ∂jointConfigurationMeasure Ψ.val) ≤ D * α⁻¹ ^ 2 →
      DensityObservableLinfConclusion C α Ψ ∧ DensityObservableVarianceConclusion C α Ψ := by
  obtain ⟨C₁, hC₁, hfirst⟩ := centeredCondensation_firstMoment C₀ D lam hC₀ hD hlam hcap
  refine ⟨densityObservableUniformConstant C₀ C₁ D,
    (densityObservableUniformConstant_bounds C₀ C₁ D).1, ?_⟩
  intro α ha Ψ hunit hcut henergy hP4
  have hm := hfirst α ha Ψ hunit hcut henergy hP4
  have hu : ‖Ψ.val‖ ^ 2 = 1 := by rw [hunit]; norm_num
  constructor
  · intro F g hg B hB hb hc
    exact densityObservable_original_variance_linf C₀ C₁ D α hC₀ hC₁.le ha Ψ hu hcut hm F g hg B hB hb hc
  · intro g hg B hB hb
    exact densityObservable_original_variance C₀ C₁ D α hC₀ hC₁.le ha Ψ hu hcut hm g hg B hB hb

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons

/-- The already proved condensation variance estimate on the actual lift,
with all its original input hypotheses derived from the fiber energy window. -/
theorem exists_gaussianLift_densityVariance {J : Type*}
    (B : HilbertBasis J ℂ OneBoson) (D₀ : ℝ) :
    ∃ ε A C : ℝ, 0 < ε ∧ ε ≤ centerLiftTubeRadius ∧ 1 ≤ A ∧ 0 < C ∧
      ∀ (α δ : ℝ) (ha : 1 ≤ α), A ≤ α → (hδ : δ ≤ centerLiftTubeRadius) → δ ≤ ε →
      ∀ (u : centerTubeFockSpace α δ) (hu : u.val ∈ (jointMomentumNumber B).domain),
      ‖u.val‖=1 →
      (zeroMomentumPhysicalForm B α ha ⟨u.val,hu⟩ ⟨u.val,hu⟩).re ≤ StrongCoupling.Pekar.massEnergy 1+D₀*α⁻¹^2 →
      DensityObservableVarianceConclusion C α
        (gaussianLiftFormInput B α δ (lt_of_lt_of_le zero_lt_one ha) hδ u hu) := by
  let lam := condensationPolynomialLambdaThreshold
  have hlam : 0 < lam := condensationPolynomialLambdaThreshold_pos
  obtain ⟨ε,A,C₀,D,hε,hεtube,hA,hC₀,hD,hinputs⟩ :=
    liftedDensityControl_condensationInputs B D₀ lam condensationPolynomialGamma hlam.le condensationPolynomialGamma_pos
  obtain ⟨C,hC,hvariance⟩ := centeredDensityVariance C₀ D lam hC₀ hD hlam (le_refl _)
  refine ⟨ε,A,C,hε,hεtube,hA,hC,?_⟩
  intro α δ ha hα hδ hδε u hu hunit henergy
  have hi := hinputs α δ ha hα hδ hδε u hu hunit henergy
  exact (hvariance α ha (gaussianLiftFormInput B α δ (lt_of_lt_of_le zero_lt_one ha) hδ u hu)
    hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.2).2

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis
open Spatial.Bosons

/-- The uncentered original response integral, before taking its collective center. -/
def jointConfigurationResponse (α : ℝ) (c : JointConfiguration) :
    Spatial.EuclideanSpace3 →L[ℝ] Spatial.EuclideanSpace3 :=
  centerResponseOperator (scaledEmpiricalConfigurationMeasure α c.2) 0

/-- The source translation-invariant response A, with the original center. -/
def jointConfigurationCenteredResponse (α : ℝ) (c : JointConfiguration) :
    Spatial.EuclideanSpace3 →L[ℝ] Spatial.EuclideanSpace3 :=
  centerResponseOperator (centeredEmpiricalConfigurationMeasure α c.2) 0

theorem measurable_jointConfigurationResponse (α : ℝ) :
    Measurable (jointConfigurationResponse α) := by
  apply jointConfiguration_measurable
  intro n
  have hD := (pekarTranslationScoreVector_contDiff.continuous_fderiv (by simp)).measurable
  have hs : Measurable (fun Y : Coordinates n => ∑ i : Fin n,
      fderiv ℝ pekarTranslationScoreVector (Y i)) := by
    apply Finset.measurable_sum
    intro i _
    exact hD.comp (measurable_pi_apply i)
  have he : (fun Y : Coordinates n => jointConfigurationResponse α ⟨n,Y⟩) =
      fun Y => ((Real.toNNReal ((α^2)⁻¹)):ℝ) • ∑ i : Fin n, fderiv ℝ pekarTranslationScoreVector (Y i) := by
    funext Y
    simp only [jointConfigurationResponse,scaledEmpiricalConfigurationMeasure,
      centerResponseOperator_empirical,sub_zero]
  rw [he]
  convert hs.const_smul ((Real.toNNReal ((α^2)⁻¹)):ℝ) using 1

theorem measurable_jointConfigurationCenteredResponse (α : ℝ) :
    Measurable (jointConfigurationCenteredResponse α) :=
  jointConfiguration_measurable _ (fun n => measurable_centeredEmpirical_response α n)

/-- The same original A as the response evaluated at B(rho). -/
theorem jointConfigurationCenteredResponse_eq (α : ℝ) (c : JointConfiguration) :
    jointConfigurationCenteredResponse α c =
      centerResponseOperator (scaledEmpiricalConfigurationMeasure α c.2)
        (collectiveCenter (scaledEmpiricalConfigurationMeasure α c.2)) :=
  centeredEmpiricalConfigurationMeasure_response α c.2

theorem exists_jointConfigurationResponse_entry_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (i j : Fin 3) (y : Spatial.EuclideanSpace3),
      |StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] (pekarTranslationScore i) y| ≤ B := by
  obtain ⟨B,hB,hbound⟩ := exists_pekarTranslationScoreVector_fderiv_bound
  refine ⟨B,hB,?_⟩
  intro i j y
  rw [← pekarTranslationScoreVector_fderiv_entry y i j]
  apply (spatialCoordinate_abs_le_norm _ i).trans
  have hn := (fderiv ℝ pekarTranslationScoreVector y).le_opNorm (momentumAxis j)
  rw [momentumAxis_norm,mul_one] at hn
  exact hn.trans (hbound y)

end Spatial.Analysis

end
end
