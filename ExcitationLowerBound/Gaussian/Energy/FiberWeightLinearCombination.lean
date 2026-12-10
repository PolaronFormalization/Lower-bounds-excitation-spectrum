import ExcitationLowerBound.Envelope.ConfigurationFullFieldSlices
import ExcitationLowerBound.Gaussian.Energy.ConfigurationWeightLinearCombination
import ExcitationLowerBound.Gaussian.Energy.GaussianLiftWeightedPairing
import ExcitationLowerBound.Gaussian.Energy.JointConfigurationResponse
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Hessian.Covariance
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Energy.BoundedFormEvaluation
import StrongCoupling.Spatial.Energy.WeightedFiberCutoffForms
import StrongCoupling.Spatial.Energy.WeightedFullSpaceSingularLimit

/-!
# Fiber Weight Linear Combination
-/

section

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Spatial.Bosons
open Spatial.Analysis Spatial.Operators
variable (m₀ m₁ m₂ : ∀ n, Coordinates (n+1) → ℂ)
  (hm₀ : ∀ n, Measurable (m₀ n)) (hm₁ : ∀ n, Measurable (m₁ n)) (hm₂ : ∀ n, Measurable (m₂ n))
  {r₀ r₁ r₂ : ℝ}
  (hb₀ : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m₀ n K‖ ≤ r₀)
  (hb₁ : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m₁ n K‖ ≤ r₁)
  (hb₂ : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m₂ n K‖ ≤ r₂)
  (hp₀ : ∀ n (τ : Equiv.Perm (Fin n)) K, m₀ n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m₀ n K)
  (hp₁ : ∀ n (τ : Equiv.Perm (Fin n)) K, m₁ n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m₁ n K)
  (hp₂ : ∀ n (τ : Equiv.Perm (Fin n)) K, m₂ n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m₂ n K)
  (k : ℂ) (he : ∀ n K, m₀ n K=k*m₁ n K+m₂ n K)

include he

variable (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)

theorem configurationWeightedTranslated_weightCombination (g : OneBoson) :
    configurationWeightedTranslatedAnnihilation m₀ hm₀ hr₀ hb₀ hp₀ g =
      k • configurationWeightedTranslatedAnnihilation m₁ hm₁ hr₁ hb₁ hp₁ g+
        configurationWeightedTranslatedAnnihilation m₂ hm₂ hr₂ hb₂ hp₂ g := by
  apply ContinuousLinearMap.ext
  intro u
  change configurationWeightedTranslatedAnnihilation m₀ hm₀ hr₀ hb₀ hp₀ g u =
    k • configurationWeightedTranslatedAnnihilation m₁ hm₁ hr₁ hb₁ hp₁ g u+
      configurationWeightedTranslatedAnnihilation m₂ hm₂ hr₂ hb₂ hp₂ g u
  apply Lp.ext
  filter_upwards [configurationWeightedTranslatedAnnihilation_ae m₀ hm₀ hr₀ hb₀ hp₀ g u,
    configurationWeightedTranslatedAnnihilation_ae m₁ hm₁ hr₁ hb₁ hp₁ g u,
    configurationWeightedTranslatedAnnihilation_ae m₂ hm₂ hr₂ hb₂ hp₂ g u,
    Lp.coeFn_add (k • configurationWeightedTranslatedAnnihilation m₁ hm₁ hr₁ hb₁ hp₁ g u)
      (configurationWeightedTranslatedAnnihilation m₂ hm₂ hr₂ hb₂ hp₂ g u),
    Lp.coeFn_smul k (configurationWeightedTranslatedAnnihilation m₁ hm₁ hr₁ hb₁ hp₁ g u)]
    with x h₀ h₁ h₂ hadd hsmul
  rw [h₀,hadd]
  dsimp only [Pi.add_apply,Pi.smul_apply] at hsmul ⊢
  rw [hsmul,h₁,h₂,
    configurationWeightedHalfMap_weightCombination m₀ m₁ m₂ hm₀ hm₁ hm₂ hb₀ hb₁ hb₂ hp₀ hp₁ hp₂ k he hr₀ hr₁ hr₂]
  simp only [add_apply,smul_apply]

theorem weightedFullAlphaAnnihilationForm_weightCombination (α : ℝ) (ha : 1 ≤ α) (g : OneBoson) :
    weightedFullAlphaAnnihilationForm m₀ hm₀ hr₀ hb₀ hp₀ α ha g =
      k • weightedFullAlphaAnnihilationForm m₁ hm₁ hr₁ hb₁ hp₁ α ha g+
        weightedFullAlphaAnnihilationForm m₂ hm₂ hr₂ hb₂ hp₂ α ha g := by
  ext u v
  rw [weightedFullAlphaAnnihilationForm_apply,
    configurationWeightedTranslated_weightCombination m₀ m₁ m₂ hm₀ hm₁ hm₂ hb₀ hb₁ hb₂ hp₀ hp₁ hp₂ k he hr₀ hr₁ hr₂]
  simp only [add_apply,smul_apply,inner_add_right,inner_smul_right,weightedFullAlphaAnnihilationForm_apply]
  ring

theorem weightedFullAlphaSingularAnnihilationForm_weightCombination (α : ℝ) (ha : 1 ≤ α) (c : ℝ) :
    weightedFullAlphaSingularAnnihilationForm m₀ hm₀ hr₀ hb₀ hp₀ α ha c =
      k • weightedFullAlphaSingularAnnihilationForm m₁ hm₁ hr₁ hb₁ hp₁ α ha c+
        weightedFullAlphaSingularAnnihilationForm m₂ hm₂ hr₂ hb₂ hp₂ α ha c := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  have hc : Continuous (fun A : AlphaFullFormDomain α →L[ℂ] AlphaFullFormDomain α => inner ℂ u (A v)) :=
    continuous_const.inner (𝕜 := ℂ) (ContinuousLinearMap.apply ℂ (AlphaFullFormDomain α) v).continuous
  have h₀ := (hc.tendsto _).comp (weightedFullAlphaSingularAnnihilationOperator_nat_tendsto m₀ hm₀ hr₀ hb₀ hp₀ α ha c)
  have h₁ := (hc.tendsto _).comp (weightedFullAlphaSingularAnnihilationOperator_nat_tendsto m₁ hm₁ hr₁ hb₁ hp₁ α ha c)
  have h₂ := (hc.tendsto _).comp (weightedFullAlphaSingularAnnihilationOperator_nat_tendsto m₂ hm₂ hr₂ hb₂ hp₂ α ha c)
  have hsum := (h₁.const_mul k).add h₂
  have hfinite (n : ℕ) := weightedFullAlphaAnnihilationForm_weightCombination m₀ m₁ m₂ hm₀ hm₁ hm₂
    hb₀ hb₁ hb₂ hp₀ hp₁ hp₂ k he hr₀ hr₁ hr₂ α ha
    (physicalInverseNormCutoffSmearing c (positiveNatCutoff n).val (positiveNatCutoff n).property)
  have hpoint (n : ℕ) : weightedFullAlphaAnnihilationForm m₀ hm₀ hr₀ hb₀ hp₀ α ha
      (physicalInverseNormCutoffSmearing c (positiveNatCutoff n).val (positiveNatCutoff n).property) u v =
      k*weightedFullAlphaAnnihilationForm m₁ hm₁ hr₁ hb₁ hp₁ α ha
        (physicalInverseNormCutoffSmearing c (positiveNatCutoff n).val (positiveNatCutoff n).property) u v+
      weightedFullAlphaAnnihilationForm m₂ hm₂ hr₂ hb₂ hp₂ α ha
        (physicalInverseNormCutoffSmearing c (positiveNatCutoff n).val (positiveNatCutoff n).property) u v := by
    have h := congrArg (fun F : BoundedForm (AlphaFullFormDomain α) => F u v) (hfinite n)
    simpa only [add_apply,smul_apply,smul_eq_mul] using h
  exact tendsto_nhds_unique (h₀.congr' (Eventually.of_forall hpoint)) hsum

end Spatial.Bosons

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Balancing the original low/high cutoff estimates at Lambda=alpha^(1/29)
gives the source alpha^-1/58 score-weight replacement error. -/
theorem exists_gaussianLift_scoreDifference_singular_bound {J : Type*}
    (B : HilbertBasis J ℂ OneBoson) (D₀ : ℝ) :
    ∃ ε A C : ℝ, 0 < ε ∧ ε ≤ centerLiftTubeRadius ∧ 1 ≤ A ∧ 0 < C ∧
      ∀ (α δ : ℝ) (ha : 1 ≤ α), A ≤ α → (hδ : δ ≤ centerLiftTubeRadius) → δ ≤ ε →
      ∀ (u : centerTubeFockSpace α δ) (hu : u.val ∈ (jointMomentumNumber B).domain),
      ‖u.val‖=1 →
      (zeroMomentumPhysicalForm B α ha ⟨u.val,hu⟩ ⟨u.val,hu⟩).re ≤ StrongCoupling.Pekar.massEnergy 1+D₀*α⁻¹^2 →
      let Ψ := gaussianLiftFormInput B α δ (lt_of_lt_of_le zero_lt_one ha) hδ u hu
      let V := alphaFullFormGraphMap α (by linarith) Ψ
      ‖weightedFullAlphaSingularAnnihilationForm (gaussianLiftScoreDifferenceWeight α)
        (gaussianLiftScoreDifferenceWeight_measurable α) gaussianLiftScoreDifferenceBound_nonneg
        (fun n => ae_of_all _ (gaussianLiftScoreDifferenceWeight_bound α n))
        (gaussianLiftScoreDifferenceWeight_permutation α) α ha (dilationAmplitude (2*Real.pi)) V V‖ ≤ C*α^(-(1:ℝ)/58) := by
  obtain ⟨ε,A,L,hε,hεtube,hA,hL,hlow⟩ := exists_gaussianLift_scoreLowFrequency B D₀
  obtain ⟨H,hH,hhigh⟩ := exists_gaussianLift_scoreHighFrequency B D₀
  let cv := dilationAmplitude (2*Real.pi)
  let Z := Real.sqrt (7*unitBallVolume)*|cv|
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  refine ⟨ε,A,H+L*Z+1,hε,hεtube,hA,by positivity,?_⟩
  intro α δ ha hα hδ hδε u hu hunit henergy
  have hαpos : 0 < α := lt_of_lt_of_le zero_lt_one ha
  let Λ := α^((1:ℝ)/29)
  have hΛ : 0 < Λ := Real.rpow_pos_of_pos hαpos _
  let g := physicalInverseNormCutoffSmearing cv Λ hΛ
  let Ψ := gaussianLiftFormInput B α δ hαpos hδ u hu
  let V := alphaFullFormGraphMap α (by linarith) Ψ
  let X := weightedFullAlphaSingularAnnihilationForm (gaussianLiftScoreDifferenceWeight α)
    (gaussianLiftScoreDifferenceWeight_measurable α) gaussianLiftScoreDifferenceBound_nonneg
    (fun n => ae_of_all _ (gaussianLiftScoreDifferenceWeight_bound α n))
    (gaussianLiftScoreDifferenceWeight_permutation α) α ha cv V V
  let Y := weightedFullAlphaAnnihilationForm (gaussianLiftScoreDifferenceWeight α)
    (gaussianLiftScoreDifferenceWeight_measurable α) gaussianLiftScoreDifferenceBound_nonneg
    (fun n => ae_of_all _ (gaussianLiftScoreDifferenceWeight_bound α n))
    (gaussianLiftScoreDifferenceWeight_permutation α) α ha g V V
  have hlo : ‖Y‖ ≤ L*‖g‖*α^(-(1:ℝ)/29) := hlow α δ ha hα hδ hδε u hu hunit henergy g
  have hhi : ‖X-Y‖ ≤ H/Real.sqrt Λ := hhigh α δ ha hδ u hu hunit henergy Λ hΛ
  have hnormg : ‖g‖ ≤ Z*Real.sqrt Λ := physicalInverseNormCutoffSmearing_norm cv Λ hΛ
  have hsqrt : Real.sqrt Λ=α^((1:ℝ)/58) := by
    dsimp only [Λ]
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hαpos.le]
    congr 1
    norm_num
  have hprod : Real.sqrt Λ*α^(-(1:ℝ)/29)=α^(-(1:ℝ)/58) := by
    rw [hsqrt,← Real.rpow_add hαpos]
    congr 1
    norm_num
  have hinv : (Real.sqrt Λ)⁻¹=α^(-(1:ℝ)/58) := by
    rw [hsqrt,← Real.rpow_neg hαpos.le]
    congr 1
    norm_num
  have hlowrate : ‖Y‖ ≤ (L*Z)*α^(-(1:ℝ)/58) := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnormg hL.le)
      (Real.rpow_nonneg hαpos.le (-(1:ℝ)/29))
    apply hlo.trans
    exact h.trans_eq (by
      calc
        _ = (L*Z)*(Real.sqrt Λ*α^(-(1:ℝ)/29)) := by ring
        _ = _ := by rw [hprod])
  have hhighrate : ‖X-Y‖ ≤ H*α^(-(1:ℝ)/58) := by simpa only [div_eq_mul_inv,hinv] using hhi
  have htriangle : ‖X‖ ≤ ‖X-Y‖+‖Y‖ := by
    have he : X=(X-Y)+Y := by ring
    exact (congrArg norm he).trans_le (norm_add_le _ _)
  have hr : 0 ≤ α^(-(1:ℝ)/58) := Real.rpow_nonneg hαpos.le _
  change ‖X‖ ≤ (H+L*Z+1)*α^(-(1:ℝ)/58)
  nlinarith only [htriangle,hlowrate,hhighrate,hr]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Source fixed-score replacement for the same actual full-space singular
forms, derived by coefficient linearity and the original low/high estimates. -/
theorem exists_gaussianLift_fixedScoreReplacement {J : Type*}
    (B : HilbertBasis J ℂ OneBoson) (D₀ : ℝ) :
    ∃ ε A C : ℝ, 0 < ε ∧ ε ≤ centerLiftTubeRadius ∧ 1 ≤ A ∧ 0 < C ∧
      ∀ (α δ : ℝ) (ha : 1 ≤ α), A ≤ α → (hδ : δ ≤ centerLiftTubeRadius) → δ ≤ ε →
      ∀ (u : centerTubeFockSpace α δ) (hu : u.val ∈ (jointMomentumNumber B).domain),
      ‖u.val‖=1 →
      (zeroMomentumPhysicalForm B α ha ⟨u.val,hu⟩ ⟨u.val,hu⟩).re ≤ StrongCoupling.Pekar.massEnergy 1+D₀*α⁻¹^2 →
      let Ψ := gaussianLiftFormInput B α δ (lt_of_lt_of_le zero_lt_one ha) hδ u hu
      let V := alphaFullFormGraphMap α (by linarith) Ψ
      ‖weightedFullAlphaSingularAnnihilationForm (gaussianLiftScoreFieldWeight α)
          (gaussianLiftScoreFieldWeight_measurable α) gaussianLiftScoreFieldBound_nonneg
          (fun n => ae_of_all _ (gaussianLiftScoreFieldWeight_bound α n))
          (gaussianLiftScoreFieldWeight_permutation α) α ha (dilationAmplitude (2*Real.pi)) V V-
        weightedFullAlphaSingularAnnihilationForm (addedCoordinateRealWeight pekarScoreSquare)
          (addedCoordinateRealWeight_measurable pekarScoreSquare pekarScoreSquare_measurable)
          pekarScoreSquareBound_nonneg (addedCoordinateRealWeight_bound pekarScoreSquare pekarScoreSquare_bound)
          (addedCoordinateRealWeight_permutation pekarScoreSquare) α ha (dilationAmplitude (2*Real.pi)) V V‖ ≤ C*α^(-(1:ℝ)/58) := by
  obtain ⟨ε,A,C,hε,hεtube,hA,hC,hbound⟩ := exists_gaussianLift_scoreDifference_singular_bound B D₀
  refine ⟨ε,A,C,hε,hεtube,hA,hC,?_⟩
  intro α δ ha hα hδ hδε u hu hunit henergy
  let Ψ := gaussianLiftFormInput B α δ (lt_of_lt_of_le zero_lt_one ha) hδ u hu
  let V := alphaFullFormGraphMap α (by linarith) Ψ
  have he : ∀ n K, gaussianLiftScoreFieldWeight α n K =
      (1:ℂ)*gaussianLiftScoreDifferenceWeight α n K+addedCoordinateRealWeight pekarScoreSquare n K := by
    intro n K
    unfold gaussianLiftScoreDifferenceWeight
    ring
  have hlin := weightedFullAlphaSingularAnnihilationForm_weightCombination
    (gaussianLiftScoreFieldWeight α) (gaussianLiftScoreDifferenceWeight α) (addedCoordinateRealWeight pekarScoreSquare)
    (gaussianLiftScoreFieldWeight_measurable α) (gaussianLiftScoreDifferenceWeight_measurable α)
    (addedCoordinateRealWeight_measurable pekarScoreSquare pekarScoreSquare_measurable)
    (fun n => ae_of_all _ (gaussianLiftScoreFieldWeight_bound α n))
    (fun n => ae_of_all _ (gaussianLiftScoreDifferenceWeight_bound α n))
    (addedCoordinateRealWeight_bound pekarScoreSquare pekarScoreSquare_bound)
    (gaussianLiftScoreFieldWeight_permutation α) (gaussianLiftScoreDifferenceWeight_permutation α)
    (addedCoordinateRealWeight_permutation pekarScoreSquare) (1:ℂ) he
    gaussianLiftScoreFieldBound_nonneg gaussianLiftScoreDifferenceBound_nonneg pekarScoreSquareBound_nonneg
    α ha (dilationAmplitude (2*Real.pi))
  have heval := congrArg (fun F : BoundedForm (AlphaFullFormDomain α) => F V V) hlin
  simp only [one_smul,add_apply] at heval
  dsimp only
  rw [heval,add_sub_cancel_right]
  exact hbound α δ ha hα hδ hδε u hu hunit henergy

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators

/-- Actual full source score evaluation, combining fixed-score evaluation
and the native coefficient replacement on the original Gaussian lift. -/
theorem exists_gaussianLift_fullScoreEvaluation {J : Type*} (B : HilbertBasis J ℂ OneBoson) (D₀ : ℝ) :
    ∃ ε A C : ℝ, 0 < ε ∧ ε ≤ centerLiftTubeRadius ∧ 1 ≤ A ∧ 0 < C ∧
      ∀ (α δ : ℝ) (ha : 1 ≤ α), A ≤ α → (hδ : δ ≤ centerLiftTubeRadius) → δ ≤ ε →
      ∀ (u : centerTubeFockSpace α δ) (hu : u.val ∈ (jointMomentumNumber B).domain),
      ‖u.val‖=1 →
      (zeroMomentumPhysicalForm B α ha ⟨u.val,hu⟩ ⟨u.val,hu⟩).re ≤ StrongCoupling.Pekar.massEnergy 1+D₀*α⁻¹^2 →
      let Ψ := gaussianLiftFormInput B α δ (lt_of_lt_of_le zero_lt_one ha) hδ u hu
      let T := alphaFullFormGraphMap α (by linarith : α ≠ 0)
      ‖weightedFullAlphaSingularAnnihilationForm (gaussianLiftScoreFieldWeight α)
        (gaussianLiftScoreFieldWeight_measurable α) gaussianLiftScoreFieldBound_nonneg
        (fun n => ae_of_all _ (gaussianLiftScoreFieldWeight_bound α n))
        (gaussianLiftScoreFieldWeight_permutation α) α ha (dilationAmplitude (2*Real.pi))
        (T Ψ) (T Ψ)-((3/(4*StrongCoupling.Pekar.fieldTranslationGramConstant) : ℝ) : ℂ)‖ ≤ C*α^(-(1:ℝ)/58) := by
  obtain ⟨ε₁,A₁,C₁,hε₁,hε₁tube,hA₁,hC₁,hfixed⟩ := exists_gaussianLift_fixedScoreEvaluation B D₀
  obtain ⟨ε₂,A₂,C₂,hε₂,hε₂tube,hA₂,hC₂,hreplace⟩ := exists_gaussianLift_fixedScoreReplacement B D₀
  refine ⟨min ε₁ ε₂,max A₁ A₂,C₁+C₂,lt_min hε₁ hε₂,(min_le_left _ _).trans hε₁tube,
    hA₁.trans (le_max_left _ _),by positivity,?_⟩
  intro α δ ha hα hδ hδε u hu hunit henergy
  have h₁ := hfixed α δ ha ((le_max_left _ _).trans hα) hδ
    (hδε.trans (min_le_left _ _)) u hu hunit henergy
  have h₂ := hreplace α δ ha ((le_max_right _ _).trans hα) hδ
    (hδε.trans (min_le_right _ _)) u hu hunit henergy
  dsimp only at h₁ h₂ ⊢
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h₂ h₁).trans_eq (by ring))

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Weight lost in the actual source Gaussian overlap. -/
def gaussianLiftLostWeight (α : ℝ) (m : ∀ n, Coordinates (n+1) → ℂ)
    (n : ℕ) (K : Coordinates (n+1)) : ℂ :=
  m n K*gaussianLiftOverlapFieldWeight α n K

theorem gaussianLiftLostWeight_decomposition (α : ℝ) (m : ∀ n, Coordinates (n+1) → ℂ)
    (n : ℕ) (K : Coordinates (n+1)) :
    m n K=(1:ℂ)*gaussianLiftAdjustedWeight α m n K+gaussianLiftLostWeight α m n K := by
  unfold gaussianLiftAdjustedWeight gaussianLiftLostWeight
  ring

theorem gaussianLiftLostWeight_measurable (α : ℝ) (m : ∀ n, Coordinates (n+1) → ℂ)
    (hm : ∀ n, Measurable (m n)) (n : ℕ) : Measurable (gaussianLiftLostWeight α m n) :=
  (hm n).mul (gaussianLiftOverlapFieldWeight_measurable α n)

theorem gaussianLiftLostWeight_permutation (α : ℝ) (m : ∀ n, Coordinates (n+1) → ℂ)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
      m n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m n K)
    (n : ℕ) (τ : Equiv.Perm (Fin n)) (K : Coordinates (n+1)) :
    gaussianLiftLostWeight α m n (coordinatePermutation (n+1) (extendSpectator n τ) K)=gaussianLiftLostWeight α m n K := by
  unfold gaussianLiftLostWeight
  rw [hp,gaussianLiftOverlapFieldWeight_permutation]

theorem gaussianLiftLostWeight_translation (α : ℝ)
    (hsmall : (α^2)⁻¹ < collectiveCenterWorkingRadius/4) (m : ∀ n, Coordinates (n+1) → ℂ)
    (ht : ∀ n x K, m n (configurationShift (n+1) x K)=m n K)
    (n : ℕ) (x : Spatial.EuclideanSpace3) (K : Coordinates (n+1)) :
    gaussianLiftLostWeight α m n (configurationShift (n+1) x K)=gaussianLiftLostWeight α m n K := by
  unfold gaussianLiftLostWeight
  rw [ht,gaussianLiftOverlapFieldWeight_translation α hsmall]

/-- The overlap supplies a uniform alpha^-2 gain before every original weight. -/
theorem exists_gaussianLiftLostWeight_bound :
    ∃ R : ℝ, 0 < R ∧ ∀ (α r : ℝ), 1 ≤ α →
      α⁻¹^2 < collectiveCenterWorkingRadius/4 →
      ∀ m : ∀ n, Coordinates (n+1) → ℂ, (∀ n K, ‖m n K‖ ≤ r) →
      ∀ n K, ‖gaussianLiftLostWeight α m n K‖ ≤ r*R*α⁻¹^2 := by
  obtain ⟨R,hR,hbound⟩ := exists_gaussianLiftOverlapFieldWeight_bound
  refine ⟨R,hR,?_⟩
  intro α r ha hsmall m hb n K
  calc
    _ = ‖m n K‖*‖gaussianLiftOverlapFieldWeight α n K‖ := norm_mul _ _
    _ ≤ r*(R*α⁻¹^2) := mul_le_mul (hb n K) (hbound α ha hsmall n K)
      (norm_nonneg _) ((norm_nonneg _).trans (hb n K))
    _ = _ := by ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Spatial.Bosons
open Spatial.Analysis Spatial.Operators
variable {J : Type*}
variable (m₀ m₁ m₂ : ∀ n, Coordinates (n+1) → ℂ)
  (hm₀ : ∀ n, Measurable (m₀ n)) (hm₁ : ∀ n, Measurable (m₁ n)) (hm₂ : ∀ n, Measurable (m₂ n))
  {r₀ r₁ r₂ : ℝ}
  (hb₀ : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m₀ n K‖ ≤ r₀)
  (hb₁ : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m₁ n K‖ ≤ r₁)
  (hb₂ : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m₂ n K‖ ≤ r₂)
  (hp₀ : ∀ n (τ : Equiv.Perm (Fin n)) K, m₀ n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m₀ n K)
  (hp₁ : ∀ n (τ : Equiv.Perm (Fin n)) K, m₁ n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m₁ n K)
  (hp₂ : ∀ n (τ : Equiv.Perm (Fin n)) K, m₂ n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m₂ n K)
  (k : ℂ) (he : ∀ n K, m₀ n K=k*m₁ n K+m₂ n K)

include he

variable (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
  (B : HilbertBasis J ℂ OneBoson) (α : ℝ) (ha : 1 ≤ α)

/-- Coefficient linearity of the actual original finite-smearing fiber form. -/
theorem weightedFiberAnnihilationForm_weightCombination (g : OneBoson) :
    weightedFiberAnnihilationForm m₀ hm₀ hr₀ hb₀ hp₀ B α ha g =
      k • weightedFiberAnnihilationForm m₁ hm₁ hr₁ hb₁ hp₁ B α ha g+
        weightedFiberAnnihilationForm m₂ hm₂ hr₂ hb₂ hp₂ B α ha g := by
  ext u v
  rw [weightedFiberAnnihilationForm_apply,
    configurationWeightedHalfMap_weightCombination m₀ m₁ m₂ hm₀ hm₁ hm₂ hb₀ hb₁ hb₂ hp₀ hp₁ hp₂ k he hr₀ hr₁ hr₂]
  simp only [add_apply,smul_apply,
    inner_add_right,inner_smul_right,weightedFiberAnnihilationForm_apply]
  ring

/-- The same coefficient linearity after the original norm UV limits. -/
theorem weightedFiberSingularAnnihilationForm_weightCombination
    (ht₀ : ∀ n x K, m₀ n (configurationShift (n+1) x K)=m₀ n K)
    (ht₁ : ∀ n x K, m₁ n (configurationShift (n+1) x K)=m₁ n K)
    (ht₂ : ∀ n x K, m₂ n (configurationShift (n+1) x K)=m₂ n K) (c : ℝ) :
    weightedFiberSingularAnnihilationForm m₀ hm₀ hr₀ hb₀ hp₀ B ht₀ α ha c =
      k • weightedFiberSingularAnnihilationForm m₁ hm₁ hr₁ hb₁ hp₁ B ht₁ α ha c+
        weightedFiberSingularAnnihilationForm m₂ hm₂ hr₂ hb₂ hp₂ B ht₂ α ha c := by
  have h₀ := weightedFiberSingularAnnihilationForm_nat_tendsto m₀ hm₀ hr₀ hb₀ hp₀ B ht₀ α ha c
  have h₁ := weightedFiberSingularAnnihilationForm_nat_tendsto m₁ hm₁ hr₁ hb₁ hp₁ B ht₁ α ha c
  have h₂ := weightedFiberSingularAnnihilationForm_nat_tendsto m₂ hm₂ hr₂ hb₂ hp₂ B ht₂ α ha c
  have hfinite (n : ℕ) : weightedFiberCutoffForm m₀ hm₀ hr₀ hb₀ hp₀ B α ha c (positiveNatCutoff n) =
      k • weightedFiberCutoffForm m₁ hm₁ hr₁ hb₁ hp₁ B α ha c (positiveNatCutoff n)+
        weightedFiberCutoffForm m₂ hm₂ hr₂ hb₂ hp₂ B α ha c (positiveNatCutoff n) :=
    weightedFiberAnnihilationForm_weightCombination m₀ m₁ m₂ hm₀ hm₁ hm₂ hb₀ hb₁ hb₂ hp₀ hp₁ hp₂ k he
      hr₀ hr₁ hr₂ B α ha _
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  have h₀v := ((boundedFormEvaluation_continuous u v).tendsto _).comp h₀
  have h₁v := ((boundedFormEvaluation_continuous u v).tendsto _).comp h₁
  have h₂v := ((boundedFormEvaluation_continuous u v).tendsto _).comp h₂
  have hsum := (h₁v.const_mul k).add h₂v
  have hpoint (n : ℕ) := congrArg (fun F : BoundedForm (AlphaMomentumNumberGraph B α) => F u v) (hfinite n)
  have hpoint' (n : ℕ) : weightedFiberCutoffForm m₀ hm₀ hr₀ hb₀ hp₀ B α ha c (positiveNatCutoff n) u v =
      k*weightedFiberCutoffForm m₁ hm₁ hr₁ hb₁ hp₁ B α ha c (positiveNatCutoff n) u v+
        weightedFiberCutoffForm m₂ hm₂ hr₂ hb₂ hp₂ B α ha c (positiveNatCutoff n) u v := by
    simpa only [add_apply,smul_apply,smul_eq_mul] using hpoint n
  exact tendsto_nhds_unique (h₀v.congr' (Eventually.of_forall hpoint')) hsum

end Spatial.Bosons

end
end
