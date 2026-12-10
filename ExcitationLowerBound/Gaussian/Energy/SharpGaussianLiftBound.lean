import ExcitationLowerBound.Gaussian.Energy.AddedWeightCutoffWeyl
import ExcitationLowerBound.Gaussian.Energy.FiberWeightLinearCombination
import ExcitationLowerBound.Gaussian.Energy.GaussianLiftDisplacedControl
import ExcitationLowerBound.Gaussian.Energy.JointConfigurationResponse
import ExcitationLowerBound.Tube.Partition.PhysicalFiberGraphWindowBound
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Hessian.Covariance
import StrongCoupling.Spatial.Analysis.SmoothTestDensity

/-!
# Sharp Gaussian Lift Bound
-/

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators

/-- Exact original singular weighted transfer; its error is the actual lost
Gaussian weight, rather than a new operator with an assumed remainder bound. -/
theorem gaussianLift_weighted_singular_transfer {J : Type*} (B : HilbertBasis J ℂ OneBoson)
    (α δ : ℝ) (ha : 1 ≤ α) (hδ : δ ≤ centerLiftTubeRadius)
    (hsmall : (α^2)⁻¹ < collectiveCenterWorkingRadius/4)
    (u : centerTubeFockSpace α δ) (hu : u.val ∈ (jointMomentumNumber B).domain)
    (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
    (r : ℝ) (hr : 0 ≤ r) (hb : ∀ n K, ‖m n K‖ ≤ r)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
      m n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m n K)
    (ht : ∀ n x K, m n (configurationShift (n+1) x K)=m n K)
    (s : ℝ) (hs : 0 ≤ s) (hbs : ∀ n K, ‖gaussianLiftLostWeight α m n K‖ ≤ s) (c : ℝ) :
    let hα : 0 < α := lt_of_lt_of_le zero_lt_one ha
    let Ψ := gaussianLiftFormInput B α δ hα hδ u hu
    let T := alphaFullFormGraphMap α (ne_of_gt hα)
    let U := fiberPhysicalGraphLift B α ha ⟨u.val,hu⟩
    weightedFiberSingularAnnihilationForm m hm hr (fun n => ae_of_all _ (hb n)) hp B ht α ha c U U =
      weightedFullAlphaSingularAnnihilationForm m hm hr (fun n => ae_of_all _ (hb n)) hp α ha c (T Ψ) (T Ψ)+
      weightedFiberSingularAnnihilationForm (gaussianLiftLostWeight α m)
        (gaussianLiftLostWeight_measurable α m hm) hs (fun n => ae_of_all _ (hbs n))
        (gaussianLiftLostWeight_permutation α m hp) B (gaussianLiftLostWeight_translation α hsmall m ht)
        α ha c U U := by
  let hα : 0 < α := lt_of_lt_of_le zero_lt_one ha
  let U := fiberPhysicalGraphLift B α ha ⟨u.val,hu⟩
  obtain ⟨N,hcut⟩ := centerTubeFockSpace_exists_cutoff α δ hα u
  have hoverlap := gaussianLift_weighted_singular_identity B α δ ha hδ hsmall u hu m hm r hr hb hp ht c N hcut
  have hlin := weightedFiberSingularAnnihilationForm_weightCombination
    m (gaussianLiftAdjustedWeight α m) (gaussianLiftLostWeight α m)
    hm (gaussianLiftAdjustedWeight_measurable α m hm) (gaussianLiftLostWeight_measurable α m hm)
    (fun n => ae_of_all _ (hb n)) (fun n => ae_of_all _ (gaussianLiftAdjustedWeight_bound α m r hb n))
    (fun n => ae_of_all _ (hbs n)) hp (gaussianLiftAdjustedWeight_permutation α m hp)
    (gaussianLiftLostWeight_permutation α m hp) (1:ℂ) (gaussianLiftLostWeight_decomposition α m)
    hr hr hs B α ha ht (gaussianLiftAdjustedWeight_translation α hsmall m ht)
    (gaussianLiftLostWeight_translation α hsmall m ht) c
  have heval := congrArg (fun F : BoundedForm (AlphaMomentumNumberGraph B α) => F U U) hlin
  dsimp only
  rw [hoverlap]
  simpa only [one_smul,add_apply] using heval

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators

/-- Uniform source transfer cost for every actual bounded invariant weight,
using the original fiber energy graph bound. -/
theorem exists_gaussianLift_weightedTransfer_bound {J : Type*} (B : HilbertBasis J ℂ OneBoson) (D : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α δ : ℝ) (ha : 1 ≤ α) (hδ : δ ≤ centerLiftTubeRadius)
      (hsmall : (α^2)⁻¹ < collectiveCenterWorkingRadius/4)
      (u : centerTubeFockSpace α δ) (hu : u.val ∈ (jointMomentumNumber B).domain),
      ‖u.val‖=1 → (zeroMomentumPhysicalForm B α ha ⟨u.val,hu⟩ ⟨u.val,hu⟩).re ≤ D →
      ∀ (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
        (r : ℝ) (hr : 0 ≤ r) (hb : ∀ n K, ‖m n K‖ ≤ r)
        (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
          m n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m n K)
        (ht : ∀ n x K, m n (configurationShift (n+1) x K)=m n K),
      let hα : 0 < α := lt_of_lt_of_le zero_lt_one ha
      let Ψ := gaussianLiftFormInput B α δ hα hδ u hu
      let T := alphaFullFormGraphMap α (ne_of_gt hα)
      let U := fiberPhysicalGraphLift B α ha ⟨u.val,hu⟩
      |(weightedFiberSingularAnnihilationForm m hm hr (fun n => ae_of_all _ (hb n)) hp B ht α ha
          (dilationAmplitude (2*Real.pi)) U U).re-
        (weightedFullAlphaSingularAnnihilationForm m hm hr (fun n => ae_of_all _ (hb n)) hp α ha
          (dilationAmplitude (2*Real.pi)) (T Ψ) (T Ψ)).re| ≤ C*r*α⁻¹^2 := by
  obtain ⟨R,hR,hbound⟩ := exists_gaussianLiftLostWeight_bound
  let cv := dilationAmplitude (2*Real.pi)
  let F := weightedPhysicalFieldConstant cv
  let M := physicalFiberGraphWindowConstant B D
  have hF : 0 < F := weightedPhysicalFieldConstant_pos cv
  have hM : 0 < M := physicalFiberGraphWindowConstant_pos B D
  refine ⟨2*F*R*M,by positivity,?_⟩
  intro α δ ha hδ hsmall u hu hunit henergy m hm r hr hb hp ht
  let U := fiberPhysicalGraphLift B α ha ⟨u.val,hu⟩
  let s := r*R*α⁻¹^2
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  have hsmall' : α⁻¹^2 < collectiveCenterWorkingRadius/4 := by simpa only [inv_pow] using hsmall
  have hbs : ∀ n K, ‖gaussianLiftLostWeight α m n K‖ ≤ s := hbound α r ha hsmall' m hb
  have he := gaussianLift_weighted_singular_transfer B α δ ha hδ hsmall u hu m hm r hr hb hp ht s hs hbs cv
  have hz := weightedFiberSingularAnnihilationForm_alphaGraph_bound (gaussianLiftLostWeight α m)
    (gaussianLiftLostWeight_measurable α m hm) hs (fun n => ae_of_all _ (hbs n))
    (gaussianLiftLostWeight_permutation α m hp) B (gaussianLiftLostWeight_translation α hsmall m ht) α ha cv U
  have hU : ‖U‖^2 ≤ M := physicalFiberGraph_window_bound B D α ha ⟨u.val,hu⟩ hunit henergy
  dsimp only
  rw [he,Complex.add_re,add_sub_cancel_left]
  calc
    _ ≤ ‖weightedFiberSingularAnnihilationForm (gaussianLiftLostWeight α m)
        (gaussianLiftLostWeight_measurable α m hm) hs (fun n => ae_of_all _ (hbs n))
        (gaussianLiftLostWeight_permutation α m hp) B (gaussianLiftLostWeight_translation α hsmall m ht) α ha cv U U‖ :=
      Complex.abs_re_le_norm _
    _ ≤ 2*F*s*‖U‖^2 := hz
    _ ≤ 2*F*s*M := mul_le_mul_of_nonneg_left hU (by positivity)
    _ = _ := by dsimp only [s]; ring

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

/-- A fixed coupling threshold for the literal source increment condition. -/
def gaussianLiftScoreSmallnessThreshold : ℝ := max 1 (8/collectiveCenterWorkingRadius)

theorem gaussianLiftScoreSmallnessThreshold_one : 1 ≤ gaussianLiftScoreSmallnessThreshold := le_max_left _ _

theorem gaussianLiftScoreSmallness (α : ℝ) (ha : 1 ≤ α)
    (hα : gaussianLiftScoreSmallnessThreshold ≤ α) :
    (α^2)⁻¹ < collectiveCenterWorkingRadius/4 := by
  have hr := collectiveCenterWorkingRadius_pos
  have hp : 0 < α := lt_of_lt_of_le zero_lt_one ha
  have hlarge : 8/collectiveCenterWorkingRadius ≤ α := (le_max_right _ _).trans hα
  have hprod : 8 ≤ α*collectiveCenterWorkingRadius := (div_le_iff₀ hr).mp hlarge
  have hinv : α⁻¹ ≤ collectiveCenterWorkingRadius/8 := (inv_le_comm₀ hp (by positivity : 0 < collectiveCenterWorkingRadius/8)).mpr (by
      rw [inv_div]
      exact hlarge)
  have hunit : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
  have hsq : α⁻¹^2 ≤ α⁻¹ := by nlinarith only [hunit,inv_nonneg.mpr hp.le]
  rw [← inv_pow]
  exact (hsq.trans hinv).trans_lt (by linarith only [hr])

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators

/-- Literal source I_alpha, on the original alpha-weighted zero-fiber graph. -/
def weightedInteractionValue {J : Type*} (B : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (ha : 1 ≤ α) (hsmall : (α^2)⁻¹ < collectiveCenterWorkingRadius/4)
    (u : (jointMomentumNumber B).domain) : ℝ :=
  (gaussianLiftScoreSingularForm B α ha hsmall
    (fiberPhysicalGraphLift B α ha u) (fiberPhysicalGraphLift B α ha u)).re

/-- Weighted-evaluation: the original score-weighted singular
fiber interaction converges to the calibrated reference with rate alpha^-1/58.
All constants and the tube/coupling thresholds precede every original state. -/
theorem weightedInteractionEvaluation {J : Type*} (B : HilbertBasis J ℂ OneBoson) (D₀ : ℝ) :
    ∃ ε A C : ℝ, 0 < ε ∧ ε ≤ centerLiftTubeRadius ∧ 1 ≤ A ∧ 0 < C ∧
      ∀ (α δ : ℝ) (ha : 1 ≤ α) (hα : A ≤ α),
      ∃ hsmall : (α^2)⁻¹ < collectiveCenterWorkingRadius/4,
      ∀ (hδ : δ ≤ centerLiftTubeRadius), δ ≤ ε →
      ∀ (u : centerTubeFockSpace α δ) (hu : u.val ∈ (jointMomentumNumber B).domain),
      ‖u.val‖=1 →
      (zeroMomentumPhysicalForm B α ha ⟨u.val,hu⟩ ⟨u.val,hu⟩).re ≤ StrongCoupling.Pekar.massEnergy 1+D₀*α⁻¹^2 →
      |weightedInteractionValue B α ha hsmall ⟨u.val,hu⟩-
        3/(4*StrongCoupling.Pekar.fieldTranslationGramConstant)| ≤ C*α^(-(1:ℝ)/58) := by
  obtain ⟨ε,A₀,K,hε,hεtube,hA₀,hK,hfull⟩ := exists_gaussianLift_fullScoreEvaluation B D₀
  let D := StrongCoupling.Pekar.massEnergy 1+|D₀|
  obtain ⟨T,hT,htransfer⟩ := exists_gaussianLift_weightedTransfer_bound B D
  let R := gaussianLiftScoreFieldBound
  have hR : 0 ≤ R := gaussianLiftScoreFieldBound_nonneg
  let A := max A₀ gaussianLiftScoreSmallnessThreshold
  let C := T*R+K+1
  refine ⟨ε,A,C,hε,hεtube,hA₀.trans (le_max_left _ _),by dsimp only [C]; positivity,?_⟩
  intro α δ ha hα
  have hsmall := gaussianLiftScoreSmallness α ha ((le_max_right _ _).trans hα)
  refine ⟨hsmall,?_⟩
  intro hδ hδε u hu hunit henergy
  let Ψ := gaussianLiftFormInput B α δ (lt_of_lt_of_le zero_lt_one ha) hδ u hu
  let V := alphaFullFormGraphMap α (by linarith : α ≠ 0) Ψ
  let z := weightedFullAlphaSingularAnnihilationForm (gaussianLiftScoreFieldWeight α)
    (gaussianLiftScoreFieldWeight_measurable α) gaussianLiftScoreFieldBound_nonneg
    (fun n => ae_of_all _ (gaussianLiftScoreFieldWeight_bound α n))
    (gaussianLiftScoreFieldWeight_permutation α) α ha (dilationAmplitude (2*Real.pi)) V V
  have hp : 0 < α := lt_of_lt_of_le zero_lt_one ha
  have hinv : α⁻¹^2 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hp.le) (inv_le_one_of_one_le₀ ha)
  have hD₀ : D₀*α⁻¹^2 ≤ |D₀| := by
    calc
      _ ≤ |D₀| *α⁻¹^2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ |D₀| *1 := mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
      _ = _ := mul_one _
  have hwindow : (zeroMomentumPhysicalForm B α ha ⟨u.val,hu⟩ ⟨u.val,hu⟩).re ≤ D := by
    dsimp only [D]
    linarith only [henergy,hD₀]
  have ht := htransfer α δ ha hδ hsmall u hu hunit hwindow
    (gaussianLiftScoreFieldWeight α) (gaussianLiftScoreFieldWeight_measurable α) R hR
    (gaussianLiftScoreFieldWeight_bound α) (gaussianLiftScoreFieldWeight_permutation α)
    (gaussianLiftScoreFieldWeight_translation α hsmall)
  have hf := hfull α δ ha ((le_max_left _ _).trans hα) hδ hδε u hu hunit henergy
  have hreal : |z.re-3/(4*StrongCoupling.Pekar.fieldTranslationGramConstant)| ≤ K*α^(-(1:ℝ)/58) := by
    have hh := (Complex.abs_re_le_norm
      (z-((3/(4*StrongCoupling.Pekar.fieldTranslationGramConstant) : ℝ) : ℂ))).trans hf
    simpa only [Complex.sub_re,Complex.ofReal_re] using hh
  have hrate : α⁻¹^2 ≤ α^(-(1:ℝ)/58) := by
    rw [← Real.rpow_neg_one,← Real.rpow_natCast,← Real.rpow_mul hp.le]
    exact Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
  have ht' : |weightedInteractionValue B α ha hsmall ⟨u.val,hu⟩-z.re| ≤ T*R*α^(-(1:ℝ)/58) :=
    ht.trans (mul_le_mul_of_nonneg_left hrate (mul_nonneg hT.le hR))
  exact (abs_sub_le _ z.re _).trans ((add_le_add ht' hreal).trans (by
    dsimp only [C]
    nlinarith only [Real.rpow_nonneg hp.le (-(1:ℝ)/58)]))

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators

/-- Source weighted cost: original physical energy difference equals the
literal leading score term up to the native alpha^-4 remainder. -/
theorem exists_gaussianLift_weightedCost {J : Type*} (B : HilbertBasis J ℂ OneBoson) (D : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α δ : ℝ) (ha : 1 ≤ α) (hδ : δ ≤ centerLiftTubeRadius)
      (hsmall : (α^2)⁻¹ < collectiveCenterWorkingRadius/4)
      (u : centerTubeFockSpace α δ) (hu : u.val ∈ (jointMomentumNumber B).domain),
      ‖u.val‖=1 → (zeroMomentumPhysicalForm B α ha ⟨u.val,hu⟩ ⟨u.val,hu⟩).re ≤ D →
      let Ψ := gaussianLiftFormInput B α δ (lt_of_lt_of_le zero_lt_one ha) hδ u hu
      |(fullSpacePhysicalForm α ha (show freeFormOperator.domain from Ψ)
          (show freeFormOperator.domain from Ψ)).re-
        (zeroMomentumPhysicalForm B α ha ⟨u.val,hu⟩ ⟨u.val,hu⟩).re-
        StrongCoupling.Pekar.fieldTranslationGramConstant*α⁻¹^2*weightedInteractionValue B α ha hsmall ⟨u.val,hu⟩| ≤ C*α⁻¹^4 := by
  obtain ⟨S,R,hS,hR,hweights⟩ := exists_gaussianLiftScoreRemainderFieldWeight_bounds
  let cv := dilationAmplitude (2*Real.pi)
  let F := weightedPhysicalFieldConstant cv
  let M := physicalFiberGraphWindowConstant B D
  have hF : 0 < F := weightedPhysicalFieldConstant_pos cv
  have hM : 0 < M := physicalFiberGraphWindowConstant_pos B D
  refine ⟨4*F*R*M,by positivity,?_⟩
  intro α δ ha hδ hsmall u hu hunit henergy
  let U := fiberPhysicalGraphLift B α ha ⟨u.val,hu⟩
  let s := R*α⁻¹^4
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  have hsmall' : α⁻¹^2 < collectiveCenterWorkingRadius/4 := by simpa only [inv_pow] using hsmall
  have hb : ∀ n K, ‖gaussianLiftRemainderFieldWeight α n K‖ ≤ s :=
    fun n K => (hweights α ha hsmall' n K).2
  have hlin := weightedFiberSingularAnnihilationForm_weightCombination
    (gaussianLiftOverlapFieldWeight α) (gaussianLiftScoreFieldWeight α) (gaussianLiftRemainderFieldWeight α)
    (gaussianLiftOverlapFieldWeight_measurable α) (gaussianLiftScoreFieldWeight_measurable α)
    (gaussianLiftRemainderFieldWeight_measurable α)
    (fun n => ae_of_all _ (gaussianLiftOverlapFieldWeight_unit_bound α n))
    (fun n => ae_of_all _ (gaussianLiftScoreFieldWeight_bound α n)) (fun n => ae_of_all _ (hb n))
    (gaussianLiftOverlapFieldWeight_permutation α) (gaussianLiftScoreFieldWeight_permutation α)
    (gaussianLiftRemainderFieldWeight_permutation α)
    (((StrongCoupling.Pekar.fieldTranslationGramConstant/(2*α^2) : ℝ) : ℂ))
    (gaussianLiftOverlapFieldWeight_decomposition α)
    (by norm_num : (0:ℝ) ≤ 1) gaussianLiftScoreFieldBound_nonneg hs B α ha
    (gaussianLiftOverlapFieldWeight_translation α hsmall) (gaussianLiftScoreFieldWeight_translation α hsmall)
    (gaussianLiftRemainderFieldWeight_translation α hsmall) cv
  have heval := congrArg (fun F : BoundedForm (AlphaMomentumNumberGraph B α) => F U U) hlin
  simp only [add_apply,smul_apply,smul_eq_mul] at heval
  have hr := weightedFiberSingularAnnihilationForm_alphaGraph_bound (gaussianLiftRemainderFieldWeight α)
    (gaussianLiftRemainderFieldWeight_measurable α) hs (fun n => ae_of_all _ (hb n))
    (gaussianLiftRemainderFieldWeight_permutation α) B (gaussianLiftRemainderFieldWeight_translation α hsmall)
    α ha cv U
  have hU := physicalFiberGraph_window_bound B D α ha ⟨u.val,hu⟩ hunit henergy
  have hrem := hr.trans (mul_le_mul_of_nonneg_left hU (by positivity))
  dsimp only
  rw [gaussianLift_physical_interaction_difference B α δ ha hδ hsmall u hu,heval,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hk : 2*(StrongCoupling.Pekar.fieldTranslationGramConstant/(2*α^2))=StrongCoupling.Pekar.fieldTranslationGramConstant*α⁻¹^2 := by
    rw [div_eq_mul_inv,mul_inv,← inv_pow]
    ring
  change |2*(StrongCoupling.Pekar.fieldTranslationGramConstant/(2*α^2)*_+_)-
    StrongCoupling.Pekar.fieldTranslationGramConstant*α⁻¹^2*_| ≤ _
  unfold weightedInteractionValue gaussianLiftScoreSingularForm
  rw [mul_add,← mul_assoc,hk,add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hrem) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by dsimp only [s,F,M]; ring)

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators

/-- Sharp lift: the original full/fiber physical energy cost is
3/(4 alpha^2), with the exact source remainder exponent 2+1/58. -/
theorem sharpGaussianLiftBound {J : Type*} (B : HilbertBasis J ℂ OneBoson) (D₀ : ℝ) :
    ∃ ε A C : ℝ, 0 < ε ∧ ε ≤ centerLiftTubeRadius ∧ 1 ≤ A ∧ 0 < C ∧
      ∀ (α δ : ℝ) (ha : 1 ≤ α), A ≤ α → (hδ : δ ≤ centerLiftTubeRadius) → δ ≤ ε →
      ∀ (u : centerTubeFockSpace α δ) (hu : u.val ∈ (jointMomentumNumber B).domain),
      ‖u.val‖=1 →
      (zeroMomentumPhysicalForm B α ha ⟨u.val,hu⟩ ⟨u.val,hu⟩).re ≤ StrongCoupling.Pekar.massEnergy 1+D₀*α⁻¹^2 →
      let Ψ := gaussianLiftFormInput B α δ (lt_of_lt_of_le zero_lt_one ha) hδ u hu
      |(fullSpacePhysicalForm α ha (show freeFormOperator.domain from Ψ)
          (show freeFormOperator.domain from Ψ)).re-
        (zeroMomentumPhysicalForm B α ha ⟨u.val,hu⟩ ⟨u.val,hu⟩).re-3/(4*α^2)| ≤ C*α^(-(2:ℝ)-(1:ℝ)/58) := by
  obtain ⟨ε,A,K,hε,hεtube,hA,hK,hevaluation⟩ := weightedInteractionEvaluation B D₀
  let D := StrongCoupling.Pekar.massEnergy 1+|D₀|
  obtain ⟨R,hR,hcost⟩ := exists_gaussianLift_weightedCost B D
  let G := StrongCoupling.Pekar.fieldTranslationGramConstant
  have hG : 0 < G := StrongCoupling.Pekar.fieldTranslationGramConstant_pos
  let C := R+G*K+1
  refine ⟨ε,A,C,hε,hεtube,hA,by dsimp only [C]; positivity,?_⟩
  intro α δ ha hα hδ hδε u hu hunit henergy
  obtain ⟨hsmall,hvalue⟩ := hevaluation α δ ha hα
  have hv := hvalue hδ hδε u hu hunit henergy
  have hp : 0 < α := lt_of_lt_of_le zero_lt_one ha
  have hi2 : α⁻¹^2 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hp.le) (inv_le_one_of_one_le₀ ha)
  have hD₀ : D₀*α⁻¹^2 ≤ |D₀| := by
    calc
      _ ≤ |D₀| *α⁻¹^2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ |D₀| *1 := mul_le_mul_of_nonneg_left hi2 (abs_nonneg _)
      _ = _ := mul_one _
  have hwindow : (zeroMomentumPhysicalForm B α ha ⟨u.val,hu⟩ ⟨u.val,hu⟩).re ≤ D := by
    dsimp only [D]
    linarith only [henergy,hD₀]
  have hc := hcost α δ ha hδ hsmall u hu hunit hwindow
  let I := weightedInteractionValue B α ha hsmall ⟨u.val,hu⟩
  have hcoef : G*α⁻¹^2*(3/(4*G))=3/(4*α^2) := by
    field_simp [ne_of_gt hG,ne_of_gt hp]

  have hlead : |G*α⁻¹^2*I-3/(4*α^2)| ≤ G*K*α^(-(2:ℝ)-(1:ℝ)/58) := by
    rw [← hcoef,← mul_sub,abs_mul,abs_of_nonneg (mul_nonneg hG.le (sq_nonneg _))]
    have hh := mul_le_mul_of_nonneg_left hv (mul_nonneg hG.le (sq_nonneg α⁻¹))
    have he : G*α⁻¹^2*(K*α^(-(1:ℝ)/58))=G*K*α^(-(2:ℝ)-(1:ℝ)/58) := by
      have hneg : -(1:ℝ)/58 = -((1:ℝ)/58) := by ring
      rw [hneg]
      simp only [Real.rpow_sub hp,Real.rpow_neg hp.le,Real.rpow_two,inv_pow,div_eq_mul_inv]
      ring
    exact hh.trans_eq he
  have hrate : α⁻¹^4 ≤ α^(-(2:ℝ)-(1:ℝ)/58) := by
    rw [← Real.rpow_neg_one,← Real.rpow_natCast,← Real.rpow_mul hp.le]
    exact Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
  have hr := hc.trans (mul_le_mul_of_nonneg_left hrate hR.le)
  dsimp only at hr ⊢
  exact (abs_sub_le _ (G*α⁻¹^2*I) _).trans ((add_le_add hr hlead).trans (by
    dsimp only [C]
    nlinarith only [Real.rpow_nonneg hp.le (-(2:ℝ)-(1:ℝ)/58)]))

end Spatial.Analysis

end
end
