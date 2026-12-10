import ExcitationLowerBound.Center.Geometry.CollectiveCenterCenteredBound
import ExcitationLowerBound.Ground.Displacement.CenterLiftGaussianThirdMoment
import ExcitationLowerBound.Ground.Displacement.CenteredScoreGaussianAlphaError
import ExcitationLowerBound.Ground.Displacement.L2TranslationPeriods
import ExcitationLowerBound.Ground.Displacement.UnshiftedBornMomentTransfer
import ExcitationLowerBound.Ground.Displacement.GaussianLiftScoreObservable
import ExcitationLowerBound.Ground.Displacement.PekarScoreHessianNorm
import ExcitationLowerBound.Ground.Displacement.RealGaussianMomentRatios
import ExcitationLowerBound.Tube.Partition.FiberDensityPartitionCutoff
import StrongCoupling.Classical.Hessian.Covariance
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Basic

/-!
# Fiber Polynomial Gaussian Bound
-/

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- The literal lifted score/response-trace identity, with an error constant
chosen before every original tube-space unit vector and coupling. -/
theorem exists_gaussianLift_score_trace_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (α δ : ℝ) (hα : 1 ≤ α), δ ≤ centerLiftTubeRadius →
      ∀ u : centerTubeFockSpace α δ, ‖u.val‖=1 →
      |(∫ c, jointConfigurationScoreSquared α c
        ∂jointConfigurationMeasure (centerGaussianLiftAlpha α (lt_of_lt_of_le zero_lt_one hα) δ u))-
        (centerLiftWidthSquared α/2)*(∫ c, fiberResponseTrace α c ∂fiberConfigurationMeasure u.val)|
          ≤ C*α⁻¹^3 := by
  obtain ⟨C,hC,hbound⟩ := exists_fiberGaussianScoreIntegral_trace_error
  refine ⟨C,hC,?_⟩
  intro α δ hα hδ u hunit
  rw [(gaussianLift_score_integral α δ hα hδ u).2]
  simpa only [hunit,one_pow,mul_one] using (hbound α δ u.val hα hδ u.property).2

/-- Coarse source score bound on the actual lifted Born law. -/
theorem exists_gaussianLift_score_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (α δ : ℝ) (hα : 1 ≤ α), δ ≤ centerLiftTubeRadius →
      ∀ u : centerTubeFockSpace α δ, ‖u.val‖=1 →
      (∫ c, jointConfigurationScoreSquared α c
        ∂jointConfigurationMeasure (centerGaussianLiftAlpha α (lt_of_lt_of_le zero_lt_one hα) δ u)) ≤ C*α⁻¹^2 := by
  obtain ⟨E,hE,herror⟩ := exists_gaussianLift_score_trace_bound
  obtain ⟨T,hT,htrace⟩ := exists_fiberResponseTrace_bound
  let k : ℝ := (2*StrongCoupling.Pekar.fieldTranslationGramConstant)⁻¹/2
  have hk : 0 ≤ k := by
    have hG := StrongCoupling.Pekar.fieldTranslationGramConstant_pos
    dsimp only [k]
    positivity
  refine ⟨E+k*T+1,by positivity,?_⟩
  intro α δ hα hδ u hunit
  have he := (le_abs_self _).trans (herror α δ hα hδ u hunit)
  have ht : (∫ c, fiberResponseTrace α c ∂fiberConfigurationMeasure u.val) ≤ T := by
    simpa only [hunit,one_pow,mul_one] using (htrace α δ u.val hδ u.property).2
  have hw : centerLiftWidthSquared α/2 = k*α⁻¹^2 := by
    rw [centerLiftWidthSquared_factor]
    dsimp only [k]
    ring
  have hp : α⁻¹^3 ≤ α⁻¹^2 := by
    calc
      _ = α⁻¹^2*α⁻¹ := by ring
      _ ≤ α⁻¹^2*1 := mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hα) (sq_nonneg _)
      _ = _ := mul_one _
  have ht' := mul_le_mul_of_nonneg_left ht (mul_nonneg hk (sq_nonneg α⁻¹))
  have he' := mul_le_mul_of_nonneg_left hp hE.le
  rw [hw] at he
  nlinarith only [he,ht',he',sq_nonneg α⁻¹]

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

theorem pekarCenteringPolynomial_radial_majorant
    (lam γ L D r : ℝ) (hlam : 0 ≤ lam) (hγ : 0 ≤ γ) (hL : 0 ≤ L)
    (hD : 0 ≤ D) (hr : 0 < r)
    (F : Spatial.EuclideanSpace3 → Spatial.EuclideanSpace3)
    (S : Spatial.EuclideanSpace3 → ℝ)
    (hF : ∀ q, ‖F q‖ ≤ L*‖q‖)
    (hS : ∀ q, |S q-pekarFieldFourthMoment| ≤ D)
    (hlocal : ∀ q, ‖q‖ ≤ r → |S q-pekarFieldFourthMoment| ≤ γ)
    (q : Spatial.EuclideanSpace3) :
    max (pekarCenteringPolynomial lam γ (F q) (S q)) 0 ≤
      (L^2+lam*D^4/r^2)*‖q‖^2 := by
  have hscore : ‖F q‖^2 ≤ L^2*‖q‖^2 := by
    have hb := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg q))).mpr (hF q)
    nlinarith only [hb]
  have htail : 0 ≤ lam*D^4/r^2 := by positivity
  by_cases hq : ‖q‖ ≤ r
  · have hp := pekarCenteringPolynomial_local_upper lam γ hlam hγ (F q) (S q) (hlocal q hq)
    apply max_le
    · calc
        _ ≤ ‖F q‖^2 := hp
        _ ≤ L^2*‖q‖^2 := hscore
        _ ≤ _ := by nlinarith only [mul_nonneg htail (sq_nonneg ‖q‖)]
    · positivity
  · have hsq : r^2 ≤ ‖q‖^2 := (sq_le_sq₀ hr.le (norm_nonneg q)).mpr (lt_of_not_ge hq).le
    have hratio : 1 ≤ ‖q‖^2/r^2 := (le_div_iff₀ (sq_pos_of_pos hr)).mpr (by simpa using hsq)
    have htailbound := mul_le_mul_of_nonneg_left hratio (show 0 ≤ lam*D^4 by positivity)
    have hp := pekarCenteringPolynomial_global_upper lam γ ‖F q‖ D hlam (norm_nonneg _) hD (F q) (S q) le_rfl (hS q)
    calc
      _ ≤ ‖F q‖^2+lam*D^4 := hp
      _ ≤ L^2*‖q‖^2+(lam*D^4)*(‖q‖^2/r^2) := add_le_add hscore (by simpa only [mul_one] using htailbound)
      _ = _ := by ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem pekarCenteringPolynomial_gaussian_bound
    (lam γ L D r : ℝ) (hlam : 0 ≤ lam) (hγ : 0 ≤ γ) (hL : 0 ≤ L)
    (hD : 0 ≤ D) (hr : 0 < r)
    (F : Spatial.EuclideanSpace3 → Spatial.EuclideanSpace3)
    (S : Spatial.EuclideanSpace3 → ℝ) (hFc : Continuous F) (hSc : Continuous S)
    (hF : ∀ q, ‖F q‖ ≤ L*‖q‖)
    (hS : ∀ q, |S q-pekarFieldFourthMoment| ≤ D)
    (hlocal : ∀ q, ‖q‖ ≤ r → |S q-pekarFieldFourthMoment| ≤ γ)
    (s : ℝ) (hs : 0 < s) :
    Integrable (fun q => max (pekarCenteringPolynomial lam γ (F q) (S q)) 0*centerLiftGaussian s q^2) volume ∧
    (∫ q, max (pekarCenteringPolynomial lam γ (F q) (S q)) 0*centerLiftGaussian s q^2) ≤
      (L^2+lam*D^4/r^2)*(3*s/2) := by
  let C : ℝ := L^2+lam*D^4/r^2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hc : Continuous (fun q => max (pekarCenteringPolynomial lam γ (F q) (S q)) 0*centerLiftGaussian s q^2) :=
    (((pekarCenteringPolynomial_continuous lam γ).comp (hFc.prodMk hSc)).max continuous_const).mul
      ((centerLiftGaussian_contDiff s).continuous.pow 2)
  have hDint := (centerLiftGaussian_radial_second s hs).1.const_mul C
  have hp (q : Spatial.EuclideanSpace3) :
      max (pekarCenteringPolynomial lam γ (F q) (S q)) 0*centerLiftGaussian s q^2 ≤ C*(‖q‖^2*centerLiftGaussian s q^2) := by
    have hb := mul_le_mul_of_nonneg_right
      (pekarCenteringPolynomial_radial_majorant lam γ L D r hlam hγ hL hD hr F S hF hS hlocal q)
      (sq_nonneg (centerLiftGaussian s q))
    exact hb.trans_eq (by dsimp only [C]; ring)
  have hi : Integrable (fun q => max (pekarCenteringPolynomial lam γ (F q) (S q)) 0*centerLiftGaussian s q^2) volume := by
    apply hDint.mono' hc.aestronglyMeasurable
    filter_upwards [] with q
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (le_max_right _ _) (sq_nonneg _))]
    exact hp q
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ q : Spatial.EuclideanSpace3, C*(‖q‖^2*centerLiftGaussian s q^2) := integral_mono hi hDint hp
    _ = _ := by rw [integral_const_mul,(centerLiftGaussian_radial_second s hs).2]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis

theorem centeredScore_linear_displacement_constant :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
      (q : Spatial.EuclideanSpace3), centerScoreMap ν 0=0 →
      ‖centerScoreMap (translatedProbabilityMeasure q ν) 0‖ ≤ L*ν.real Set.univ*‖q‖ := by
  obtain ⟨L,hL,hbound⟩ := centerResponseOperator_mass_constant
  refine ⟨L,hL,?_⟩
  intro ν hν q hzero
  let := hν
  have hmass : 0 ≤ ν.real Set.univ := measureReal_nonneg
  have hLip : LipschitzWith ⟨L*ν.real Set.univ,mul_nonneg hL hmass⟩ (centerScoreMap ν) := by
    apply lipschitzWith_of_nnNorm_fderiv_le (fun x => (centerScoreMap_hasFDerivAt ν x).differentiableAt)
    intro x
    have hb : ‖fderiv ℝ (centerScoreMap ν) x‖ ≤ L*ν.real Set.univ := by
      rw [centerScoreMap_fderiv,norm_neg]
      exact hbound ν x
    exact_mod_cast hb
  have hb := hLip.dist_le_mul (-q) 0
  rw [hzero,dist_zero_right,dist_zero_right,norm_neg] at hb
  rw [centerScoreMap_translate_origin]
  exact hb

theorem centeredScore_gaussian_second_bound (L M : ℝ) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
    (hbound : ∀ q, ‖centerScoreMap (translatedProbabilityMeasure q ν) 0‖ ≤ L*ν.real Set.univ*‖q‖)
    (hmass : ν.real Set.univ ≤ M) (s : ℝ) (hs : 0 < s) :
    Integrable (fun q : Spatial.EuclideanSpace3 =>
      ‖centerScoreMap (translatedProbabilityMeasure q ν) 0‖^2*centerLiftGaussian s q^2) volume ∧
    (∫ q : Spatial.EuclideanSpace3,
      ‖centerScoreMap (translatedProbabilityMeasure q ν) 0‖^2*centerLiftGaussian s q^2) ≤ (L*M)^2*(3*s/2) := by
  have hc : Continuous (fun q => centerScoreMap (translatedProbabilityMeasure q ν) 0) := by
    have he : (fun q => centerScoreMap (translatedProbabilityMeasure q ν) 0) = fun q => centerScoreMap ν (-q) :=
      funext (centerScoreMap_translate_origin ν)
    rw [he]
    exact (continuous_iff_continuousAt.mpr (fun x => (centerScoreMap_hasFDerivAt ν x).continuousAt)).comp continuous_neg
  have hD := (centerLiftGaussian_radial_second s hs).1.const_mul ((L*M)^2)
  have hp (q : Spatial.EuclideanSpace3) :
      ‖centerScoreMap (translatedProbabilityMeasure q ν) 0‖^2*centerLiftGaussian s q^2 ≤
        (L*M)^2*(‖q‖^2*centerLiftGaussian s q^2) := by
    have hb := (hbound q).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass hL) (norm_nonneg q))
    have hsq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg hL hM) (norm_nonneg q))).mpr hb
    have ht := mul_le_mul_of_nonneg_right hsq (sq_nonneg (centerLiftGaussian s q))
    nlinarith only [ht]
  have hi : Integrable (fun q : Spatial.EuclideanSpace3 =>
      ‖centerScoreMap (translatedProbabilityMeasure q ν) 0‖^2*centerLiftGaussian s q^2) volume := by
    apply hD.mono' ((hc.norm.pow 2).mul ((centerLiftGaussian_contDiff s).continuous.pow 2)).aestronglyMeasurable
    filter_upwards [] with q
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact hp q
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ q : Spatial.EuclideanSpace3, (L*M)^2*(‖q‖^2*centerLiftGaussian s q^2) := integral_mono hi hD hp
    _ = _ := by rw [integral_const_mul,(centerLiftGaussian_radial_second s hs).2]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem centeredMeasure_polynomial_gaussian_constants (C₀ lam γ : ℝ)
    (hC₀ : 0 ≤ C₀) (hlam : 0 ≤ lam) (hγ : 0 < γ) :
    ∃ ε T : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < T ∧
    ∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] (δ s : ℝ),
      0 ≤ δ → δ ≤ ε → 0 < s → centerScoreMap ν 0=0 →
      boundedLipschitzDistance ν (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ≤ C₀*δ →
      Integrable (fun q => max (pekarCenteringPolynomial lam γ
        (centerScoreMap (translatedProbabilityMeasure q ν) 0) (pekarTranslatedOverlap ν q)) 0*
          centerLiftGaussian s q^2) volume ∧
      (∫ q, max (pekarCenteringPolynomial lam γ
        (centerScoreMap (translatedProbabilityMeasure q ν) 0) (pekarTranslatedOverlap ν q)) 0*
          centerLiftGaussian s q^2) ≤ T*s := by
  obtain ⟨K,hK,hlocal⟩ := centeredMeasure_uniform_overlap_expansion C₀ hC₀
  obtain ⟨L,hL,hlinear⟩ := centeredScore_linear_displacement_constant
  obtain ⟨A,hA,hoverlap⟩ := pekarTranslatedOverlap_mass_constant
  let M : ℝ := ‖StrongCoupling.Pekar.centeredField‖^2+C₀
  have hM : 0 ≤ M := add_nonneg (sq_nonneg _) hC₀
  let D : ℝ := A*M+|pekarFieldFourthMoment|
  have hD : 0 ≤ D := add_nonneg (mul_nonneg hA hM) (abs_nonneg _)
  let r : ℝ := min 1 (γ/(4*K))
  have hr : 0 < r := lt_min (by norm_num) (div_pos hγ (by positivity))
  have hrone : r ≤ 1 := min_le_left _ _
  have hKr : 4*K*r ≤ γ := by
    have hb : r*(4*K) ≤ γ := (le_div_iff₀ (by positivity : 0 < 4*K)).mp (min_le_right 1 (γ/(4*K)))
    nlinarith only [hb]
  let H : ℝ := (L*M)^2+lam*D^4/r^2
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  let T : ℝ := 3*H/2+1
  have hT : 0 < T := by dsimp only [T]; positivity
  refine ⟨r,T,hr,hrone,hT,?_⟩
  intro ν hν δ s hδ hδr hs hzero hclose
  let := hν
  have hδone : δ ≤ 1 := hδr.trans hrone
  have hm : ν.real Set.univ ≤ M := finiteMeasure_mass_le_of_reference_BL C₀ δ hC₀ hδone ν hclose
  have hF (q : Spatial.EuclideanSpace3) :
      ‖centerScoreMap (translatedProbabilityMeasure q ν) 0‖ ≤ (L*M)*‖q‖ :=
    (hlinear ν q hzero).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hL) (norm_nonneg q))
  have hS (q : Spatial.EuclideanSpace3) : |pekarTranslatedOverlap ν q-pekarFieldFourthMoment| ≤ D := by
    calc
      _ ≤ |pekarTranslatedOverlap ν q|+|pekarFieldFourthMoment| := abs_sub _ _
      _ ≤ A*M+|pekarFieldFourthMoment| := add_le_add
        ((hoverlap ν q).trans (mul_le_mul_of_nonneg_left hm hA)) le_rfl
  have hsmall (q : Spatial.EuclideanSpace3) (hq : ‖q‖ ≤ r) :
      |pekarTranslatedOverlap ν q-pekarFieldFourthMoment| ≤ γ := by
    have hb := hlocal ν δ q hδ hδone hclose
    change |pekarTranslatedOverlap ν q-pekarFieldFourthMoment| ≤ K*(δ+‖q‖) at hb
    have hsum : K*(δ+‖q‖) ≤ K*(r+r) :=
      mul_le_mul_of_nonneg_left (add_le_add hδr hq) hK.le
    have hKrnon : 0 ≤ K*r := mul_nonneg hK.le hr.le
    linarith only [hb,hsum,hKr,hKrnon]
  have hFc : Continuous (fun q => centerScoreMap (translatedProbabilityMeasure q ν) 0) := by
    have he : (fun q => centerScoreMap (translatedProbabilityMeasure q ν) 0) = fun q => centerScoreMap ν (-q) :=
      funext (centerScoreMap_translate_origin ν)
    rw [he]
    exact (continuous_iff_continuousAt.mpr (fun x => (centerScoreMap_hasFDerivAt ν x).continuousAt)).comp continuous_neg
  obtain ⟨hi,hb⟩ := pekarCenteringPolynomial_gaussian_bound lam γ (L*M) D r hlam hγ.le
    (mul_nonneg hL hM) hD hr _ _ hFc (pekarTranslatedOverlap_continuous ν) hF hS hsmall s hs
  refine ⟨hi,hb.trans ?_⟩
  change H*(3*s/2) ≤ T*s
  have ht : 3*H/2 ≤ T := by dsimp only [T]; linarith
  have hb := mul_le_mul_of_nonneg_right ht hs.le
  nlinarith only [hb]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem exists_centeredEmpiricalPolynomialGaussian_bound (lam γ : ℝ) (hlam : 0 ≤ lam) (hγ : 0 < γ) :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ centerLiftTubeRadius ∧ 0 < C ∧
    ∀ (α : ℝ) (n : ℕ) (Y : Coordinates n), 0 < α →
      Y ∈ empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) ε →
      centeredEmpiricalGaussianPolynomialPositive α (centerLiftWidthSquared α) lam γ Y ≤ C*α⁻¹^2 := by
  obtain ⟨C₀,hC₀,hcenter⟩ := collectiveCenter_centered_BL_constant
  obtain ⟨ε₀,T,hε₀,hεone,hT,hbound⟩ := centeredMeasure_polynomial_gaussian_constants C₀ lam γ hC₀.le hlam hγ
  let ε : ℝ := min ε₀ centerLiftTubeRadius
  have hε : 0 < ε := lt_min hε₀ centerLiftTubeRadius_pos
  have hεsmall : ε ≤ ε₀ := min_le_left _ _
  have hεtube : ε ≤ centerLiftTubeRadius := min_le_right _ _
  let C : ℝ := T*(2*StrongCoupling.Pekar.fieldTranslationGramConstant)⁻¹
  have hC : 0 < C := by dsimp only [C]; exact mul_pos hT (inv_pos.mpr (mul_pos (by norm_num) StrongCoupling.Pekar.fieldTranslationGramConstant_pos))
  refine ⟨ε,C,hε,hεtube,hC,?_⟩
  intro α n Y hα hY
  let ν := scaledEmpiricalConfigurationMeasure α Y
  let : IsFiniteMeasure ν := by unfold ν scaledEmpiricalConfigurationMeasure; infer_instance
  have hclose : boundedLipschitzDistance (centeredEmpiricalConfigurationMeasure α Y)
      (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ≤ C₀*ε :=
    hcenter ν ε hε (hεtube.trans centerLiftTubeRadius_le_full) hY
  have hzero := centeredEmpiricalConfigurationMeasure_score_zero α ε Y hεtube hY
  have hb := (hbound (centeredEmpiricalConfigurationMeasure α Y) ε (centerLiftWidthSquared α)
    hε.le hεsmall (centerLiftWidthSquared_pos α hα) hzero hclose).2
  change centeredEmpiricalGaussianPolynomialPositive α (centerLiftWidthSquared α) lam γ Y ≤ T*centerLiftWidthSquared α at hb
  calc
    _ ≤ T*centerLiftWidthSquared α := hb
    _ = C*α⁻¹^2 := by rw [centerLiftWidthSquared_factor]; dsimp only [C]; ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Integrability retained from the source polynomial Gaussian estimate,
with a single sufficiently small tube fixed before coupling and configurations. -/
theorem exists_centeredEmpiricalPolynomialGaussian_integrable (lam γ : ℝ)
    (hlam : 0 ≤ lam) (hγ : 0 < γ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ centerLiftTubeRadius ∧
      ∀ (α : ℝ) (n : ℕ) (Y : Coordinates n), 0 < α →
        Y ∈ empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) ε →
        Integrable (fun q => max (pekarCenteringPolynomial lam γ
          (centerScoreMap (translatedProbabilityMeasure q (centeredEmpiricalConfigurationMeasure α Y)) 0)
          (pekarTranslatedOverlap (centeredEmpiricalConfigurationMeasure α Y) q)) 0 *
          centerLiftGaussian (centerLiftWidthSquared α) q^2) volume := by
  obtain ⟨C₀,hC₀,hcenter⟩ := collectiveCenter_centered_BL_constant
  obtain ⟨ε₀,T,hε₀,hεone,hT,hbound⟩ := centeredMeasure_polynomial_gaussian_constants C₀ lam γ hC₀.le hlam hγ
  let ε : ℝ := min ε₀ centerLiftTubeRadius
  have hε : 0 < ε := lt_min hε₀ centerLiftTubeRadius_pos
  have hεtube : ε ≤ centerLiftTubeRadius := min_le_right _ _
  refine ⟨ε,hε,hεtube,?_⟩
  intro α n Y hα hY
  let ν := scaledEmpiricalConfigurationMeasure α Y
  let : IsFiniteMeasure ν := by unfold ν scaledEmpiricalConfigurationMeasure; infer_instance
  have hclose : boundedLipschitzDistance (centeredEmpiricalConfigurationMeasure α Y)
      (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ≤ C₀*ε :=
    hcenter ν ε hε (hεtube.trans centerLiftTubeRadius_le_full) hY
  exact (hbound (centeredEmpiricalConfigurationMeasure α Y) ε (centerLiftWidthSquared α)
    hε.le (min_le_left _ _) (centerLiftWidthSquared_pos α hα)
    (centeredEmpiricalConfigurationMeasure_score_zero α ε Y hεtube hY) hclose).1

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

def fiberGaussianPolynomialPositive (α lam γ : ℝ) (c : JointConfiguration) : ℝ :=
  centeredEmpiricalGaussianPolynomialPositive α (centerLiftWidthSquared α) lam γ c.2

theorem measurable_fiberGaussianPolynomialPositive (α lam γ : ℝ) :
    Measurable (fiberGaussianPolynomialPositive α lam γ) :=
  jointConfiguration_measurable _ (fun n =>
    measurable_centeredEmpiricalGaussianPolynomialPositive α (centerLiftWidthSquared α) lam γ n)

theorem exists_fiberPolynomialGaussian_uniform (lam γ : ℝ) (hlam : 0 ≤ lam) (hγ : 0 < γ) :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ centerLiftTubeRadius ∧ 0 < C ∧
    ∀ (α δ : ℝ) (u : BosonicFockSpace), 0 < α → δ ≤ ε → u ∈ centerTubeFockSpace α δ →
      Integrable (fiberGaussianPolynomialPositive α lam γ) (fiberConfigurationMeasure u) ∧
      (∫ c, fiberGaussianPolynomialPositive α lam γ c ∂fiberConfigurationMeasure u) ≤ C*α⁻¹^2*‖u‖^2 := by
  obtain ⟨ε,C,hε,hεtube,hC,hbound⟩ := exists_centeredEmpiricalPolynomialGaussian_bound lam γ hlam hγ
  refine ⟨ε,C,hε,hεtube,hC,?_⟩
  intro α δ u hα hδ hu
  have hAE : ∀ᵐ c ∂fiberConfigurationMeasure u,
      ‖fiberGaussianPolynomialPositive α lam γ c‖ ≤ C*α⁻¹^2 := by
    filter_upwards [fiberConfigurationMeasure_ae_centerTube α δ u hu] with c hc
    have hfull : c.2 ∈ empiricalCenterTube c.1 (Real.toNNReal ((α^2)⁻¹)) ε := lt_of_lt_of_le hc hδ
    change ‖centeredEmpiricalGaussianPolynomialPositive α (centerLiftWidthSquared α) lam γ c.2‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (centeredEmpiricalGaussianPolynomialPositive_nonneg _ _ _ _ _)]
    exact hbound α c.1 c.2 hα hfull
  have hi : Integrable (fiberGaussianPolynomialPositive α lam γ) (fiberConfigurationMeasure u) :=
    (integrable_const (C*α⁻¹^2)).mono'
      (measurable_fiberGaussianPolynomialPositive α lam γ).aestronglyMeasurable hAE
  have hn := norm_integral_le_of_norm_le_const (μ := fiberConfigurationMeasure u)
    (f := fiberGaussianPolynomialPositive α lam γ) hAE
  refine ⟨hi,?_⟩
  have hb : |∫ c, fiberGaussianPolynomialPositive α lam γ c ∂fiberConfigurationMeasure u| ≤ C*α⁻¹^2*‖u‖^2 := by
    simpa only [Real.norm_eq_abs,fiberConfigurationMeasure_mass] using hn
  exact (le_abs_self _).trans hb

theorem exists_fiberPolynomialGaussian_unitSphere (lam γ : ℝ) (hlam : 0 ≤ lam) (hγ : 0 < γ) :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ centerLiftTubeRadius ∧ 0 < C ∧
    ∀ (α δ : ℝ) (u : BosonicFockSpace), 0 < α → δ ≤ ε → u ∈ centerTubeFockSpace α δ → ‖u‖=1 →
      Integrable (fiberGaussianPolynomialPositive α lam γ) (fiberConfigurationMeasure u) ∧
      (∫ c, fiberGaussianPolynomialPositive α lam γ c ∂fiberConfigurationMeasure u) ≤ C*α⁻¹^2 := by
  obtain ⟨ε,C,hε,hεtube,hC,hbound⟩ := exists_fiberPolynomialGaussian_uniform lam γ hlam hγ
  refine ⟨ε,C,hε,hεtube,hC,?_⟩
  intro α δ u hα hδ hu hnorm
  obtain ⟨hi,hb⟩ := hbound α δ u hα hδ hu
  exact ⟨hi,by simpa only [hnorm,one_pow,mul_one] using hb⟩

end Spatial.Analysis

end
end
