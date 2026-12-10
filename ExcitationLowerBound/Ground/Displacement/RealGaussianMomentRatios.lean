import ExcitationLowerBound.Center.Geometry.CollectiveCenterCenteredBound
import ExcitationLowerBound.Center.Measure.CenterLiftObservableTonelli
import ExcitationLowerBound.Center.Measure.CollectiveCenterWorkingRadius
import ExcitationLowerBound.Center.Measure.JointConfigurationIntegrals
import ExcitationLowerBound.Gaussian.Kernel.GaussianAveraging
import ExcitationLowerBound.Gaussian.Kernel.ProductUnitaryDensityMarginal
import ExcitationLowerBound.Ground.Displacement.CenteringDensityObservable
import ExcitationLowerBound.Ground.Displacement.PekarScoreHessianNorm
import ExcitationLowerBound.Tube.Partition.FiberConfigurationLaw
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Basic

/-!
# Real Gaussian Moment Ratios
-/

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

/-- Source small-tube choice before the coupling: the original score squared
and P4 are both bounded by the square of the actual center radius. -/
theorem exists_centeredTube_polynomial_bound (lam : ℝ) (hlam : 0 ≤ lam) :
    ∃ δ a0 C : ℝ, 0 < δ ∧ δ ≤ collectiveCenterWorkingRadius/4 ∧
      0 < a0 ∧ 0 < C ∧ ∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
      (a : ℝ), 0 ≤ a → a ≤ a0 →
      boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ν < δ →
      ‖collectiveCenter ν‖ ≤ a →
      ‖centerScoreMap ν 0‖^2 ≤ C*a^2 ∧
      centeringDensityObservable lam condensationPolynomialGamma ν ≤ C*a^2 := by
  obtain ⟨C0,hC0,hcenter⟩ := collectiveCenter_centered_BL_constant
  obtain ⟨K,hK,hoverlap⟩ := centeredMeasure_uniform_overlap_expansion C0 hC0.le
  obtain ⟨L,hL,hscore⟩ := centerScoreMap_origin_le_collectiveCenter
  let a0 := min 1 (condensationPolynomialGamma/(4*K))
  have ha0 : 0 < a0 := lt_min zero_lt_one (div_pos condensationPolynomialGamma_pos (by positivity))
  let δ := min (collectiveCenterWorkingRadius/4) a0
  have hδ : 0 < δ := lt_min (by exact div_pos collectiveCenterWorkingRadius_pos (by norm_num)) ha0
  have hδR : δ ≤ collectiveCenterWorkingRadius/4 := min_le_left _ _
  have hδa : δ ≤ a0 := min_le_right _ _
  have haone : a0 ≤ 1 := min_le_left _ _
  have hsmall : 4*K*a0 ≤ condensationPolynomialGamma := by
    have h := (le_div_iff₀ (by positivity : 0 < 4*K)).mp
      (min_le_right 1 (condensationPolynomialGamma/(4*K)))
    nlinarith only [h]
  let M := ‖StrongCoupling.Pekar.centeredField‖^2+C0
  have hM : 0 ≤ M := add_nonneg (sq_nonneg _) hC0.le
  let C := (L*M)^2+1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨δ,a0,C,hδ,hδR,ha0,hC,?_⟩
  intro ν hν a ha haa horbit hB
  let := hν
  have hδtube : δ ≤ collectiveCenterTubeRadius := by
    have h := collectiveCenterWorkingRadius_le_tube
    have hp := collectiveCenterWorkingRadius_pos
    linarith only [hδR,h,hp]
  have hTube : ν ∈ collectiveCenterTube := ⟨inferInstance,horbit.trans_le hδtube⟩
  let σ := translatedProbabilityMeasure (-collectiveCenter ν) ν
  have hclose : boundedLipschitzDistance σ (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ≤ C0*δ :=
    hcenter ν δ hδ hδtube horbit
  have hm : ν.real Set.univ ≤ M := by
    have h := finiteMeasure_mass_le_of_reference_BL C0 δ hC0.le (hδa.trans haone) σ hclose
    rw [translatedProbabilityMeasure_real_univ] at h
    exact h
  have hback : translatedProbabilityMeasure (collectiveCenter ν) σ=ν := by
    dsimp only [σ]
    rw [translatedProbabilityMeasure_comp,add_neg_cancel,translatedProbabilityMeasure_zero]
  have hs := hoverlap σ δ (collectiveCenter ν) hδ.le (hδa.trans haone) hclose
  rw [hback] at hs
  have hgap : |(∫ y, pekarFieldSquareValue y ∂ν)-pekarFieldFourthMoment| ≤ condensationPolynomialGamma := by
    have hb := mul_le_mul_of_nonneg_left (add_le_add hδa (hB.trans haa)) hK.le
    change |(∫ y, pekarFieldSquareValue y ∂ν)-pekarFieldFourthMoment| ≤ K*(δ+‖collectiveCenter ν‖) at hs
    nlinarith only [hs,hb,hsmall,mul_nonneg hK.le ha0.le]
  have hf := hscore ν hTube
  have hmass := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hL) (norm_nonneg (collectiveCenter ν))
  have hrad := mul_le_mul_of_nonneg_left hB (mul_nonneg hL hM)
  have hfsmall : ‖centerScoreMap ν 0‖ ≤ (L*M)*a := hf.trans (hmass.trans hrad)
  have hf2 := pow_le_pow_left₀ (norm_nonneg _) hfsmall 2
  have hbound : ‖centerScoreMap ν 0‖^2 ≤ C*a^2 := by
    dsimp only [C]
    nlinarith only [hf2,sq_nonneg a]
  refine ⟨hbound,?_⟩
  exact (pekarCenteringPolynomial_local_upper lam condensationPolynomialGamma hlam
    condensationPolynomialGamma_pos.le _ _ hgap).trans hbound

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Spatial.Analysis
open Spatial.Bosons

/-- Original Born-law averaging under the physical Gaussian lift. The vacuum
and all positive sectors use the retained physical kernels. -/
theorem gaussianLiftBorn_lintegral (s : ℝ) (hs : 0 < s) (α δ : ℝ)
    (u : centerTubeFockSpace α δ) (f : JointConfiguration → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ c, f c ∂jointConfigurationMeasure (centerGaussianLift s hs α δ u)) =
      ∑' n, ∫⁻ Z : Coordinates n, ∫⁻ q : Spatial.EuclideanSpace3,
        f ⟨n,fun i => Z i+(q-collectiveCenter
          (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) Z))⟩ *
        (ENNReal.ofReal (centerLiftGaussian s q^2) *
          ENNReal.ofReal (‖SpatialInteraction.physicalSector n (u.val n) Z‖^2))
        ∂volume ∂sectorMeasure n := by
  rw [jointConfigurationMeasure_lintegral_joint _ f hf]
  apply tsum_congr
  intro n
  rw [centerGaussianLift_joint_kernel]
  exact centerLiftSectorProduct_configuration_tonelli s hs α n (u.val n)
    (fun Y => f ⟨n,Y⟩) (hf.comp (jointConfiguration_sigmaMk_measurable n))

/-- Gaussian averaging of a configuration observable after the source recentering. -/
def gaussianRecenteredObservable (s α : ℝ) (f : JointConfiguration → ℝ≥0∞)
    (c : JointConfiguration) : ℝ≥0∞ :=
  ∫⁻ q : Spatial.EuclideanSpace3,
    f ⟨c.1,fun i => c.2 i+(q-collectiveCenter
      (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) c.2))⟩ *
      ENNReal.ofReal (centerLiftGaussian s q^2)

theorem measurable_gaussianRecenteredObservable (s α : ℝ)
    (f : JointConfiguration → ℝ≥0∞) (hf : Measurable f) :
    Measurable (gaussianRecenteredObservable s α f) := by
  apply jointConfiguration_measurable
  intro n
  have hY : Measurable (fun p : Coordinates n × Spatial.EuclideanSpace3 =>
      fun i => p.1 i+(p.2-collectiveCenter
        (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) p.1))) := by
    apply Measurable.of_eval
    intro i
    exact ((measurable_pi_apply i).comp measurable_fst).add
      (measurable_snd.sub ((measurable_canonicalEmpiricalCenter α n).comp measurable_fst))
  exact (((hf.comp (jointConfiguration_sigmaMk_measurable n)).comp hY).mul
    ((((centerLiftGaussian_contDiff s).continuous.measurable.comp measurable_snd).pow_const 2).ennreal_ofReal)).lintegral_prod_right'

/-- The actual lifted Born law averages against the actual original fiber Born law. -/
theorem gaussianLiftBorn_lintegral_average (s : ℝ) (hs : 0 < s) (α δ : ℝ)
    (u : centerTubeFockSpace α δ) (f : JointConfiguration → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ c, f c ∂jointConfigurationMeasure (centerGaussianLift s hs α δ u)) =
      ∫⁻ c, gaussianRecenteredObservable s α f c ∂fiberConfigurationMeasure u.val := by
  rw [gaussianLiftBorn_lintegral s hs α δ u f hf,
    fiberConfigurationMeasure, lintegral_sum_measure]
  apply tsum_congr
  intro n
  rw [lintegral_map (measurable_gaussianRecenteredObservable s α f hf)
    (jointConfiguration_sigmaMk_measurable n)]
  change _ = ∫⁻ Y, gaussianRecenteredObservable s α f ⟨n,Y⟩
    ∂l2DensityMeasure (sectorMeasure n) (SpatialInteraction.physicalSector n (u.val n))
  have hd := lintegral_withDensity_eq_lintegral_mul (sectorMeasure n)
    (ENNReal.continuous_ofReal.measurable.comp
      ((Lp.stronglyMeasurable (SpatialInteraction.physicalSector n (u.val n))).measurable.norm.pow_const 2))
    ((measurable_gaussianRecenteredObservable s α f hf).comp
      (jointConfiguration_sigmaMk_measurable n))
  have hd' : (∫⁻ Y, gaussianRecenteredObservable s α f ⟨n,Y⟩
      ∂l2DensityMeasure (sectorMeasure n) (SpatialInteraction.physicalSector n (u.val n))) =
      ∫⁻ Y, ENNReal.ofReal (‖SpatialInteraction.physicalSector n (u.val n) Y‖^2) *
        gaussianRecenteredObservable s α f ⟨n,Y⟩ ∂sectorMeasure n := by
    simpa only [l2DensityMeasure, Function.comp_def, Pi.mul_apply] using hd
  rw [hd']
  apply lintegral_congr
  intro Y
  dsimp only [Pi.mul_apply, gaussianRecenteredObservable]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro q
  ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Spatial.Analysis
open Spatial.Bosons

/-- Transfer a nonnegative Gaussian average to the original lifted Born law.
The averaging identity is required only almost everywhere for the original fiber law. -/
theorem gaussianLiftBorn_nonnegative_integral (s : ℝ) (hs : 0 < s) (α δ : ℝ)
    (u : centerTubeFockSpace α δ) (f : JointConfiguration → ℝ)
    (hf : Measurable f) (hpos : ∀ c, 0 ≤ f c)
    (g : JointConfiguration → ℝ) (hg : Integrable g (fiberConfigurationMeasure u.val))
    (hgn : 0 ≤ᵐ[fiberConfigurationMeasure u.val] g)
    (havg : gaussianRecenteredObservable s α (fun c => ENNReal.ofReal (f c)) =ᵐ[fiberConfigurationMeasure u.val]
      fun c => ENNReal.ofReal (g c)) :
    Integrable f (jointConfigurationMeasure (centerGaussianLift s hs α δ u)) ∧
      (∫ c, f c ∂jointConfigurationMeasure (centerGaussianLift s hs α δ u)) =
        ∫ c, g c ∂fiberConfigurationMeasure u.val := by
  have he : (∫⁻ c, ENNReal.ofReal (f c)
      ∂jointConfigurationMeasure (centerGaussianLift s hs α δ u)) =
        ENNReal.ofReal (∫ c, g c ∂fiberConfigurationMeasure u.val) := by
    rw [gaussianLiftBorn_lintegral_average s hs α δ u _ hf.ennreal_ofReal]
    exact (lintegral_congr_ae havg).trans (ofReal_integral_eq_lintegral_ofReal hg hgn).symm
  have hi : Integrable f (jointConfigurationMeasure (centerGaussianLift s hs α δ u)) := by
    refine ⟨hf.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hpos _)]
    rw [he]
    exact ENNReal.ofReal_lt_top
  refine ⟨hi,?_⟩
  have hreal := congrArg ENNReal.toReal
    ((ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hpos)).trans he)
  simpa only [ENNReal.toReal_ofReal (integral_nonneg hpos),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hgn)] using hreal

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

theorem squaredNorm_quadratic_remainder {H : Type*} [NormedAddCommGroup H]
    (u v : H) (a b r : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hd : ‖u-v‖ ≤ a*r^2) (hv : ‖v‖ ≤ b*r) :
    |‖u‖^2-‖v‖^2| ≤ (2*a*b)*r^3+a^2*r^4 := by
  have hnorm : ‖u‖ ≤ ‖u-v‖+‖v‖ := by
    calc
      _ = ‖(u-v)+v‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  have hsum : ‖u‖+‖v‖ ≤ a*r^2+2*b*r := by linarith only [hnorm,hd,hv]
  have hdiff : |‖u‖-‖v‖| ≤ a*r^2 := (abs_norm_sub_norm_le u v).trans hd
  have he : ‖u‖^2-‖v‖^2=(‖u‖-‖v‖)*(‖u‖+‖v‖) := by ring
  rw [he,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg v))]
  calc
    _ ≤ (a*r^2)*(a*r^2+2*b*r) := mul_le_mul hdiff hsum
      (add_nonneg (norm_nonneg u) (norm_nonneg v)) (mul_nonneg ha (sq_nonneg _))
    _ = _ := by ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem centerResponseOperator_mass_constant :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
      (q : Spatial.EuclideanSpace3), ‖centerResponseOperator ν q‖ ≤ L*ν.real Set.univ := by
  obtain ⟨L,hL,hbound⟩ := exists_pekarTranslationScoreVector_fderiv_bound
  refine ⟨L,hL,?_⟩
  intro ν hν q
  let := hν
  exact norm_integral_le_of_norm_le_const (μ := ν) (f := fun y => fderiv ℝ pekarTranslationScoreVector (y-q))
    (C := L) (ae_of_all ν (fun y => hbound (y-q)))

theorem centeredScore_squared_remainder_constant (M : ℝ) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
      (q : Spatial.EuclideanSpace3), ν.real Set.univ ≤ M → centerScoreMap ν 0=0 →
      |‖centerScoreMap (translatedProbabilityMeasure q ν) 0‖^2-‖centerResponseOperator ν 0 q‖^2| ≤
        C*(‖q‖^3+‖q‖^4) := by
  obtain ⟨K,hK,hTaylor⟩ := centeredMeasure_score_translation_quadratic
  obtain ⟨L,hL,hResponse⟩ := centerResponseOperator_mass_constant
  let a : ℝ := K*M
  let b : ℝ := L*M
  have ha : 0 ≤ a := mul_nonneg hK hM
  have hb : 0 ≤ b := mul_nonneg hL hM
  let C : ℝ := 2*a*b+a^2+1
  have hC : 0 < C := by dsimp only [C]; positivity
  have h3 : 2*a*b ≤ C := by dsimp only [C]; nlinarith only [sq_nonneg a]
  have h4 : a^2 ≤ C := by have hab := mul_nonneg ha hb; dsimp only [C]; nlinarith only [hab]
  refine ⟨C,hC,?_⟩
  intro ν hν q hmass hzero
  let := hν
  have hd : ‖centerScoreMap (translatedProbabilityMeasure q ν) 0-centerResponseOperator ν 0 q‖ ≤ a*‖q‖^2 :=
    (hTaylor ν q hzero).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass hK) (sq_nonneg ‖q‖))
  have hv : ‖centerResponseOperator ν 0 q‖ ≤ b*‖q‖ :=
    ((centerResponseOperator ν 0).le_opNorm q).trans
      (mul_le_mul_of_nonneg_right ((hResponse ν 0).trans (mul_le_mul_of_nonneg_left hmass hL)) (norm_nonneg q))
  have ht := squaredNorm_quadratic_remainder (centerScoreMap (translatedProbabilityMeasure q ν) 0)
    (centerResponseOperator ν 0 q) a b ‖q‖ ha hb (norm_nonneg q) hd hv
  calc
    _ ≤ (2*a*b)*‖q‖^3+a^2*‖q‖^4 := ht
    _ ≤ C*‖q‖^3+C*‖q‖^4 := add_le_add (mul_le_mul_of_nonneg_right h3 (by positivity))
      (mul_le_mul_of_nonneg_right h4 (by positivity))
    _ = _ := by ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis

theorem realGaussian_even_moment_integrable (b : ℝ) (hb : 0 < b) (n : ℕ) :
    Integrable (fun x : ℝ => x^(2*n)*Real.exp (-b*x^2)) := by
  have hq : (-1:ℝ) < ((2*n:ℕ):ℝ) :=
    lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)
  have hi := integrable_rpow_mul_exp_neg_mul_sq hb hq
  simpa only [Real.rpow_natCast] using hi

theorem realGaussian_even_moment_gamma (b : ℝ) (hb : 0 < b) (n : ℕ) :
    (∫ x : ℝ, x^(2*n)*Real.exp (-b*x^2)) =
      b^(-(((2*n:ℕ):ℝ)+1)/2)*Real.Gamma ((((2*n:ℕ):ℝ)+1)/2) := by
  let f : ℝ → ℝ := fun x => x^(2*n)*Real.exp (-b*x^2)
  have hhalf : (∫ x : ℝ in Ioi 0, f x) =
      b^(-(((2*n:ℕ):ℝ)+1)/2)*(1/2)*Real.Gamma ((((2*n:ℕ):ℝ)+1)/2) := by
    simpa only [f,Real.rpow_natCast,Real.rpow_two] using
      integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := ((2*n:ℕ):ℝ)) (b := b)
        (by norm_num) (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)) hb
  have he : (∫ x : ℝ in Iic 0, f x) = ∫ x : ℝ in Ioi 0, f x := by
    simpa [f,pow_mul] using (integral_comp_neg_Ioi (0:ℝ) f).symm
  have hfull := integral_add_compl (s := Ioi (0:ℝ)) measurableSet_Ioi
    (realGaussian_even_moment_integrable b hb n)
  change (∫ x : ℝ in Ioi 0, f x)+(∫ x : ℝ in (Ioi 0)ᶜ, f x) = _ at hfull
  rw [compl_Ioi,he,hhalf] at hfull
  linarith only [hfull]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem realGaussian_even_moment_recurrence (b : ℝ) (hb : 0 < b) (n : ℕ) :
    (∫ x : ℝ, x^(2*(n+1))*Real.exp (-b*x^2)) =
      ((((2*n:ℕ):ℝ)+1)/(2*b))*(∫ x : ℝ, x^(2*n)*Real.exp (-b*x^2)) := by
  rw [realGaussian_even_moment_gamma b hb (n+1),realGaussian_even_moment_gamma b hb n]
  have hindex : ((((2*(n+1):ℕ):ℝ)+1)/2) = ((((2*n:ℕ):ℝ)+1)/2)+1 := by
    push_cast
    ring
  have hpos : 0 < ((((2*n:ℕ):ℝ)+1)/2) := by positivity
  have hneg : -(((2*(n+1):ℕ):ℝ)+1)/2 = -(((2*n:ℕ):ℝ)+1)/2 + (-1) := by
    push_cast
    ring
  rw [hindex,Real.Gamma_add_one (ne_of_gt hpos),hneg,Real.rpow_add hb,Real.rpow_neg_one]
  field_simp [ne_of_gt hb]

theorem realGaussian_second_moment_ratio (b : ℝ) (hb : 0 < b) :
    (∫ x : ℝ, x^2*Real.exp (-b*x^2)) =
      (1/(2*b))*(∫ x : ℝ, Real.exp (-b*x^2)) := by
  simpa using realGaussian_even_moment_recurrence b hb 0

theorem realGaussian_fourth_moment_ratio (b : ℝ) (hb : 0 < b) :
    (∫ x : ℝ, x^4*Real.exp (-b*x^2)) =
      (3/(4*b^2))*(∫ x : ℝ, Real.exp (-b*x^2)) := by
  calc
    _ = (3/(2*b))*(∫ x : ℝ, x^2*Real.exp (-b*x^2)) := by
      have h := realGaussian_even_moment_recurrence b hb 1
      norm_num at h
      simpa using h
    _ = _ := by
      rw [realGaussian_second_moment_ratio b hb]
      field_simp [ne_of_gt hb]
      ring

theorem realGaussian_first_moment_integral (b : ℝ) :
    (∫ x : ℝ, x*Real.exp (-b*x^2)) = 0 := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (Homeomorph.neg ℝ).measurableEmbedding (fun x : ℝ => x*Real.exp (-b*x^2))
  simp only [neg_sq,neg_mul,integral_neg] at h
  have hh : -(∫ x : ℝ, x*Real.exp (-b*x^2)) = ∫ x : ℝ, x*Real.exp (-b*x^2) := by
    simpa only [neg_mul] using h
  linarith only [hh]

end Spatial.Analysis

end
end
