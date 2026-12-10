import ExcitationLowerBound.Center.Geometry.CenterFixedPointMap
import ExcitationLowerBound.Center.Geometry.CenterScoreMap
import ExcitationLowerBound.Center.Geometry.CollectiveCenterCovariance
import ExcitationLowerBound.Center.Geometry.PekarScoreShiftDerivative
import ExcitationLowerBound.Ground.Displacement.PekarScoreHessianNorm
import StrongCoupling.Analysis.Sobolev.LineEstimate
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Probability.FiniteBoundedLipschitzDistance
import StrongCoupling.Spatial.Probability.FiniteCutoffExtraction

/-!
# L2 Translation Periods
-/

section

/-! The sharp quadratic segment remainder, with the coefficient one half. -/
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace ContDiff
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A bound on the full segment also controls each initial subsegment. -/
theorem segment_norm_sub_le_scaled {f : E → F} (hf : ContDiff ℝ 1 f)
    (x h : E) (M : ℝ)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ f (x + t • h)‖ ≤ M)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖f (x + t • h) - f x‖ ≤ M * t * ‖h‖ := by
  have hs : ∀ s ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ f (x + s • (t • h))‖ ≤ M := by
    intro s hst
    have hprod : s * t ∈ Icc (0 : ℝ) 1 := by
      refine ⟨mul_nonneg hst.1 ht.1, ?_⟩
      exact (mul_le_mul_of_nonneg_right hst.2 ht.1).trans (by simpa using ht.2)
    simpa only [smul_smul] using hb (s * t) hprod
  have he := ContDiff.norm_sub_le_of_fderiv_bound_on_segment hf x (t • h) M hs
  rw [norm_smul, Real.norm_of_nonneg ht.1] at he
  simpa only [mul_assoc] using he

/-- The first Taylor remainder, controlled by the derivative of the derivative. -/
theorem segment_first_remainder_le_of_fderiv_bound {f : E → F}
    (hf : ContDiff ℝ 2 f) (x h : E) (M : ℝ)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ f) (x + t • h)‖ ≤ M) :
    ‖f (x + h) - f x - fderiv ℝ f x h‖ ≤ M / 2 * ‖h‖ ^ 2 := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖fderiv ℝ f (x + t • h) - fderiv ℝ f x‖ ≤ M * t * ‖h‖ :=
    segment_norm_sub_le_scaled hdf x h M hb t ht
  have hrep : f (x + h) - f x - fderiv ℝ f x h =
      ∫ t in (0 : ℝ)..1, (fderiv ℝ f (x + t • h) - fderiv ℝ f x) h := by
    calc
      f (x + h) - f x - fderiv ℝ f x h =
          (∫ t in (0 : ℝ)..1, fderiv ℝ f (x + t • h) h) -
            (∫ _t in (0 : ℝ)..1, fderiv ℝ f x h) := by
        rw [ContDiff.sub_eq_integral_fderiv_along_segment hf1 x h]
        simp
      _ = ∫ t in (0 : ℝ)..1,
          (fderiv ℝ f (x + t • h) h - fderiv ℝ f x h) :=
        (intervalIntegral.integral_sub
          ((ContDiff.continuous_fderiv_along_line hf1 x h).intervalIntegrable 0 1)
          (intervalIntegrable_const)).symm
      _ = _ := by congr 1
  rw [hrep]
  have hbound : ∀ᵐ t ∂volume, t ∈ Ioc (0 : ℝ) 1 →
      ‖(fderiv ℝ f (x + t • h) - fderiv ℝ f x) h‖ ≤ M * t * ‖h‖ ^ 2 := by
    exact Filter.Eventually.of_forall (fun t ht => by
      have he := (mul_le_mul_of_nonneg_right (hD t ⟨ht.1.le, ht.2⟩) (norm_nonneg h))
      exact ((fderiv ℝ f (x + t • h) - fderiv ℝ f x).le_opNorm h).trans
        (he.trans_eq (by ring)))
  calc
    ‖∫ t in (0 : ℝ)..1, (fderiv ℝ f (x + t • h) - fderiv ℝ f x) h‖ ≤
        ∫ t in (0 : ℝ)..1, M * t * ‖h‖ ^ 2 :=
      intervalIntegral.norm_integral_le_of_norm_le (by norm_num) hbound
        ((show Continuous (fun t : ℝ => M * t * ‖h‖ ^ 2) by fun_prop).intervalIntegrable 0 1)
    _ = M / 2 * ‖h‖ ^ 2 := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
        integral_id]
      ring

/-- The same estimate in the precise iterated Fréchet derivative norm of the manuscript. -/
theorem segment_first_remainder_le {f : E → F} (hf : ContDiff ℝ 2 f)
    (x h : E) (M : ℝ)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 2 f (x + t • h)‖ ≤ M) :
    ‖f (x + h) - f x - fderiv ℝ f x h‖ ≤ M / 2 * ‖h‖ ^ 2 := by
  apply segment_first_remainder_le_of_fderiv_bound hf x h M
  intro t ht
  rw [← norm_iteratedFDeriv_one (fderiv ℝ f), norm_iteratedFDeriv_fderiv]
  exact hb t ht

end ContDiff

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

/-- The source F0(q), written through the original calibrated center score. -/
def pekarOrbitScore (q : Spatial.EuclideanSpace3) : Spatial.EuclideanSpace3 :=
  centerScoreMap (fieldDensityMeasure StrongCoupling.Pekar.centeredField) (-q)

theorem pekarOrbitScore_integral (q : Spatial.EuclideanSpace3) :
    pekarOrbitScore q=∫ y, pekarTranslationScoreVector (y+q) ∂fieldDensityMeasure StrongCoupling.Pekar.centeredField := by
  unfold pekarOrbitScore centerScoreMap
  simp only [sub_neg_eq_add]

private theorem pekarScore_reference_integral_zero :
    (∫ y, pekarTranslationScoreVector y ∂fieldDensityMeasure StrongCoupling.Pekar.centeredField)=0 := by
  have h := centerScoreMap_reference_translate_zero 0
  rw [translatedProbabilityMeasure_zero] at h
  simpa only [centerScoreMap,sub_zero] using h

private theorem pekarScore_reference_derivative_integral (q : Spatial.EuclideanSpace3) :
    (∫ y, fderiv ℝ pekarTranslationScoreVector y q ∂fieldDensityMeasure StrongCoupling.Pekar.centeredField)=q := by
  have hi := integrable_centerResponseOperator (fieldDensityMeasure StrongCoupling.Pekar.centeredField) 0
  simp only [sub_zero] at hi
  have h := centerResponseOperator_reference_translate 0
  rw [translatedProbabilityMeasure_zero] at h
  have he : centerResponseOperator (fieldDensityMeasure StrongCoupling.Pekar.centeredField) 0=
      ∫ y, fderiv ℝ pekarTranslationScoreVector y ∂fieldDensityMeasure StrongCoupling.Pekar.centeredField := by
    unfold centerResponseOperator
    simp only [sub_zero]
  have hev := (ContinuousLinearMap.apply ℝ Spatial.EuclideanSpace3 q).integral_comp_comm hi
  change (∫ y, fderiv ℝ pekarTranslationScoreVector y q ∂fieldDensityMeasure StrongCoupling.Pekar.centeredField)=
    (∫ y, fderiv ℝ pekarTranslationScoreVector y ∂fieldDensityMeasure StrongCoupling.Pekar.centeredField) q at hev
  rw [←he,h] at hev
  exact hev

/-- Exact global Taylor estimate with the source coefficient one half and
the actual total mass and Hessian supremum norm. -/
theorem pekarOrbitScore_taylor (q : Spatial.EuclideanSpace3) :
    ‖pekarOrbitScore q-q‖ ≤ (1/2)*‖StrongCoupling.Pekar.centeredField‖^2*pekarScoreHessianNorm*‖q‖^2 := by
  let ν := fieldDensityMeasure StrongCoupling.Pekar.centeredField
  have hshift : Integrable (fun y => pekarTranslationScoreVector (y+q)) ν := by
    simpa only [sub_neg_eq_add] using integrable_pekarTranslationScoreVector_shift ν (-q)
  have hzero : Integrable pekarTranslationScoreVector ν := by
    simpa only [sub_zero] using integrable_pekarTranslationScoreVector_shift ν 0
  have hiD := integrable_centerResponseOperator ν 0
  simp only [sub_zero] at hiD
  have hder : Integrable (fun y => fderiv ℝ pekarTranslationScoreVector y q) ν :=
    (ContinuousLinearMap.apply ℝ Spatial.EuclideanSpace3 q).integrable_comp hiD
  let R : Spatial.EuclideanSpace3 → Spatial.EuclideanSpace3 := fun y =>
    pekarTranslationScoreVector (y+q)-pekarTranslationScoreVector y-fderiv ℝ pekarTranslationScoreVector y q
  have he : (∫ y, R y ∂ν)=pekarOrbitScore q-q := by
    calc
      _ = ((∫ y, pekarTranslationScoreVector (y+q) ∂ν)-
          (∫ y, pekarTranslationScoreVector y ∂ν))-(∫ y, fderiv ℝ pekarTranslationScoreVector y q ∂ν) :=
        (integral_sub (hshift.sub hzero) hder).trans
          (congrArg (fun t : Spatial.EuclideanSpace3 => t-(∫ y, fderiv ℝ pekarTranslationScoreVector y q ∂ν))
            (integral_sub hshift hzero))
      _ = pekarOrbitScore q-q := by
        rw [←pekarOrbitScore_integral,pekarScore_reference_integral_zero,sub_zero,pekarScore_reference_derivative_integral]
  have hb : ∀ᵐ y ∂ν, ‖R y‖ ≤ pekarScoreHessianNorm/2*‖q‖^2 := by
    filter_upwards [] with y
    have hf : ContDiff ℝ 2 pekarTranslationScoreVector := pekarTranslationScoreVector_contDiff.of_le (by simp)
    exact hf.segment_first_remainder_le_of_fderiv_bound y q pekarScoreHessianNorm
      (fun t ht => pekarScoreHessianNorm_bound _)
  have hn := norm_integral_le_of_norm_le_const (μ := ν) (f := R) hb
  rw [he,fieldDensityMeasure_mass] at hn
  exact hn.trans_eq (by ring)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

/-- The exact radius specified in the source, using the original mass and
the actual supremum norm of the fixed score Hessian. -/
def pekarOrbitScoreRadius : ℝ :=
  min 1 (1+‖StrongCoupling.Pekar.centeredField‖^2*pekarScoreHessianNorm)⁻¹

theorem pekarOrbitScoreRadius_pos : 0 < pekarOrbitScoreRadius := by
  have hH := pekarScoreHessianNorm_nonneg
  unfold pekarOrbitScoreRadius
  positivity

theorem pekarOrbitScoreRadius_le_one : pekarOrbitScoreRadius ≤ 1 := min_le_left _ _

theorem pekarOrbitScore_translated_reference (q : Spatial.EuclideanSpace3) :
    pekarOrbitScore q=∫ y, pekarTranslationScoreVector y ∂translatedProbabilityMeasure q (fieldDensityMeasure StrongCoupling.Pekar.centeredField) := by
  have hm : Measurable (fun x : Spatial.EuclideanSpace3 => x+q) :=
    (continuous_id.add continuous_const).measurable
  have hf : AEStronglyMeasurable pekarTranslationScoreVector
      (Measure.map (fun x : Spatial.EuclideanSpace3 => x+q) (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) :=
    pekarTranslationScoreVector_contDiff.continuous.aestronglyMeasurable
  exact (pekarOrbitScore_integral q).trans (integral_map hm.aemeasurable hf).symm

theorem pekarOrbitScore_zero : pekarOrbitScore 0=0 := by
  have h := pekarOrbitScore_taylor 0
  simp only [sub_zero,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero] at h
  exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))

/-- The source calibrated score detects every displacement in the specified
radius, with the exact factor one half. -/
theorem pekarOrbitScore_local_lower (q : Spatial.EuclideanSpace3) (hq : ‖q‖ ≤ pekarOrbitScoreRadius) :
    ‖q‖/2 ≤ ‖pekarOrbitScore q‖ := by
  let k := ‖StrongCoupling.Pekar.centeredField‖^2*pekarScoreHessianNorm
  have hk : 0 ≤ k := mul_nonneg (sq_nonneg _) pekarScoreHessianNorm_nonneg
  have hden : 0 < 1+k := by positivity
  have hx : ‖q‖ ≤ (1+k)⁻¹ := hq.trans (min_le_right _ _)
  have hm : (1+k)*‖q‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hx hden.le).trans_eq (mul_inv_cancel₀ hden.ne')
  have hsmall : k*‖q‖ ≤ 1 := by nlinarith only [hm,norm_nonneg q]
  have hs := mul_le_mul_of_nonneg_right hsmall (norm_nonneg q)
  have ht : ‖pekarOrbitScore q-q‖ ≤ (1/2)*k*‖q‖^2 :=
    (pekarOrbitScore_taylor q).trans_eq (by dsimp only [k]; ring)
  have hrem : ‖pekarOrbitScore q-q‖ ≤ ‖q‖/2 := by nlinarith only [ht,hs]
  have htriangle := norm_sub_le (pekarOrbitScore q) (pekarOrbitScore q-q)
  have he : pekarOrbitScore q-(pekarOrbitScore q-q)=q := by abel
  rw [he] at htriangle
  linarith only [htriangle,hrem]

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

def pekarFieldFourthMoment : ℝ := ∫ y : Spatial.EuclideanSpace3, (pekarFieldConvolutionRepresentative y)^4

def pekarCenteringPolynomial (lam γ : ℝ) (z : Spatial.EuclideanSpace3) (t : ℝ) : ℝ :=
  ‖z‖^2+lam*(t-pekarFieldFourthMoment)^2*((t-pekarFieldFourthMoment)^2-γ^2)

theorem pekarCenteringPolynomial_continuous (lam γ : ℝ) :
    Continuous (fun p : Spatial.EuclideanSpace3 × ℝ => pekarCenteringPolynomial lam γ p.1 p.2) := by
  unfold pekarCenteringPolynomial
  fun_prop

theorem pekarCenteringPolynomial_local_upper (lam γ : ℝ) (hlam : 0 ≤ lam) (hγ : 0 ≤ γ)
    (z : Spatial.EuclideanSpace3) (t : ℝ) (hgap : |t-pekarFieldFourthMoment| ≤ γ) :
    pekarCenteringPolynomial lam γ z t ≤ ‖z‖^2 := by
  have hs : (t-pekarFieldFourthMoment)^2 ≤ γ^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (t-pekarFieldFourthMoment)) hγ).mpr hgap
  have ht := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg hlam (sq_nonneg (t-pekarFieldFourthMoment))) (sub_nonpos.mpr hs)
  unfold pekarCenteringPolynomial
  linarith only [ht]

theorem pekarCenteringPolynomial_global_upper (lam γ Z D : ℝ) (hlam : 0 ≤ lam) (hZ : 0 ≤ Z) (hD : 0 ≤ D)
    (z : Spatial.EuclideanSpace3) (t : ℝ) (hz : ‖z‖ ≤ Z) (ht : |t-pekarFieldFourthMoment| ≤ D) :
    max (pekarCenteringPolynomial lam γ z t) 0 ≤ Z^2+lam*D^4 := by
  have hsz : ‖z‖^2 ≤ Z^2 := (sq_le_sq₀ (norm_nonneg z) hZ).mpr hz
  have hs : (t-pekarFieldFourthMoment)^2 ≤ D^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (t-pekarFieldFourthMoment)) hD).mpr ht
  have hs4 : (t-pekarFieldFourthMoment)^4 ≤ D^4 := by
    have h := (sq_le_sq₀ (sq_nonneg (t-pekarFieldFourthMoment)) (sq_nonneg D)).mpr hs
    nlinarith only [h]
  have hterm : lam*(t-pekarFieldFourthMoment)^2*((t-pekarFieldFourthMoment)^2-γ^2) ≤
      lam*(t-pekarFieldFourthMoment)^4 := by
    have hnon := mul_nonneg (mul_nonneg hlam (sq_nonneg (t-pekarFieldFourthMoment))) (sq_nonneg γ)
    nlinarith only [hnon]
  have hscale := mul_le_mul_of_nonneg_left hs4 hlam
  apply max_le
  · unfold pekarCenteringPolynomial
    linarith only [hsz,hterm,hscale]
  · positivity

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis

def pekarTranslatedOverlap (ν : Measure Spatial.EuclideanSpace3) (q : Spatial.EuclideanSpace3) : ℝ :=
  ∫ y, pekarFieldSquareValue y ∂translatedProbabilityMeasure q ν

theorem pekarTranslatedOverlap_eq_shift (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
    (q : Spatial.EuclideanSpace3) : pekarTranslatedOverlap ν q = ∫ y, pekarFieldSquareValue (y+q) ∂ν := by
  obtain ⟨A,L,hA,hL⟩ := pekarFieldSquareValue_bounded_lipschitz
  exact integral_map ((continuous_id.add continuous_const).measurable.aemeasurable)
    hL.continuous.aestronglyMeasurable

theorem pekarTranslatedOverlap_continuous (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] :
    Continuous (pekarTranslatedOverlap ν) := by
  obtain ⟨A,L,hA,hL⟩ := pekarFieldSquareValue_bounded_lipschitz
  have hLip : LipschitzWith ⟨(L:ℝ)*ν.real Set.univ,mul_nonneg L.coe_nonneg measureReal_nonneg⟩
      (pekarTranslatedOverlap ν) := by
    apply LipschitzWith.of_dist_le_mul
    intro q r
    change |pekarTranslatedOverlap ν q-pekarTranslatedOverlap ν r| ≤ ((L:ℝ)*ν.real Set.univ)*dist q r
    have h := integral_bounded_lipschitz_parameter_shift pekarFieldSquareValue A L hA hL ν (-q) (-r)
    simpa only [Real.dist_eq,pekarTranslatedOverlap_eq_shift,sub_neg_eq_add,dist_neg_neg,NNReal.coe_mk] using h
  exact hLip.continuous

theorem pekarTranslatedOverlap_mass_constant :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
      (q : Spatial.EuclideanSpace3), |pekarTranslatedOverlap ν q| ≤ A*ν.real Set.univ := by
  obtain ⟨A,L,hA,hL⟩ := pekarFieldSquareValue_bounded_lipschitz
  refine ⟨A,A.coe_nonneg,?_⟩
  intro ν hν q
  let := hν
  rw [pekarTranslatedOverlap_eq_shift]
  simpa only [Real.norm_eq_abs] using
    (norm_integral_le_of_norm_le_const (μ := ν) (f := fun y => pekarFieldSquareValue (y+q))
      (C := (A:ℝ)) (ae_of_all ν (fun y => by simpa only [Real.norm_eq_abs] using hA (y+q))))

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

/-- The source square of the original smooth Pekar field, in native L2. -/
theorem memLp_pekarFieldSquareValue_complex :
    MemLp (fun y : Spatial.EuclideanSpace3 => (pekarFieldSquareValue y:ℂ)) 2 volume := by
  have hm : AEStronglyMeasurable (fun y : Spatial.EuclideanSpace3 => (pekarFieldSquareValue y:ℂ)) volume :=
    (Complex.continuous_ofReal.comp (pekarFieldConvolutionRepresentative_contDiff.continuous.pow 2)).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  have he : (fun y : Spatial.EuclideanSpace3 => ‖(pekarFieldSquareValue y:ℂ)‖^2)=
      (fun y => (pekarFieldConvolutionRepresentative y)^4) := by
    funext y
    rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    unfold pekarFieldSquareValue
    ring
  rw [he]
  exact integrable_pekarField_fourth

def pekarFieldSquareL2 : Spatial.OnePhonon :=
  memLp_pekarFieldSquareValue_complex.toLp (fun y => (pekarFieldSquareValue y:ℂ))

theorem pekarFieldSquareL2_ae : pekarFieldSquareL2 =ᵐ[volume]
    fun y => (pekarFieldSquareValue y:ℂ) := MemLp.coeFn_toLp _

theorem pekarFieldSquareL2_norm_sq : ‖pekarFieldSquareL2‖^2=pekarFieldFourthMoment := by
  rw [l2_norm_sq (𝕜 := ℂ)]
  change (∫ y : Spatial.EuclideanSpace3, ‖pekarFieldSquareL2 y‖^2)=
    ∫ y : Spatial.EuclideanSpace3, (pekarFieldConvolutionRepresentative y)^4
  apply integral_congr_ae
  filter_upwards [pekarFieldSquareL2_ae] with y hy
  rw [hy,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  change ((pekarFieldConvolutionRepresentative y)^2)^2=(pekarFieldConvolutionRepresentative y)^4
  ring

theorem pekarFieldSquareL2_ne_zero : pekarFieldSquareL2 ≠ 0 := by
  intro hz
  have hzero := Lp.coeFn_zero ℂ 2 (volume : Measure Spatial.EuclideanSpace3)
  have hg := pekarFieldSquareL2_ae
  rw [hz] at hg
  have hphi : ∀ᵐ y : Spatial.EuclideanSpace3 ∂volume, pekarFieldConvolutionRepresentative y=0 := by
    filter_upwards [hg,hzero] with y hy h0
    have hs : (pekarFieldSquareValue y:ℂ)=0 := hy.symm.trans h0
    have hr : (pekarFieldConvolutionRepresentative y)^2=0 := by exact_mod_cast hs
    exact sq_eq_zero_iff.mp hr
  apply pekarChosenField_ne_zero
  apply Lp.ext
  filter_upwards [pekarChosenField_ae_convolution,hphi,hzero] with y hy hφ h0
  rw [hy,hφ,Complex.ofReal_zero,h0]
  rfl

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

/-- A nonzero original L2 class cannot have a nonzero translation period.
Its finite Born measure supplies the source period exclusion. -/
theorem lpTranslation_no_nonzero_period (f : Spatial.OnePhonon) (hf : f ≠ 0)
    (q : Spatial.EuclideanSpace3) (hperiod : StrongCoupling.Analysis.Sobolev.lpTranslation 2 q f=f) : q=0 := by
  have hμ : fieldDensityMeasure f ≠ 0 := by
    intro hz
    have hm := fieldDensityMeasure_mass f
    rw [hz] at hm
    have hp : 0 < ‖f‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hf)
    change (0:ℝ)=‖f‖^2 at hm
    linarith only [hm,hp]
  apply finiteMeasure_no_translation_period (fieldDensityMeasure f) hμ q
  exact (fieldDensityMeasure_translation f q).symm.trans (congrArg fieldDensityMeasure hperiod)

end Spatial.Analysis

end
end
