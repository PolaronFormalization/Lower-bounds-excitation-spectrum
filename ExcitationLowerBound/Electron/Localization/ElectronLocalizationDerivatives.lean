import StrongCoupling.Analysis.Sobolev.Motions
import StrongCoupling.Analysis.Sobolev.Profiles
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Spatial.Analysis.L2Quotient
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Fock.Sectors

/-!
# Electron Localization Derivatives
-/

section

/-! The literal normalized compact profile for electron localization, obtained
from the fixed mollifier without changing any existing profile. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff
namespace Spatial.Analysis

def electronLocalizationProfileNorm : ℝ := ‖StrongCoupling.Analysis.Sobolev.Test.toLp 2 StrongCoupling.Analysis.Sobolev.compactRadialMollifier‖

lemma electronLocalizationProfileNorm_pos : 0 < electronLocalizationProfileNorm := by
  have hn0 : 0 ≤ electronLocalizationProfileNorm := norm_nonneg _
  by_contra hp
  have hn : electronLocalizationProfileNorm = 0 := le_antisymm (le_of_not_gt hp) hn0
  have hz : StrongCoupling.Analysis.Sobolev.Test.toLp 2 StrongCoupling.Analysis.Sobolev.compactRadialMollifier = 0 := norm_eq_zero.mp hn
  have ha : ∀ᵐ x : Spatial.EuclideanSpace3 ∂volume, StrongCoupling.Analysis.Sobolev.unitRadialMollifier x = 0 := by
    filter_upwards [StrongCoupling.Analysis.Sobolev.Test.toLp_ae 2 StrongCoupling.Analysis.Sobolev.compactRadialMollifier,
      Lp.coeFn_zero ℂ 2 (volume : Measure Spatial.EuclideanSpace3)] with x hx hzero
    rw [hz] at hx
    have hc : (StrongCoupling.Analysis.Sobolev.unitRadialMollifier x : ℂ) = 0 := hx.symm.trans hzero
    exact_mod_cast hc
  have hi : (∫ x, StrongCoupling.Analysis.Sobolev.unitRadialMollifier x ∂volume) = 0 := integral_eq_zero_of_ae ha
  rw [StrongCoupling.Analysis.Sobolev.unitRadialMollifier_integral] at hi
  exact one_ne_zero hi

/-- Real C∞ profile supported in the unit ball, normalized in actual spatial L². -/
def electronLocalizationProfile (x : Spatial.EuclideanSpace3) : ℝ :=
  electronLocalizationProfileNorm⁻¹ * StrongCoupling.Analysis.Sobolev.unitRadialMollifier x

def electronLocalizationTest : StrongCoupling.Analysis.Sobolev.Test :=
  StrongCoupling.Analysis.Sobolev.Test.smul (electronLocalizationProfileNorm⁻¹ : ℂ) StrongCoupling.Analysis.Sobolev.compactRadialMollifier

lemma electronLocalizationTest_apply (x : Spatial.EuclideanSpace3) :
    electronLocalizationTest.val x = (electronLocalizationProfile x : ℂ) := by
  simp only [electronLocalizationTest, StrongCoupling.Analysis.Sobolev.Test.smul_apply,
    StrongCoupling.Analysis.Sobolev.compactRadialMollifier_apply, electronLocalizationProfile, Complex.ofReal_mul,
    Complex.ofReal_inv]

lemma electronLocalizationProfile_contDiff : ContDiff ℝ ∞ electronLocalizationProfile :=
  contDiff_const.mul StrongCoupling.Analysis.Sobolev.unitRadialMollifier_contDiff

lemma electronLocalizationProfile_nonneg (x : Spatial.EuclideanSpace3) :
    0 ≤ electronLocalizationProfile x :=
  mul_nonneg (inv_nonneg.mpr electronLocalizationProfileNorm_pos.le) (StrongCoupling.Analysis.Sobolev.unitRadialMollifier_nonneg x)

lemma electronLocalizationProfile_support : tsupport electronLocalizationProfile ⊆
    Metric.closedBall (0 : Spatial.EuclideanSpace3) 1 :=
  (tsupport_mul_subset_right : tsupport electronLocalizationProfile ⊆ tsupport StrongCoupling.Analysis.Sobolev.unitRadialMollifier).trans
    StrongCoupling.Analysis.Sobolev.unitRadialMollifier_support

lemma electronLocalizationProfile_hasCompactSupport : HasCompactSupport electronLocalizationProfile :=
  (isCompact_closedBall (0 : Spatial.EuclideanSpace3) 1).of_isClosed_subset
    (isClosed_tsupport _) electronLocalizationProfile_support

lemma electronLocalizationTest_L2_norm : ‖StrongCoupling.Analysis.Sobolev.Test.toLp 2 electronLocalizationTest‖ = 1 := by
  change ‖(SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure Spatial.EuclideanSpace3))
    ((electronLocalizationProfileNorm⁻¹ : ℂ) • StrongCoupling.Analysis.Sobolev.compactRadialMollifier.val)‖ = 1
  rw [map_smul, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg electronLocalizationProfileNorm_pos.le]
  change electronLocalizationProfileNorm⁻¹ * electronLocalizationProfileNorm = 1
  exact inv_mul_cancel₀ electronLocalizationProfileNorm_pos.ne'

/-- The source normalization ∫χ²=1, with the fixed physical spatial volume. -/
theorem electronLocalizationProfile_integral_sq :
    (∫ x : Spatial.EuclideanSpace3, electronLocalizationProfile x ^ 2 ∂volume) = 1 := by
  have he := l2_norm_sq (𝕜 := ℂ) (StrongCoupling.Analysis.Sobolev.Test.toLp 2 electronLocalizationTest)
  have ha : (∫ x : Spatial.EuclideanSpace3,
      ‖StrongCoupling.Analysis.Sobolev.Test.toLp 2 electronLocalizationTest x‖ ^ 2 ∂volume) =
      ∫ x : Spatial.EuclideanSpace3, electronLocalizationProfile x ^ 2 ∂volume := by
    apply integral_congr_ae
    filter_upwards [StrongCoupling.Analysis.Sobolev.Test.toLp_ae 2 electronLocalizationTest] with x hx
    rw [hx, electronLocalizationTest_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [electronLocalizationTest_L2_norm, one_pow, ha] at he
  exact he.symm

end Spatial.Analysis

end
end

section

/-! The source L^(-3/2)χ((x-y)/L) and its exact center mass normalization. -/
noncomputable section
open MeasureTheory Set
namespace Spatial.Analysis

/-- Real localization multiplier, with y the center and x the electron position. -/
def electronLocalizationCoefficient (L : ℝ) (y x : Spatial.EuclideanSpace3) : ℝ :=
  dilationAmplitude L * electronLocalizationProfile (L⁻¹ • (x - y))

lemma electronLocalizationCoefficient_continuous (L : ℝ) :
    Continuous (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      electronLocalizationCoefficient L p.1 p.2) := by
  unfold electronLocalizationCoefficient
  have harg : Continuous (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      L⁻¹ • (p.2 - p.1)) := by fun_prop
  exact continuous_const.mul (electronLocalizationProfile_contDiff.continuous.comp harg)

lemma electronLocalizationCoefficient_integral_sq (L : ℝ) (hL : 0 < L)
    (x : Spatial.EuclideanSpace3) :
    (∫ y, electronLocalizationCoefficient L y x ^ 2 ∂volume) = 1 := by
  let F : Spatial.EuclideanSpace3 → ℝ := fun z =>
    (dilationAmplitude L * electronLocalizationProfile (L⁻¹ • z)) ^ 2
  have ht := ((volume : Measure Spatial.EuclideanSpace3).measurePreserving_sub_left x).integral_comp
    (Homeomorph.subLeft x).measurableEmbedding F
  change (∫ y, F (x - y) ∂volume) = 1
  rw [ht]
  change (∫ z, (dilationAmplitude L * electronLocalizationProfile (L⁻¹ • z)) ^ 2 ∂volume) = 1
  simp_rw [mul_pow]
  rw [integral_const_mul, scale_integral L⁻¹ (inv_ne_zero hL.ne')
    (fun z => electronLocalizationProfile z ^ 2)
    ((electronLocalizationProfile_contDiff.continuous.pow 2).stronglyMeasurable),
    electronLocalizationProfile_integral_sq, mul_one,
    ← inv_pow, inv_inv, abs_of_nonneg (pow_nonneg hL.le 3)]
  exact dilationAmplitude_sq L hL

/-- The literal electron localization vanishes outside the radius-L ball. -/
lemma electronLocalizationCoefficient_eq_zero_of_norm_gt (L : ℝ) (hL : 0 < L)
    (x y : Spatial.EuclideanSpace3) (hxy : L < ‖x - y‖) :
    electronLocalizationCoefficient L y x = 0 := by
  have hz : electronLocalizationProfile (L⁻¹ • (x - y)) = 0 := by
    by_contra hn
    have hm := electronLocalizationProfile_support (subset_tsupport _ hn)
    have hnorm : ‖L⁻¹ • (x - y)‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hm
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)] at hnorm
    have he : ‖x - y‖ ≤ L := by
      have hd : ‖x - y‖ / L ≤ 1 := by simpa only [div_eq_mul_inv, mul_comm] using hnorm
      have hh := (div_le_iff₀ hL).mp hd
      simpa only [one_mul] using hh
    exact (not_le_of_gt hxy) he
  simp only [electronLocalizationCoefficient, hz, mul_zero]

/-- A genuine global bound for the fixed profile, sufficient for actual L² multipliers. -/
lemma exists_electronLocalizationProfile_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Spatial.EuclideanSpace3, |electronLocalizationProfile x| ≤ C := by
  obtain ⟨B, hB⟩ := electronLocalizationProfile_hasCompactSupport.exists_bound_of_continuous
    electronLocalizationProfile_contDiff.continuous
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro x
  calc
    _ ≤ B := by simpa only [Real.norm_eq_abs] using hB x
    _ ≤ _ := le_max_left _ _

end Spatial.Analysis

end
end

section

/-! Exact localization mass resolution on the original electron-phonon L²
space. No kinetic IMS identity or singular-form transport is assumed. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Spatial.Analysis

private def localizationProfileBound : ℝ := Classical.choose exists_electronLocalizationProfile_bound
private lemma localizationProfileBound_nonneg : 0 ≤ localizationProfileBound :=
  (Classical.choose_spec exists_electronLocalizationProfile_bound).1
private lemma localizationProfileBound_le (x : Spatial.EuclideanSpace3) :
    |electronLocalizationProfile x| ≤ localizationProfileBound :=
  (Classical.choose_spec exists_electronLocalizationProfile_bound).2 x

private lemma localizationCoefficient_bound (L : ℝ) (y x : Spatial.EuclideanSpace3) :
    ‖(electronLocalizationCoefficient L y x : ℂ)‖ ≤ |dilationAmplitude L| * localizationProfileBound := by
  rw [Complex.norm_real, Real.norm_eq_abs, electronLocalizationCoefficient, abs_mul]
  exact mul_le_mul_of_nonneg_left (localizationProfileBound_le _) (abs_nonneg _)

/-- The actual source localized vector Ψ_y(x)=L^(-3/2)χ((x-y)/L)Ψ(x). -/
def electronLocalization (L : ℝ) (y : Spatial.EuclideanSpace3) :
    Spatial.Bosons.ElectronPhononSpace →L[ℂ] Spatial.Bosons.ElectronPhononSpace :=
  boundedMultiplier (fun x => (electronLocalizationCoefficient L y x : ℂ))
    (Complex.continuous_ofReal.comp ((electronLocalizationCoefficient_continuous L).comp
      (continuous_const.prodMk continuous_id))).measurable
    (C := |dilationAmplitude L| * localizationProfileBound)
    (Eventually.of_forall (localizationCoefficient_bound L y))

lemma electronLocalization_ae (L : ℝ) (y : Spatial.EuclideanSpace3)
    (Ψ : Spatial.Bosons.ElectronPhononSpace) :
    electronLocalization L y Ψ =ᵐ[(volume : Measure Spatial.EuclideanSpace3)]
      fun x => (electronLocalizationCoefficient L y x : ℂ) • Ψ x :=
  (boundedMultiplier_ae _ _ _ Ψ).symm

lemma electronLocalization_norm_sq (L : ℝ) (y : Spatial.EuclideanSpace3)
    (Ψ : Spatial.Bosons.ElectronPhononSpace) :
    ‖electronLocalization L y Ψ‖ ^ 2 =
      ∫ x, electronLocalizationCoefficient L y x ^ 2 * ‖Ψ x‖ ^ 2 ∂volume := by
  rw [l2_norm_sq (𝕜 := ℂ)]
  apply integral_congr_ae
  filter_upwards [electronLocalization_ae L y Ψ] with x hx
  rw [hx, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma localizationCoefficient_sq_integrable (L : ℝ) (hL : 0 < L)
    (x : Spatial.EuclideanSpace3) :
    Integrable (fun y => electronLocalizationCoefficient L y x ^ 2)
      (volume : Measure Spatial.EuclideanSpace3) := by
  have hc : Continuous (fun y => electronLocalizationCoefficient L y x ^ 2) :=
    (((electronLocalizationCoefficient_continuous L).comp
      (continuous_id.prodMk continuous_const)).pow 2)
  have hs : tsupport (fun y => electronLocalizationCoefficient L y x ^ 2) ⊆ Metric.closedBall x L := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro y hy
    by_contra hn
    have hd : L < ‖x - y‖ := by
      have hh : ¬ dist y x ≤ L := by simpa only [Metric.mem_closedBall] using hn
      have hh' : L < dist y x := lt_of_not_ge hh
      simpa only [dist_eq_norm, norm_sub_rev] using hh'
    have he := electronLocalizationCoefficient_eq_zero_of_norm_gt L hL x y hd
    exact hy (by
      change electronLocalizationCoefficient L y x ^ 2 = 0
      rw [he]
      norm_num)
  exact hc.integrable_of_hasCompactSupport
    ((isCompact_closedBall x L).of_isClosed_subset (isClosed_tsupport _) hs)

/-- The real nonnegative joint mass integrand is genuinely integrable. -/
lemma electronLocalization_mass_integrable (L : ℝ) (hL : 0 < L)
    (Ψ : Spatial.Bosons.ElectronPhononSpace) :
    Integrable (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 =>
      electronLocalizationCoefficient L p.1 p.2 ^ 2 * ‖Ψ p.2‖ ^ 2)
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) := by
  let J : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 → ℝ := fun p =>
    electronLocalizationCoefficient L p.1 p.2 ^ 2 * ‖Ψ p.2‖ ^ 2
  have hm : Measurable J :=
    ((electronLocalizationCoefficient_continuous L).measurable.pow_const 2).mul
      (((Lp.stronglyMeasurable Ψ).norm.measurable.comp measurable_snd).pow_const 2)
  have hn (p) : 0 ≤ J p := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hi (x : Spatial.EuclideanSpace3) :
      (∫⁻ y, ENNReal.ofReal (J (y, x)) ∂volume) = ENNReal.ofReal (‖Ψ x‖ ^ 2) := by
    have hcoef : Measurable (fun y => ENNReal.ofReal (electronLocalizationCoefficient L y x ^ 2)) :=
      (((electronLocalizationCoefficient_continuous L).comp
        (continuous_id.prodMk continuous_const)).measurable.pow_const 2).ennreal_ofReal
    change (∫⁻ y, ENNReal.ofReal (electronLocalizationCoefficient L y x ^ 2 * ‖Ψ x‖ ^ 2) ∂volume) = _
    simp_rw [ENNReal.ofReal_mul (sq_nonneg _)]
    rw [lintegral_mul_const _ hcoef,
      ← ofReal_integral_eq_lintegral_ofReal (localizationCoefficient_sq_integrable L hL x)
        (Eventually.of_forall (fun _ => sq_nonneg _)),
      electronLocalizationCoefficient_integral_sq L hL x, ENNReal.ofReal_one, one_mul]
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hn)).mpr ?_⟩
  rw [lintegral_prod_symm _ hm.ennreal_ofReal.aemeasurable]
  simp_rw [hi]
  exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun x => sq_nonneg ‖Ψ x‖))).mp
    ((Lp.memLp Ψ).integrable_norm_pow (p := 2) (by norm_num)).hasFiniteIntegral

/-- Exact original-space source mass resolution, as an ordinary finite integral. -/
theorem electronLocalization_mass_resolution (L : ℝ) (hL : 0 < L)
    (Ψ : Spatial.Bosons.ElectronPhononSpace) :
    Integrable (fun y : Spatial.EuclideanSpace3 => ‖electronLocalization L y Ψ‖ ^ 2) volume ∧
      (∫ y : Spatial.EuclideanSpace3, ‖electronLocalization L y Ψ‖ ^ 2 ∂volume) = ‖Ψ‖ ^ 2 := by
  have hJ := electronLocalization_mass_integrable L hL Ψ
  constructor
  · have hi := hJ.integral_prod_left
    simpa only [← electronLocalization_norm_sq] using hi
  · simp_rw [electronLocalization_norm_sq]
    rw [integral_integral_swap hJ]
    calc
      _ = ∫ x, (∫ y, electronLocalizationCoefficient L y x ^ 2 ∂volume) * ‖Ψ x‖ ^ 2 ∂volume := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun x => integral_mul_const _ _)
      _ = ∫ x, ‖Ψ x‖ ^ 2 ∂volume := by simp_rw [electronLocalizationCoefficient_integral_sq L hL, one_mul]
      _ = _ := (l2_norm_sq (𝕜 := ℂ) Ψ).symm

end Spatial.Analysis

end
end

section

/-! Exact scalar derivative identities used in the original-space kinetic IMS calculation. -/
noncomputable section
open MeasureTheory Filter
open scoped ContDiff
namespace Spatial.Analysis

def electronLocalizationProfileDerivative (j : Fin 3) (x : Spatial.EuclideanSpace3) : ℝ :=
  fderiv ℝ electronLocalizationProfile x (momentumAxis j)

lemma electronLocalizationProfileDerivative_continuous (j : Fin 3) :
    Continuous (electronLocalizationProfileDerivative j) := by
  have hs : ContDiff ℝ 1 electronLocalizationProfile := electronLocalizationProfile_contDiff.of_le (by simp)
  exact (hs.continuous_fderiv (by simp)).clm_apply continuous_const

lemma electronLocalizationProfileDerivative_hasCompactSupport (j : Fin 3) :
    HasCompactSupport (electronLocalizationProfileDerivative j) :=
  electronLocalizationProfile_hasCompactSupport.fderiv_apply ℝ (momentumAxis j)

lemma electronLocalizationProfileDerivative_sq_integrable (j : Fin 3) :
    Integrable (fun x => electronLocalizationProfileDerivative j x ^ 2)
      (volume : Measure Spatial.EuclideanSpace3) :=
  ((electronLocalizationProfileDerivative_continuous j).pow 2).integrable_of_hasCompactSupport
    (by
      change HasCompactSupport (fun x => electronLocalizationProfileDerivative j x ^ 2)
      exact (electronLocalizationProfileDerivative_hasCompactSupport j).comp_left
        (g := fun r : ℝ => r ^ 2) (by norm_num))

/-- Source cancellation ∫χ ∂jχ=0, proved by genuine compact integration by parts. -/
theorem electronLocalizationProfile_derivative_cancellation (j : Fin 3) :
    (∫ x, electronLocalizationProfile x * electronLocalizationProfileDerivative j x ∂volume) = 0 := by
  have hχ := electronLocalizationProfile_contDiff.continuous
  have hd := electronLocalizationProfileDerivative_continuous j
  have hi₁ : Integrable (fun x => electronLocalizationProfileDerivative j x * electronLocalizationProfile x) volume :=
    (hd.mul hχ).integrable_of_hasCompactSupport
      ((electronLocalizationProfileDerivative_hasCompactSupport j).mul_right)
  have hi₂ : Integrable (fun x => electronLocalizationProfile x * electronLocalizationProfileDerivative j x) volume :=
    (hχ.mul hd).integrable_of_hasCompactSupport electronLocalizationProfile_hasCompactSupport.mul_right
  have hi₀ : Integrable (fun x => electronLocalizationProfile x * electronLocalizationProfile x) volume :=
    (hχ.mul hχ).integrable_of_hasCompactSupport electronLocalizationProfile_hasCompactSupport.mul_right
  have hs : Differentiable ℝ electronLocalizationProfile := electronLocalizationProfile_contDiff.differentiable (by simp)
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi₁ hi₂ hi₀
    (fun x _ => hs x) (fun x _ => hs x)
  have hrev : (∫ x, electronLocalizationProfileDerivative j x * electronLocalizationProfile x ∂volume) =
      ∫ x, electronLocalizationProfile x * electronLocalizationProfileDerivative j x ∂volume := by
    apply integral_congr_ae
    exact Eventually.of_forall (fun _ => mul_comm _ _)
  change (∫ x, electronLocalizationProfile x * electronLocalizationProfileDerivative j x ∂volume) =
    -(∫ x, electronLocalizationProfileDerivative j x * electronLocalizationProfile x ∂volume) at hibp
  rw [hrev] at hibp
  linarith

/-- Literal x-derivative of the localization multiplier. -/
def electronLocalizationCoefficientDerivative (L : ℝ) (j : Fin 3)
    (y x : Spatial.EuclideanSpace3) : ℝ :=
  dilationAmplitude L * L⁻¹ * electronLocalizationProfileDerivative j (L⁻¹ • (x - y))

lemma electronLocalizationCoefficient_fderiv (L : ℝ) (j : Fin 3)
    (y x : Spatial.EuclideanSpace3) :
    fderiv ℝ (electronLocalizationCoefficient L y) x (momentumAxis j) =
      electronLocalizationCoefficientDerivative L j y x := by
  have harg : HasFDerivAt (fun z : Spatial.EuclideanSpace3 => L⁻¹ • (z - y))
      (L⁻¹ • ContinuousLinearMap.id ℝ Spatial.EuclideanSpace3) x :=
    ((hasFDerivAt_id x).sub_const y).const_smul L⁻¹
  have hχ := (electronLocalizationProfile_contDiff.differentiable (by simp)
    (L⁻¹ • (x - y))).hasFDerivAt
  have hd := ((hχ.comp x harg).const_mul (dilationAmplitude L)).fderiv
  have he := congrArg (fun T : Spatial.EuclideanSpace3 →L[ℝ] ℝ => T (momentumAxis j)) hd
  change (fderiv ℝ (fun z : Spatial.EuclideanSpace3 =>
    dilationAmplitude L * electronLocalizationProfile (L⁻¹ • (z - y))) x) (momentumAxis j) =
    dilationAmplitude L * L⁻¹ * electronLocalizationProfileDerivative j (L⁻¹ • (x - y))
  simpa only [Function.comp_def, electronLocalizationCoefficientDerivative,
    electronLocalizationProfileDerivative, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul,
    mul_assoc] using he

/-- Exact L⁻² derivative-square normalization in the center variable. -/
theorem electronLocalizationCoefficientDerivative_integral_sq (L : ℝ) (hL : 0 < L)
    (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    (∫ y, electronLocalizationCoefficientDerivative L j y x ^ 2 ∂volume) =
      L⁻¹ ^ 2 * ∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume := by
  let F : Spatial.EuclideanSpace3 → ℝ := fun z =>
    (dilationAmplitude L * L⁻¹ * electronLocalizationProfileDerivative j (L⁻¹ • z)) ^ 2
  have ht := ((volume : Measure Spatial.EuclideanSpace3).measurePreserving_sub_left x).integral_comp
    (Homeomorph.subLeft x).measurableEmbedding F
  change (∫ y, F (x - y) ∂volume) = _
  rw [ht]
  change (∫ z, (dilationAmplitude L * L⁻¹ * electronLocalizationProfileDerivative j (L⁻¹ • z)) ^ 2 ∂volume) = _
  simp_rw [mul_pow]
  rw [integral_const_mul, scale_integral L⁻¹ (inv_ne_zero hL.ne')
    (fun z => electronLocalizationProfileDerivative j z ^ 2)
    (((electronLocalizationProfileDerivative_continuous j).pow 2).stronglyMeasurable),
    ← inv_pow, inv_inv, abs_of_nonneg (pow_nonneg hL.le 3)]
  calc
    _ = (dilationAmplitude L ^ 2 * L ^ 3) * L⁻¹ ^ 2 *
        (∫ z, electronLocalizationProfileDerivative j z ^ 2 ∂volume) := by ring
    _ = _ := by rw [dilationAmplitude_sq L hL, one_mul]

/-- Exact vanishing of the scaled mixed term in the center variable. -/
theorem electronLocalizationCoefficient_derivative_cancellation (L : ℝ) (hL : 0 < L)
    (j : Fin 3) (x : Spatial.EuclideanSpace3) :
    (∫ y, electronLocalizationCoefficient L y x *
      electronLocalizationCoefficientDerivative L j y x ∂volume) = 0 := by
  let H : Spatial.EuclideanSpace3 → ℝ := fun z =>
    electronLocalizationProfile z * electronLocalizationProfileDerivative j z
  let F : Spatial.EuclideanSpace3 → ℝ := fun z =>
    (dilationAmplitude L * electronLocalizationProfile (L⁻¹ • z)) *
      (dilationAmplitude L * L⁻¹ * electronLocalizationProfileDerivative j (L⁻¹ • z))
  have ht := ((volume : Measure Spatial.EuclideanSpace3).measurePreserving_sub_left x).integral_comp
    (Homeomorph.subLeft x).measurableEmbedding F
  change (∫ y, F (x - y) ∂volume) = 0
  rw [ht]
  have he : F = fun z => (dilationAmplitude L ^ 2 * L⁻¹) * H (L⁻¹ • z) := by
    funext z
    dsimp only [F, H]
    ring
  rw [he, integral_const_mul, scale_integral L⁻¹ (inv_ne_zero hL.ne') H
    ((electronLocalizationProfile_contDiff.continuous.mul
      (electronLocalizationProfileDerivative_continuous j)).stronglyMeasurable)]
  have hz : (∫ z, H z ∂volume) = 0 := electronLocalizationProfile_derivative_cancellation j
  rw [hz, mul_zero, mul_zero]

end Spatial.Analysis

end
end
