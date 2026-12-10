module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import StrongCoupling.Analysis.Riesz
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.LineEstimate
public import StrongCoupling.Analysis.Sobolev.ProductRule
public import StrongCoupling.Analysis.Sobolev.Scale
public import StrongCoupling.Analysis.Sobolev.Test
public import StrongCoupling.Analysis.Sobolev.YukawaConvolution
public import StrongCoupling.Analysis.Sobolev.YukawaKernel
public import StrongCoupling.Analysis.Sobolev.YukawaLimit
public import StrongCoupling.Analysis.Sobolev.YukawaDerivatives
public import StrongCoupling.Classical.Functional.Polarization

/-!
# Differentiating the Yukawa convolution
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2 StrongCoupling.Pekar
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Set Metric Filter
namespace StrongCoupling.Analysis.Sobolev

def yukawaCutoffError (μ ε : ℝ) (j : Fin 3) (φ : Test)
    (x : ℝ³) : ℂ :=
  (yukawaKernel μ x : ℂ) *
    (fderiv ℝ (spatialCutoff ε) x (axis j) : ℂ) * φ.val x

private lemma cutoffDerivative_zero_outside {ε : ℝ} (hε : 0 < ε)
    {x : ℝ³} (hx : x ∉ ball 0 (3 * ε)) (j : Fin 3) :
    fderiv ℝ (spatialCutoff ε) x (axis j) = 0 := by
  have hn : x ∉ tsupport (spatialCutoff ε) := by
    intro hs
    have hb := spatialCutoff_support hε hs
    have hb' : ‖x‖ ≤ 2 * ε := by
      simpa only [mem_closedBall, dist_zero_right] using hb
    exact hx (mem_ball_zero_iff.mpr (lt_of_le_of_lt hb' (by linarith)))
  simp only [fderiv_of_notMem_tsupport ℝ hn, zero_apply]

theorem exists_yukawaCutoffError_bound (φ : Test) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : ℝ, 0 < μ → ∀ ε : ℝ, 0 < ε → ∀ j : Fin 3,
      Integrable (yukawaCutoffError μ ε j φ) volume ∧
        ‖∫ x, yukawaCutoffError μ ε j φ x‖ ≤ C * ε := by
  obtain ⟨D, hD, hcut⟩ := spatialCutoff_derivative_bound 1
  obtain ⟨B, hB, hball⟩ := exists_yukawaSmallBall_scaled_bound
  let M : ℝ := SchwartzMap.seminorm ℝ 0 0 φ.val
  have hφ (x : ℝ³) : ‖φ.val x‖ ≤ M :=
    SchwartzMap.norm_le_seminorm ℝ φ.val x
  have hM : 0 ≤ M := (norm_nonneg (φ.val 0)).trans (hφ 0)
  refine ⟨D * M * B, mul_nonneg (mul_nonneg hD hM) hB, ?_⟩
  intro μ hμ ε hε j
  let F := yukawaCutoffError μ ε j φ
  have hd (x : ℝ³) :
      ‖fderiv ℝ (spatialCutoff ε) x (axis j)‖ ≤ D * ε⁻¹ := by
    have ho : ‖fderiv ℝ (spatialCutoff ε) x‖ ≤ D * ε⁻¹ := by
      simpa only [norm_iteratedFDeriv_one, pow_one] using hcut ε hε x
    calc
      _ ≤ ‖fderiv ℝ (spatialCutoff ε) x‖ * ‖axis j‖ :=
        (fderiv ℝ (spatialCutoff ε) x).le_opNorm _
      _ = ‖fderiv ℝ (spatialCutoff ε) x‖ := by rw [axis_norm, mul_one]
      _ ≤ _ := ho
  have hdc : Continuous (fun x : ℝ³ =>
      (fderiv ℝ (spatialCutoff ε) x (axis j) : ℂ)) :=
    Complex.ofRealCLM.continuous.comp
      (((spatialCutoff_contDiff ε).continuous_fderiv (by simp)).clm_apply continuous_const)
  have hi₁ : Integrable (fun x : ℝ³ => (yukawaKernel μ x : ℂ) *
      (fderiv ℝ (spatialCutoff ε) x (axis j) : ℂ)) volume :=
    (yukawaKernel_integrable hμ).ofReal.mul_bdd hdc.aestronglyMeasurable
      (Eventually.of_forall (fun x => by simpa only [Complex.norm_real] using hd x))
  have hi : Integrable F volume :=
    hi₁.mul_bdd φ.val.continuous.aestronglyMeasurable (Eventually.of_forall hφ)
  have hnorm (x : ℝ³) :
      ‖F x‖ ≤ yukawaKernel μ x * (D * ε⁻¹ * M) := by
    change ‖(yukawaKernel μ x : ℂ) *
      (fderiv ℝ (spatialCutoff ε) x (axis j) : ℂ) * φ.val x‖ ≤ _
    rw [norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (yukawaKernel_nonneg μ x), Complex.norm_real]
    calc
      _ ≤ (yukawaKernel μ x * (D * ε⁻¹)) * M :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hd x) (yukawaKernel_nonneg μ x))
          (hφ x) (norm_nonneg _) (mul_nonneg (yukawaKernel_nonneg μ x)
            (mul_nonneg hD (inv_nonneg.mpr hε.le)))
      _ = _ := by ring
  have hz (x : ℝ³) (hx : x ∉ ball 0 (3 * ε)) : F x = 0 := by
    change (yukawaKernel μ x : ℂ) *
      (fderiv ℝ (spatialCutoff ε) x (axis j) : ℂ) * φ.val x = 0
    rw [cutoffDerivative_zero_outside hε hx j, Complex.ofReal_zero, mul_zero, zero_mul]
  have hrestrict : (∫ x, ‖F x‖) = ∫ x in ball 0 (3 * ε), ‖F x‖ := by
    rw [← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards [] with x
    by_cases hx : x ∈ ball (0 : ℝ³) (3 * ε)
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, hz x hx, norm_zero]
  refine ⟨hi, ?_⟩
  calc
    ‖∫ x, F x‖ ≤ ∫ x, ‖F x‖ := norm_integral_le_integral_norm _
    _ = ∫ x in ball 0 (3 * ε), ‖F x‖ := hrestrict
    _ ≤ ∫ x in ball 0 (3 * ε), yukawaKernel μ x * (D * ε⁻¹ * M) :=
      integral_mono_ae hi.norm.integrableOn
        ((yukawaKernel_integrable hμ).mul_const _).integrableOn
        (Eventually.of_forall hnorm)
    _ = (D * M) * (ε⁻¹ * ∫ x in ball 0 (3 * ε), yukawaKernel μ x) := by
      rw [integral_mul_const]
      ring
    _ ≤ (D * M) * (B * ε) :=
      mul_le_mul_of_nonneg_left (hball μ hμ ε hε) (mul_nonneg hD hM)
    _ = _ := by ring

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter Set Metric
open scoped Topology
namespace StrongCoupling.Analysis.Sobolev

/-- The inner-excised kernel; no new Sobolev or Lp carrier is used. -/
def yukawaRegularization (μ ε : ℝ) (x : ℝ³) : ℝ :=
  yukawaKernel μ x * (1 - spatialCutoff ε x)

lemma yukawaExcision_nonneg (ε : ℝ) (x : ℝ³) :
    0 ≤ 1 - spatialCutoff ε x := sub_nonneg.mpr (spatialCutoff_le_one ε x)

lemma yukawaExcision_le_one (ε : ℝ) (x : ℝ³) :
    1 - spatialCutoff ε x ≤ 1 := by linarith [spatialCutoff_nonneg ε x]

lemma yukawaRegularization_eq_zero {ε : ℝ} (hε : 0 < ε) (μ : ℝ)
    {x : ℝ³} (hx : ‖x‖ ≤ ε) : yukawaRegularization μ ε x = 0 := by
  rw [yukawaRegularization, spatialCutoff_eq_one hε hx, sub_self, mul_zero]

lemma measurable_yukawaRegularization (μ ε : ℝ) : Measurable (yukawaRegularization μ ε) := by
  have hη : Measurable (fun x : ℝ³ => (1 : ℝ) - spatialCutoff ε x) := by
    simpa only [Pi.sub_def] using
      (measurable_const (a := (1 : ℝ))).sub (spatialCutoff_contDiff ε).continuous.measurable
  have hm := (measurable_yukawaKernel μ).mul hη
  change Measurable (fun x : ℝ³ => yukawaKernel μ x * (1 - spatialCutoff ε x))
  simpa only [yukawaRegularization, Pi.mul_def, Pi.sub_def] using hm

private lemma hasFDerivAt_yukawaRegularization_zero {ε : ℝ} (hε : 0 < ε) (μ : ℝ) :
    HasFDerivAt (yukawaRegularization μ ε)
      (0 : ℝ³ →L[ℝ] ℝ) (0 : ℝ³) := by
  apply (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) (0 : ℝ³)).congr_of_eventuallyEq
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ³) hε] with x hx
  exact yukawaRegularization_eq_zero hε μ (mem_ball_zero_iff.mp hx).le

/-- The regularization is genuinely differentiable at the origin as well as elsewhere. -/
theorem differentiable_yukawaRegularization {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) :
    Differentiable ℝ (yukawaRegularization μ ε) := by
  intro x
  by_cases hx : x = 0
  · subst x
    exact (hasFDerivAt_yukawaRegularization_zero hε μ).differentiableAt
  · exact (hasFDerivAt_yukawaKernel hμ hx).differentiableAt.mul
      ((differentiableAt_const (𝕜 := ℝ) (x := x) (1 : ℝ)).sub
        ((spatialCutoff_contDiff ε).differentiable (by simp)).differentiableAt)

/-- Actual product derivative, including the excised origin. -/
theorem fderiv_yukawaRegularization {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε)
    (x : ℝ³) :
    fderiv ℝ (yukawaRegularization μ ε) x =
      (1 - spatialCutoff ε x) • fderiv ℝ (yukawaKernel μ) x -
        yukawaKernel μ x • fderiv ℝ (spatialCutoff ε) x := by
  by_cases hx : x = 0
  · subst x
    rw [(hasFDerivAt_yukawaRegularization_zero hε μ).fderiv,
      spatialCutoff_eq_one hε (by simpa using hε.le), sub_self, zero_smul,
      yukawaKernel_zero, zero_smul, sub_zero]
  · have hY := (hasFDerivAt_yukawaKernel hμ hx).differentiableAt.hasFDerivAt
    have hχ := (((spatialCutoff_contDiff ε).differentiable (by simp)).differentiableAt
      (x := x)).hasFDerivAt
    have hη := (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).sub hχ
    have hp := (hY.mul hη).fderiv
    simp only [zero_sub, Pi.sub_apply] at hp
    change fderiv ℝ (yukawaRegularization μ ε) x =
      yukawaKernel μ x • (-fderiv ℝ (spatialCutoff ε) x) +
        (1 - spatialCutoff ε x) • fderiv ℝ (yukawaKernel μ) x at hp
    rw [hp]
    simp only [smul_neg, sub_eq_add_neg]
    abel

lemma norm_yukawaRegularization_le (μ ε : ℝ) (x : ℝ³) :
    ‖yukawaRegularization μ ε x‖ ≤ yukawaKernel μ x := by
  rw [yukawaRegularization, norm_mul, Real.norm_of_nonneg (yukawaKernel_nonneg μ x),
    Real.norm_of_nonneg (yukawaExcision_nonneg ε x)]
  exact (mul_le_mul_of_nonneg_left (yukawaExcision_le_one ε x) (yukawaKernel_nonneg μ x)).trans_eq
    (mul_one _)

theorem integrable_yukawaRegularization {μ : ℝ} (hμ : 0 < μ) (ε : ℝ) :
    Integrable (yukawaRegularization μ ε) volume :=
  (yukawaKernel_integrable hμ).mono' (measurable_yukawaRegularization μ ε).aestronglyMeasurable
    (Eventually.of_forall (norm_yukawaRegularization_le μ ε))

/-- The audited first-derivative cutoff bound in the ordinary Fréchet norm. -/
lemma exists_spatialCutoff_fderiv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε > 0, ∀ x : ℝ³,
      ‖fderiv ℝ (spatialCutoff ε) x‖ ≤ C * ε⁻¹ := by
  obtain ⟨C, hC, hb⟩ := spatialCutoff_derivative_bound 1
  refine ⟨C, hC, ?_⟩
  intro ε hε x
  simpa only [norm_iteratedFDeriv_one, pow_one] using hb ε hε x

/-- The full real derivative is an integrable CLM-valued function. -/
theorem integrable_fderiv_yukawaRegularization {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε) :
    Integrable (fderiv ℝ (yukawaRegularization μ ε)) volume := by
  obtain ⟨C, hC, hb⟩ := exists_spatialCutoff_fderiv_bound
  have hi := (integrable_yukawaGradientRadialDensity hμ).add
    ((yukawaKernel_integrable hμ).const_mul (C * ε⁻¹))
  apply hi.mono' (measurable_fderiv ℝ (yukawaRegularization μ ε)).aestronglyMeasurable
  have hne : ∀ᵐ x : ℝ³ ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with x hx
  change ‖fderiv ℝ (yukawaRegularization μ ε) x‖ ≤
    yukawaGradientRadialDensity μ x + (C * ε⁻¹) * yukawaKernel μ x
  rw [fderiv_yukawaRegularization hμ hε]
  calc
    _ ≤ ‖(1 - spatialCutoff ε x) • fderiv ℝ (yukawaKernel μ) x‖ +
        ‖yukawaKernel μ x • fderiv ℝ (spatialCutoff ε) x‖ := norm_sub_le _ _
    _ = (1 - spatialCutoff ε x) * yukawaGradientRadialDensity μ x +
        yukawaKernel μ x * ‖fderiv ℝ (spatialCutoff ε) x‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (yukawaExcision_nonneg ε x),
        Real.norm_of_nonneg (yukawaKernel_nonneg μ x), norm_fderiv_yukawaKernel hμ hx]
    _ ≤ _ := by
      have h₁ := mul_le_mul_of_nonneg_right (yukawaExcision_le_one ε x)
        (yukawaGradientRadialDensity_nonneg μ x)
      have h₂ := mul_le_mul_of_nonneg_left (hb ε hε x) (yukawaKernel_nonneg μ x)
      nlinarith

lemma integrable_yukawaRegularization_directional {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε)
    (v : ℝ³) :
    Integrable (fun x => fderiv ℝ (yukawaRegularization μ ε) x v) volume := by
  apply ((integrable_fderiv_yukawaRegularization hμ hε).norm.mul_const ‖v‖).mono'
    (measurable_fderiv_apply_const ℝ (yukawaRegularization μ ε) v).aestronglyMeasurable
  exact Eventually.of_forall (fun x => (fderiv ℝ (yukawaRegularization μ ε) x).le_opNorm v)

/-- Ordinary L¹ integration by parts on compact tests, before the singular
limit. The real scalar kernel acts on the complex test by the standard real action. -/
theorem yukawaRegularization_integration_by_parts {μ ε : ℝ}
    (hμ : 0 < μ) (hε : 0 < ε) (j : Fin 3) (φ : Test) :
    (∫ x, yukawaRegularization μ ε x • (Test.coordinateDerivative j φ).val x) =
      -∫ x, (fderiv ℝ (yukawaRegularization μ ε) x (axis j)) • φ.val x := by
  obtain ⟨C, hC⟩ := φ.property.exists_bound_of_continuous φ.val.continuous
  let ψ := Test.coordinateDerivative j φ
  obtain ⟨D, hD⟩ := ψ.property.exists_bound_of_continuous ψ.val.continuous
  have hi₁ : Integrable (fun x : ℝ³ =>
      fderiv ℝ (yukawaRegularization μ ε) x (axis j) • φ.val x)
      (volume : Measure ℝ³) := by
    simpa only [Pi.smul_def'] using
      (integrable_yukawaRegularization_directional hμ hε (axis j)).smul_bdd C
        φ.val.continuous.aestronglyMeasurable (Eventually.of_forall hC)
  have hi₂ : Integrable (fun x : ℝ³ => yukawaRegularization μ ε x • ψ.val x)
      (volume : Measure ℝ³) := by
    simpa only [Pi.smul_def'] using (integrable_yukawaRegularization hμ ε).smul_bdd D
      ψ.val.continuous.aestronglyMeasurable (Eventually.of_forall hD)
  have hi₃ : Integrable (fun x : ℝ³ => yukawaRegularization μ ε x • φ.val x)
      (volume : Measure ℝ³) := by
    simpa only [Pi.smul_def'] using (integrable_yukawaRegularization hμ ε).smul_bdd C
      φ.val.continuous.aestronglyMeasurable (Eventually.of_forall hC)
  have he := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (𝕜 := ℝ) (μ := (volume : Measure ℝ³))
    (f := yukawaRegularization μ ε) (g := (φ.val : ℝ³ → ℂ))
    (v := axis j) hi₁
    (by simpa only [ψ, Test.coordinateDerivative_apply] using hi₂) hi₃
    (fun x _ => differentiable_yukawaRegularization hμ hε x)
    (fun x _ => φ.val.differentiableAt (x := x))
  simpa only [Test.coordinateDerivative_apply] using he

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter Set
open scoped Topology
namespace StrongCoupling.Analysis.Sobolev

/-- Actual directional derivatives are integrable, although they need not be square integrable. -/
theorem integrable_yukawaKernel_directional {μ : ℝ} (hμ : 0 < μ)
    (v : ℝ³) :
    Integrable (fun x => fderiv ℝ (yukawaKernel μ) x v) volume := by
  apply ((integrable_yukawaGradientRadialDensity hμ).mul_const ‖v‖).mono'
    (measurable_fderiv_apply_const ℝ (yukawaKernel μ) v).aestronglyMeasurable
  have hn : ∀ᵐ x : ℝ³ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hn] with x hx
  simpa only [norm_fderiv_yukawaKernel hμ hx] using
    (fderiv ℝ (yukawaKernel μ) x).le_opNorm v

def yukawaWeakScale (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
private lemma yukawaWeakScale_pos (n : ℕ) : 0 < yukawaWeakScale n := by
  unfold yukawaWeakScale
  positivity

private lemma measurable_yukawaExcision (ε : ℝ) :
    Measurable (fun x : ℝ³ => (1 : ℝ) - spatialCutoff ε x) := by
  simpa only [Pi.sub_def] using
    (measurable_const (a := (1 : ℝ))).sub (spatialCutoff_contDiff ε).continuous.measurable

private lemma norm_yukawaExcision_le_one (ε : ℝ) (x : ℝ³) :
    ‖1 - spatialCutoff ε x‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (yukawaExcision_nonneg ε x)]
  exact yukawaExcision_le_one ε x

private lemma tendsto_yukawaExcision {x : ℝ³} (hx : x ≠ 0) :
    Tendsto (fun n : ℕ => 1 - spatialCutoff (yukawaWeakScale n) x) atTop (𝓝 (1 : ℝ)) := by
  have ht : Tendsto (fun n : ℕ => 2 * yukawaWeakScale n) atTop (𝓝 (0 : ℝ)) := by
    simpa only [yukawaWeakScale, mul_zero] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply tendsto_const_nhds.congr'
  filter_upwards [ht.eventually (gt_mem_nhds (norm_pos_iff.mpr hx))] with n hn
  rw [spatialCutoff_eq_zero (yukawaWeakScale_pos n) hn.le, sub_zero]

private lemma integrable_yukawaExcision_smul {F : ℝ³ → ℂ}
    (hF : Integrable F volume) (ε : ℝ) :
    Integrable (fun x => (1 - spatialCutoff ε x) • F x) volume := by
  simpa only [Pi.smul_def'] using hF.bdd_smul 1
    (measurable_yukawaExcision ε).aestronglyMeasurable
    (Eventually.of_forall (norm_yukawaExcision_le_one ε))

/-- Inner excision converges under every genuine L¹ complex test integral. -/
lemma tendsto_integral_yukawaExcision {F : ℝ³ → ℂ}
    (hF : Integrable F volume) :
    Tendsto (fun n : ℕ => ∫ x, (1 - spatialCutoff (yukawaWeakScale n) x) • F x)
      atTop (𝓝 (∫ x, F x)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖F x‖)
  · intro n
    exact (integrable_yukawaExcision_smul hF _).aestronglyMeasurable
  · exact hF.norm
  · intro n
    exact Eventually.of_forall (fun x => by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_right (norm_yukawaExcision_le_one _ x) (norm_nonneg _)).trans_eq
        (one_mul _))
  · have hn : ∀ᵐ x : ℝ³ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hn] with x hx
    simpa only [one_smul] using (tendsto_yukawaExcision hx).smul
      (tendsto_const_nhds (x := F x))

/-- The ordinary weak derivative identity, with its compact test and actual
Fréchet derivative representative. Both sides are integrable L¹ products. -/
theorem yukawaKernel_integration_by_parts {μ : ℝ} (hμ : 0 < μ)
    (j : Fin 3) (φ : Test) :
    (∫ x, yukawaKernel μ x • (Test.coordinateDerivative j φ).val x) =
      -∫ x, (fderiv ℝ (yukawaKernel μ) x (axis j)) • φ.val x := by
  let ψ := Test.coordinateDerivative j φ
  let F : ℝ³ → ℂ := fun x => yukawaKernel μ x • ψ.val x
  let G : ℝ³ → ℂ := fun x =>
    (fderiv ℝ (yukawaKernel μ) x (axis j)) • φ.val x
  obtain ⟨B, hB⟩ := φ.property.exists_bound_of_continuous φ.val.continuous
  obtain ⟨D, hD⟩ := ψ.property.exists_bound_of_continuous ψ.val.continuous
  have hF : Integrable F (volume : Measure ℝ³) := by
    simpa only [F, Pi.smul_def'] using (yukawaKernel_integrable hμ).smul_bdd D
      ψ.val.continuous.aestronglyMeasurable (Eventually.of_forall hD)
  have hG : Integrable G (volume : Measure ℝ³) := by
    simpa only [G, Pi.smul_def'] using
      (integrable_yukawaKernel_directional hμ (axis j)).smul_bdd B
        φ.val.continuous.aestronglyMeasurable (Eventually.of_forall hB)
  obtain ⟨C, hC, herror⟩ := exists_yukawaCutoffError_bound φ
  have hE : Tendsto (fun n : ℕ => ∫ x, yukawaCutoffError μ (yukawaWeakScale n) j φ x)
      atTop (𝓝 (0 : ℂ)) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun n => norm_nonneg _)
      (fun n => (herror μ hμ _ (yukawaWeakScale_pos n) j).2)
    simpa only [yukawaWeakScale, mul_zero] using
      (tendsto_const_nhds (x := C)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hidentity (n : ℕ) :
      (∫ x, (1 - spatialCutoff (yukawaWeakScale n) x) • F x) =
        -((∫ x, (1 - spatialCutoff (yukawaWeakScale n) x) • G x) -
          ∫ x, yukawaCutoffError μ (yukawaWeakScale n) j φ x) := by
    let ε := yukawaWeakScale n
    have hε : 0 < ε := yukawaWeakScale_pos n
    have hi := yukawaRegularization_integration_by_parts hμ hε j φ
    have hleft : (fun x => yukawaRegularization μ ε x • ψ.val x) =
        (fun x => (1 - spatialCutoff ε x) • F x) := by
      funext x
      change (yukawaKernel μ x * (1 - spatialCutoff ε x)) • ψ.val x = _
      rw [mul_comm, mul_smul]
    have hright : (fun x => fderiv ℝ (yukawaRegularization μ ε) x (axis j) • φ.val x) =
        (fun x => (1 - spatialCutoff ε x) • G x - yukawaCutoffError μ ε j φ x) := by
      funext x
      rw [fderiv_yukawaRegularization hμ hε]
      simp only [sub_apply, smul_apply, smul_eq_mul]
      simp only [G, yukawaCutoffError, Complex.real_smul]
      push_cast
      ring
    change (∫ x, yukawaRegularization μ ε x • ψ.val x) = _ at hi
    rw [hleft, hright, integral_sub (integrable_yukawaExcision_smul hG ε)
      (herror μ hμ ε hε j).1] at hi
    exact hi
  have hA := tendsto_integral_yukawaExcision hF
  have hR := ((tendsto_integral_yukawaExcision hG).sub hE).neg
  have heq : (fun n : ℕ => ∫ x, (1 - spatialCutoff (yukawaWeakScale n) x) • F x) =
      (fun n => -((∫ x, (1 - spatialCutoff (yukawaWeakScale n) x) • G x) -
        ∫ x, yukawaCutoffError μ (yukawaWeakScale n) j φ x)) := funext hidentity
  rw [heq] at hA
  have he := tendsto_nhds_unique hA hR
  simpa only [F, G, ψ, sub_zero] using he

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter
namespace StrongCoupling.Pekar

/-- The directional kernel convolution, with the derivative on Y. -/
def yukawaDirectionalConvolution (μ : ℝ) (j : Fin 3)
    (F : ℝ³ → ℂ) (x : ℝ³) : ℂ :=
  ∫ y, (fderiv ℝ (yukawaKernel μ) y (axis j)) • F (x - y)

lemma integrable_exp_mul_yukawaDirectional {μ a : ℝ} (hμ : 0 < μ)
    (ha : 0 < a) (haμ : a < Real.sqrt μ) (j : Fin 3) :
    Integrable (fun y : ℝ³ => Real.exp (a * ‖y‖) *
      ‖fderiv ℝ (yukawaKernel μ) y (axis j)‖) volume := by
  have hm : AEStronglyMeasurable
      (fun y : ℝ³ => Real.exp (a * ‖y‖) *
        ‖fderiv ℝ (yukawaKernel μ) y (axis j)‖)
      (volume : Measure ℝ³) := by
    apply Measurable.aestronglyMeasurable
    have he : Measurable (fun y : ℝ³ => Real.exp (a * ‖y‖)) := by
      fun_prop
    simpa only [Pi.mul_def] using he.mul
      (measurable_fderiv_apply_const ℝ (yukawaKernel μ) (axis j)).norm
  apply (integrable_exp_mul_yukawa_and_gradient hμ ha haμ).mono' hm
  exact Eventually.of_forall (fun y => by
    rw [Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    rw [← yukawaGradient_component]
    exact (PiLp.norm_apply_le (gradient (yukawaKernel μ) y) j).trans
      (le_add_of_nonneg_left (norm_nonneg _)))

/-- A decaying source has an everywhere absolutely convergent directional
Yukawa convolution, with exactly the same exponent. -/
theorem yukawaDirectionalConvolution_exponential_bound {μ a C : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) (haμ : a < Real.sqrt μ) (hC : 0 ≤ C)
    (F : ℝ³ → ℂ) (hF : Continuous F)
    (hdec : ∀ x, ‖F x‖ ≤ C * Real.exp (-a * ‖x‖))
    (j : Fin 3) (x : ℝ³) :
    Integrable (fun y => (fderiv ℝ (yukawaKernel μ) y (axis j)) • F (x - y)) volume ∧
    ‖yukawaDirectionalConvolution μ j F x‖ ≤
      (C * ∫ y : ℝ³, Real.exp (a * ‖y‖) *
        ‖fderiv ℝ (yukawaKernel μ) y (axis j)‖) * Real.exp (-a * ‖x‖) := by
  let D := fun y => fderiv ℝ (yukawaKernel μ) y (axis j)
  let W := fun y : ℝ³ => Real.exp (a * ‖y‖) * ‖D y‖
  let G := fun y => D y • F (x - y)
  have hW : Integrable W volume := integrable_exp_mul_yukawaDirectional hμ ha haμ j
  have hGmeas : AEStronglyMeasurable G (volume : Measure ℝ³) := by
    have hc : Continuous (fun y => F (x - y)) := hF.comp (continuous_const.sub continuous_id)
    simpa only [G, Pi.smul_def'] using
      (integrable_yukawaKernel_directional hμ (axis j)).aestronglyMeasurable.smul hc.aestronglyMeasurable
  have hb (y : ℝ³) :
      ‖G y‖ ≤ (C * Real.exp (-a * ‖x‖)) * W y := by
    have ht : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
      calc
        ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    have hexp : Real.exp (-a * ‖x - y‖) ≤
        Real.exp (-a * ‖x‖) * Real.exp (a * ‖y‖) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    have hsource : ‖F (x - y)‖ ≤
        C * (Real.exp (-a * ‖x‖) * Real.exp (a * ‖y‖)) :=
      (hdec (x - y)).trans (mul_le_mul_of_nonneg_left hexp hC)
    change ‖D y • F (x - y)‖ ≤
      (C * Real.exp (-a * ‖x‖)) * (Real.exp (a * ‖y‖) * ‖D y‖)
    rw [norm_smul]
    exact (mul_le_mul_of_nonneg_left hsource (norm_nonneg (D y))).trans_eq (by ring)
  have hG : Integrable G volume :=
    (hW.const_mul (C * Real.exp (-a * ‖x‖))).mono' hGmeas (Eventually.of_forall hb)
  refine ⟨hG, ?_⟩
  change ‖∫ y, G y‖ ≤ (C * ∫ y, W y) * Real.exp (-a * ‖x‖)
  calc
    _ ≤ ∫ y, ‖G y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, (C * Real.exp (-a * ‖x‖)) * W y :=
      integral_mono hG.norm (hW.const_mul _) hb
    _ = _ := by rw [integral_const_mul]; ring

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped ContDiff Convolution
namespace StrongCoupling.Analysis.Sobolev

private def yukawaReflectedSourceTest (φ : Test)
    (x : ℝ³) : Test :=
  Test.ofFunction (fun y => φ.val (x - y))
    ((φ.val.smooth (⊤ : ℕ∞)).comp (contDiff_const.sub contDiff_id))
    (φ.property.comp_homeomorph (Homeomorph.subLeft x))

private lemma yukawaReflectedSourceTest_derivative (φ : Test)
    (x y : ℝ³) (j : Fin 3) :
    (Test.coordinateDerivative j (yukawaReflectedSourceTest φ x)).val y =
      -fderiv ℝ φ.val (x - y) (axis j) := by
  rw [Test.coordinateDerivative_apply]
  have hd : HasFDerivAt (fun a : ℝ³ => φ.val (x - a))
      ((fderiv ℝ φ.val (x - y)).comp
        (0 - ContinuousLinearMap.id ℝ ℝ³)) y :=
    φ.val.differentiableAt.hasFDerivAt.comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))
  change fderiv ℝ (fun a => φ.val (x - a)) y (axis j) = _
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, zero_sub, neg_apply,
    ContinuousLinearMap.id_apply, map_neg]

/-- Integration by parts transfers the derivative onto the singular
Yukawa kernel for a compact smooth source, with the correct sign. -/
lemma integral_yukawa_mul_compactTest_derivative {μ : ℝ} (hμ : 0 < μ)
    (φ : Test) (j : Fin 3) (x : ℝ³) :
    (∫ y, yukawaKernel μ y • fderiv ℝ φ.val (x - y) (axis j)) =
      yukawaDirectionalConvolution μ j φ.val x := by
  have h := yukawaKernel_integration_by_parts hμ j (yukawaReflectedSourceTest φ x)
  have hf : (fun y => yukawaKernel μ y •
      (Test.coordinateDerivative j (yukawaReflectedSourceTest φ x)).val y) =
      (fun y => -(yukawaKernel μ y • fderiv ℝ φ.val (x - y) (axis j))) := by
    funext y
    rw [yukawaReflectedSourceTest_derivative, smul_neg]
  rw [hf, integral_neg] at h
  exact neg_injective h

/-- Actual classical derivative of the ordinary Yukawa convolution, first
for the canonical compact test source. -/
theorem fderiv_yukawaConvolution_compactTest {μ : ℝ} (hμ : 0 < μ)
    (φ : Test) (j : Fin 3) (x : ℝ³) :
    fderiv ℝ (yukawaConvolution μ φ.val) x (axis j) =
      yukawaDirectionalConvolution μ j φ.val x := by
  let L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ
  have hY : LocallyIntegrable (yukawaKernel μ) (volume : Measure ℝ³) :=
    (yukawaKernel_integrable hμ).locallyIntegrable
  have hφ : ContDiff ℝ 1 φ.val := φ.val.smooth 1
  have hd := φ.property.hasFDerivAt_convolution_right L hY hφ x
  have heq : (yukawaKernel μ ⋆[L, volume] φ.val) = yukawaConvolution μ φ.val := by
    funext a
    rw [convolution_eq_swap (L := L)]
    change (∫ y, yukawaKernel μ (a - y) • φ.val y) =
      ∫ y, (yukawaKernel μ (a - y) : ℂ) * φ.val y
    apply integral_congr_ae
    exact Eventually.of_forall (fun y => by
      change yukawaKernel μ (a - y) • φ.val y = (yukawaKernel μ (a - y) : ℂ) * φ.val y
      rw [Complex.real_smul])
  rw [← heq, hd.fderiv,
    convolution_precompR_apply L hY (φ.property.fderiv ℝ) (hφ.continuous_fderiv one_ne_zero)]
  change (∫ y, yukawaKernel μ y • fderiv ℝ φ.val (x - y) (axis j)) = _
  exact integral_yukawa_mul_compactTest_derivative hμ φ j x

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter
open scoped ContDiff Convolution
namespace StrongCoupling.Analysis.Sobolev

def yukawaSourceCutoff (F : ℝ³ → ℂ) (hF : ContDiff ℝ ∞ F)
    (R : ℝ) (hR : 0 < R) : Test :=
  Test.mulSmooth F hF (compactScaledCutoff R hR)

private lemma exponentialSource_bounded {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    {F : ℝ³ → ℂ} (hdec : ∀ x, ‖F x‖ ≤ C * Real.exp (-a * ‖x‖)) :
    ∀ x, ‖F x‖ ≤ C := by
  intro x
  have he : Real.exp (-a * ‖x‖) ≤ 1 := by
    simpa only [Real.exp_zero] using
      (Real.exp_le_exp.mpr (show -a * ‖x‖ ≤ 0 by nlinarith [norm_nonneg x]))
  exact (hdec x).trans ((mul_le_mul_of_nonneg_left he hC).trans_eq (mul_one C))

lemma yukawaSourceCutoff_norm_le {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (F : ℝ³ → ℂ) (hF : ContDiff ℝ ∞ F)
    (hdec : ∀ x, ‖F x‖ ≤ C * Real.exp (-a * ‖x‖))
    (R : ℝ) (hR : 0 < R) (x : ℝ³) :
    ‖(yukawaSourceCutoff F hF R hR).val x‖ ≤ C := by
  change ‖F x * (spatialCutoff R x : ℂ)‖ ≤ C
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (spatialCutoff_nonneg R x)]
  exact ((mul_le_mul_of_nonneg_left (spatialCutoff_le_one R x) (norm_nonneg (F x))).trans_eq
    (mul_one _)).trans (exponentialSource_bounded ha hC hdec x)

/-- The same exponent gives a uniform source cutoff error. -/
lemma yukawaSourceCutoff_error {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (F : ℝ³ → ℂ) (hF : ContDiff ℝ ∞ F)
    (hdec : ∀ x, ‖F x‖ ≤ C * Real.exp (-a * ‖x‖))
    (R : ℝ) (hR : 0 < R) (x : ℝ³) :
    ‖(yukawaSourceCutoff F hF R hR).val x - F x‖ ≤ C * Real.exp (-a * R) := by
  change ‖F x * (spatialCutoff R x : ℂ) - F x‖ ≤ _
  by_cases hx : ‖x‖ ≤ R
  · rw [spatialCutoff_eq_one hR hx]
    simp only [Complex.ofReal_one, mul_one, sub_self, norm_zero]
    positivity
  · have heq : F x * (spatialCutoff R x : ℂ) - F x =
        (spatialCutoff R x - 1 : ℝ) • F x := by
      simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
      ring
    rw [heq, norm_smul, Real.norm_eq_abs]
    have hχ : |spatialCutoff R x - 1| ≤ 1 := abs_le.mpr ⟨by
      linarith [spatialCutoff_nonneg R x], by linarith [spatialCutoff_le_one R x]⟩
    have he : Real.exp (-a * ‖x‖) ≤ Real.exp (-a * R) :=
      Real.exp_le_exp.mpr (by nlinarith [lt_of_not_ge hx])
    exact ((mul_le_mul_of_nonneg_right hχ (norm_nonneg (F x))).trans_eq (one_mul _)).trans
      ((hdec x).trans (mul_le_mul_of_nonneg_left he hC))

private lemma kernel_convolution_sub_le (K : ℝ³ → ℝ)
    (hK : Integrable K volume) (F G : ℝ³ → ℂ)
    (hF : Continuous F) (hG : Continuous G) (C δ : ℝ)
    (hFb : ∀ x, ‖F x‖ ≤ C) (hGb : ∀ x, ‖G x‖ ≤ C)
    (hδ : ∀ x, ‖G x - F x‖ ≤ δ) (x : ℝ³) :
    ‖(∫ y, K y • G (x - y)) - ∫ y, K y • F (x - y)‖ ≤ δ * ∫ y, ‖K y‖ := by
  have hFi : Integrable (fun y => K y • F (x - y)) (volume : Measure ℝ³) := by
    have hcont : Continuous (fun y : ℝ³ => F (x - y)) :=
      hF.comp (continuous_const.sub continuous_id)
    simpa only [Pi.smul_def'] using hK.smul_bdd C
      hcont.aestronglyMeasurable
      (Eventually.of_forall (fun y => hFb (x - y)))
  have hGi : Integrable (fun y => K y • G (x - y)) (volume : Measure ℝ³) := by
    have hcont : Continuous (fun y : ℝ³ => G (x - y)) :=
      hG.comp (continuous_const.sub continuous_id)
    simpa only [Pi.smul_def'] using hK.smul_bdd C
      hcont.aestronglyMeasurable
      (Eventually.of_forall (fun y => hGb (x - y)))
  rw [← integral_sub hGi hFi, ← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (hGi.sub hFi).norm (hK.norm.const_mul δ)
  intro y
  change ‖K y • G (x - y) - K y • F (x - y)‖ ≤ δ * ‖K y‖
  rw [← smul_sub, norm_smul]
  exact (mul_le_mul_of_nonneg_left (hδ (x - y)) (norm_nonneg (K y))).trans_eq (mul_comm _ _)

lemma yukawaConvolution_kernel_first (μ : ℝ) (F : ℝ³ → ℂ)
    (x : ℝ³) :
    yukawaConvolution μ F x = ∫ y, yukawaKernel μ y • F (x - y) := by
  let L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ
  have he := convolution_eq_swap (L := L) (μ := (volume : Measure ℝ³))
    (f := yukawaKernel μ) (g := F) (x := x)
  change (∫ y, yukawaKernel μ y • F (x - y)) = ∫ y, yukawaKernel μ (x - y) • F y at he
  rw [he]
  unfold yukawaConvolution
  apply integral_congr_ae
  exact Eventually.of_forall (fun y => by
    change (yukawaKernel μ (x - y) : ℂ) * F y = yukawaKernel μ (x - y) • F y
    rw [Complex.real_smul])

/-- Both the functions and their directional-kernel convolutions
have uniform cutoff errors tending to zero with this explicit exponential. -/
theorem yukawaSourceCutoff_convolution_errors {μ a C : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) (hC : 0 ≤ C)
    (F : ℝ³ → ℂ) (hF : ContDiff ℝ ∞ F)
    (hdec : ∀ x, ‖F x‖ ≤ C * Real.exp (-a * ‖x‖)) (R : ℝ) (hR : 0 < R) :
    (∀ x, ‖yukawaConvolution μ (yukawaSourceCutoff F hF R hR).val x -
        yukawaConvolution μ F x‖ ≤
      (C * Real.exp (-a * R)) * ∫ y, ‖yukawaKernel μ y‖) ∧
    (∀ (j : Fin 3) x, ‖yukawaDirectionalConvolution μ j (yukawaSourceCutoff F hF R hR).val x -
        yukawaDirectionalConvolution μ j F x‖ ≤
      (C * Real.exp (-a * R)) * ∫ y, ‖fderiv ℝ (yukawaKernel μ) y (axis j)‖) := by
  have hb := exponentialSource_bounded ha hC hdec
  have hg := yukawaSourceCutoff_norm_le ha hC F hF hdec R hR
  have herr := yukawaSourceCutoff_error ha hC F hF hdec R hR
  constructor
  · intro x
    rw [yukawaConvolution_kernel_first, yukawaConvolution_kernel_first]
    exact kernel_convolution_sub_le (yukawaKernel μ) (yukawaKernel_integrable hμ)
      F (yukawaSourceCutoff F hF R hR).val hF.continuous
      (yukawaSourceCutoff F hF R hR).val.continuous C _ hb hg herr x
  · intro j x
    exact kernel_convolution_sub_le _ (integrable_yukawaKernel_directional hμ (axis j))
      F (yukawaSourceCutoff F hF R hR).val hF.continuous
      (yukawaSourceCutoff F hF R hR).val.continuous C _ hb hg herr x

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter
open scoped Topology ContDiff Convolution
namespace StrongCoupling.Analysis.Sobolev

private lemma differentiable_yukawaConvolution_compactTest {μ : ℝ} (hμ : 0 < μ)
    (φ : Test) : Differentiable ℝ (yukawaConvolution μ φ.val) := by
  let L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ
  have heq : (yukawaKernel μ ⋆[L, volume] φ.val) = yukawaConvolution μ φ.val := by
    funext x
    exact (yukawaConvolution_kernel_first μ φ.val x).symm
  intro x
  have hd := φ.property.hasFDerivAt_convolution_right L
    (yukawaKernel_integrable hμ).locallyIntegrable (φ.val.smooth 1) x
  rw [heq] at hd
  exact hd.differentiableAt

/-- The ordinary Yukawa convolution has the asserted derivative on
every coordinate line. This is a proved uniform derivative-limit assertion,
not a distributional identity supplied as a hypothesis. -/
theorem yukawaConvolution_hasDerivAt_segment {μ a C : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) (hC : 0 ≤ C)
    (F : ℝ³ → ℂ) (hF : ContDiff ℝ ∞ F)
    (hdec : ∀ x, ‖F x‖ ≤ C * Real.exp (-a * ‖x‖))
    (j : Fin 3) (x : ℝ³) (t : ℝ) :
    HasDerivAt (fun s : ℝ => yukawaConvolution μ F (x + s • axis j))
      (yukawaDirectionalConvolution μ j F (x + t • axis j)) t := by
  let R := fun n : ℕ => (n : ℝ) + 1
  have hR (n : ℕ) : 0 < R n := by dsimp [R]; positivity
  let φ := fun n => yukawaSourceCutoff F hF (R n) (hR n)
  have hrad : Tendsto (fun n : ℕ => a * R n) atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_mul_atTop ha
  have heps : Tendsto (fun n : ℕ => C * Real.exp (-a * R n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hrad).const_mul C
  have hDY : Tendsto (fun n : ℕ => (C * Real.exp (-a * R n)) *
      ∫ y : ℝ³, ‖fderiv ℝ (yukawaKernel μ) y (axis j)‖)
      atTop (𝓝 0) := by
    simpa only [zero_mul] using heps.mul_const
      (∫ y : ℝ³, ‖fderiv ℝ (yukawaKernel μ) y (axis j)‖)
  have hY : Tendsto (fun n : ℕ => (C * Real.exp (-a * R n)) *
      ∫ y : ℝ³, ‖yukawaKernel μ y‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using heps.mul_const
      (∫ y : ℝ³, ‖yukawaKernel μ y‖)
  have herr (n : ℕ) := yukawaSourceCutoff_convolution_errors hμ ha hC F hF hdec (R n) (hR n)
  have huniform : TendstoUniformly
      (fun (n : ℕ) (s : ℝ) => yukawaDirectionalConvolution μ j (φ n).val (x + s • axis j))
      (fun s => yukawaDirectionalConvolution μ j F (x + s • axis j)) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [hDY.eventually (gt_mem_nhds hε)] with n hn s
    rw [dist_eq_norm, norm_sub_rev]
    exact ((herr n).2 j (x + s • axis j)).trans_lt hn
  have hderiv : ∀ᶠ n : ℕ in atTop, ∀ s : ℝ,
      HasDerivAt (fun q : ℝ => yukawaConvolution μ (φ n).val (x + q • axis j))
        (yukawaDirectionalConvolution μ j (φ n).val (x + s • axis j)) s := by
    apply Eventually.of_forall
    intro n s
    have hd := (differentiable_yukawaConvolution_compactTest hμ (φ n)).hasDerivAt_along_affine_line
      x (axis j) s
    rw [fderiv_yukawaConvolution_compactTest hμ (φ n) j] at hd
    exact hd
  have hpoint : ∀ s : ℝ, Tendsto
      (fun n => yukawaConvolution μ (φ n).val (x + s • axis j)) atTop
      (𝓝 (yukawaConvolution μ F (x + s • axis j))) := by
    intro s
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (herr n).1 (x + s • axis j)) hY
  exact hasDerivAt_of_tendstoUniformly huniform hderiv hpoint t

/-- If an already differentiable representative equals the Yukawa
convolution, its ordinary coordinate derivative is the directional-kernel
convolution. The preceding theorem supplies the derivative identity. -/
theorem fderiv_yukawaConvolution_of_differentiable_representative {μ a C : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) (hC : 0 ≤ C)
    (F : ℝ³ → ℂ) (hF : ContDiff ℝ ∞ F)
    (hdec : ∀ x, ‖F x‖ ≤ C * Real.exp (-a * ‖x‖))
    (g : ℝ³ → ℂ) (hg : Differentiable ℝ g)
    (heq : g = yukawaConvolution μ F) (j : Fin 3) (x : ℝ³) :
    fderiv ℝ g x (axis j) = yukawaDirectionalConvolution μ j F x := by
  have h1 := hg.hasDerivAt_along_affine_line x (axis j) (0 : ℝ)
  have h2 := yukawaConvolution_hasDerivAt_segment hμ ha hC F hF hdec j x (0 : ℝ)
  rw [← heq] at h2
  simpa only [zero_smul, add_zero] using h1.unique h2

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter Set
open scoped ContDiff Topology
namespace StrongCoupling.Analysis.Sobolev

private lemma hasDerivAt_kernel_convolution_source
    (K : ℝ³ → ℝ) (hK : Integrable K volume)
    (F : ℝ³ → ℂ) (hF : ContDiff ℝ 1 F)
    (C B : ℝ) (hFb : ∀ y, ‖F y‖ ≤ C)
    (l : Fin 3) (hDb : ∀ y, ‖fderiv ℝ F y (axis l)‖ ≤ B)
    (x : ℝ³) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ y, K y • F (x + s • axis l - y))
      (∫ y, K y • fderiv ℝ F (x + t • axis l - y) (axis l)) t := by
  have hDc : Continuous (fun y => fderiv ℝ F y (axis l)) :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hmeas (s : ℝ) : AEStronglyMeasurable
      (fun y => K y • F (x + s • axis l - y))
      (volume : Measure ℝ³) := by
    have hc : Continuous (fun y : ℝ³ => F (x + s • axis l - y)) :=
      hF.continuous.comp (continuous_const.sub continuous_id)
    simpa only [Pi.smul_def'] using hK.aestronglyMeasurable.smul hc.aestronglyMeasurable
  have hint : Integrable (fun y => K y • F (x + t • axis l - y))
      (volume : Measure ℝ³) := by
    have hc : Continuous (fun y : ℝ³ => F (x + t • axis l - y)) :=
      hF.continuous.comp (continuous_const.sub continuous_id)
    simpa only [Pi.smul_def'] using hK.smul_bdd C hc.aestronglyMeasurable
      (Eventually.of_forall (fun y => hFb _))
  have hDmeas : AEStronglyMeasurable
      (fun y => K y • fderiv ℝ F (x + t • axis l - y) (axis l))
      (volume : Measure ℝ³) := by
    have hc : Continuous (fun y : ℝ³ =>
        fderiv ℝ F (x + t • axis l - y) (axis l)) :=
      hDc.comp (continuous_const.sub continuous_id)
    simpa only [Pi.smul_def'] using hK.aestronglyMeasurable.smul hc.aestronglyMeasurable
  have hbound : ∀ᵐ y : ℝ³ ∂volume, ∀ s ∈ (univ : Set ℝ),
      ‖K y • fderiv ℝ F (x + s • axis l - y) (axis l)‖ ≤ ‖K y‖ * B := by
    apply Eventually.of_forall
    intro y s _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hDb _) (norm_nonneg (K y))
  have hdiff : ∀ᵐ y : ℝ³ ∂volume, ∀ s ∈ (univ : Set ℝ),
      HasDerivAt (fun q : ℝ => K y • F (x + q • axis l - y))
        (K y • fderiv ℝ F (x + s • axis l - y) (axis l)) s := by
    apply Eventually.of_forall
    intro y s _
    have hd := ((hF.differentiable one_ne_zero).hasDerivAt_along_affine_line
      (x - y) (axis l) s).const_smul (K y)
    have halg (q : ℝ) : x + q • axis l - y = (x - y) + q • axis l := by
      abel
    simpa only [Pi.smul_def, halg] using hd
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℝ) (E := ℂ) (μ := (volume : Measure ℝ³))
    (F := fun (q : ℝ) (y : ℝ³) => K y • F (x + q • axis l - y))
    (F' := fun (q : ℝ) (y : ℝ³) =>
      K y • fderiv ℝ F (x + q • axis l - y) (axis l))
    (x₀ := t) (s := (univ : Set ℝ))
    (bound := fun y : ℝ³ => ‖K y‖ * B) (Filter.univ_mem)
    (Eventually.of_forall hmeas) hint hDmeas hbound (hK.norm.mul_const B) hdiff).2

/-- Differentiate the first-kernel-derivative convolution by moving
one further coordinate derivative onto the smooth bounded source. -/
theorem yukawaDirectionalConvolution_hasDerivAt_source {μ : ℝ} (hμ : 0 < μ)
    (F : ℝ³ → ℂ) (hF : ContDiff ℝ 1 F)
    (C B : ℝ) (hFb : ∀ y, ‖F y‖ ≤ C) (j l : Fin 3)
    (hDb : ∀ y, ‖fderiv ℝ F y (axis l)‖ ≤ B)
    (x : ℝ³) (t : ℝ) :
    HasDerivAt (fun s : ℝ => yukawaDirectionalConvolution μ j F (x + s • axis l))
      (yukawaDirectionalConvolution μ j
        (fun y => fderiv ℝ F y (axis l)) (x + t • axis l)) t :=
  hasDerivAt_kernel_convolution_source _ (integrable_yukawaKernel_directional hμ (axis j))
    F hF C B hFb l hDb x t

end StrongCoupling.Analysis.Sobolev

end
