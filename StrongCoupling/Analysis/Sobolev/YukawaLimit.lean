module

public import StrongCoupling.Analysis.Riesz.PowerBounds
public import MathPhys.Analysis.Fourier.Physical
public import StrongCoupling.Analysis.Riesz.Compatibility
public import StrongCoupling.Analysis.Riesz.NearField
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.YukawaConvolution
public import StrongCoupling.Analysis.Sobolev.YukawaKernel

/-!
# The zero-mass limit of the Yukawa potential

The kernel converges pointwise to the Coulomb kernel. An integrable majorant
for L¹ ∩ L³ densities allows the limit to pass through the convolution.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Set Metric
namespace StrongCoupling.Analysis.Sobolev

lemma yukawaKernel_le_inverse_norm (μ : ℝ) (x : ℝ³) :
    yukawaKernel μ x ≤ (4 * Real.pi)⁻¹ * ‖x‖⁻¹ := by
  have he : Real.exp (-(Real.sqrt μ * ‖x‖)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
  calc
    yukawaKernel μ x ≤ 1 / (4 * Real.pi * ‖x‖) :=
      div_le_div_of_nonneg_right he (by positivity)
    _ = _ := by simp only [one_div, mul_inv]

/-- One constant works for every positive elliptic parameter and ball radius. -/
theorem exists_yukawaSmallBall_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : ℝ, 0 < μ → ∀ R : ℝ, 0 < R →
      (∫ x : ℝ³ in ball 0 R, yukawaKernel μ x) ≤ C * R ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := interior_power_integrable_bound 1 (by norm_num) (by norm_num)
  have hc : 0 ≤ (4 * Real.pi)⁻¹ := by positivity
  refine ⟨(4 * Real.pi)⁻¹ * C, mul_nonneg hc hC, ?_⟩
  intro μ hμ R hR
  have hi : IntegrableOn (fun x : ℝ³ => ‖x‖⁻¹) (ball 0 R) volume := by
    simpa only [Real.rpow_neg_one] using (hbound R hR).1
  have hb : (∫ x : ℝ³ in ball 0 R, ‖x‖⁻¹) ≤ C * R ^ 2 := by
    simpa only [Real.rpow_neg_one, show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two]
      using (hbound R hR).2
  calc
    _ ≤ ∫ x : ℝ³ in ball 0 R, (4 * Real.pi)⁻¹ * ‖x‖⁻¹ :=
      integral_mono_ae (yukawaKernel_integrable hμ).integrableOn (hi.const_mul _)
        (Filter.Eventually.of_forall (yukawaKernel_le_inverse_norm μ))
    _ = (4 * Real.pi)⁻¹ * ∫ x : ℝ³ in ball 0 R, ‖x‖⁻¹ :=
      integral_const_mul _ _
    _ ≤ (4 * Real.pi)⁻¹ * (C * R ^ 2) := mul_le_mul_of_nonneg_left hb hc
    _ = _ := by ring

/-- Multiplying the mass of a radius-three-epsilon ball by epsilon⁻¹
leaves a bound linear in epsilon, with a finite uniform constant. -/
theorem exists_yukawaSmallBall_scaled_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : ℝ, 0 < μ → ∀ ε : ℝ, 0 < ε →
      ε⁻¹ * (∫ x : ℝ³ in ball 0 (3 * ε), yukawaKernel μ x) ≤ C * ε := by
  obtain ⟨C, hC, hb⟩ := exists_yukawaSmallBall_bound
  refine ⟨9 * C, mul_nonneg (by norm_num) hC, ?_⟩
  intro μ hμ ε hε
  calc
    _ ≤ ε⁻¹ * (C * (3 * ε) ^ 2) :=
      mul_le_mul_of_nonneg_left (hb μ hμ (3 * ε) (by positivity)) (inv_nonneg.mpr hε.le)
    _ = _ := by field_simp [hε.ne']; ring

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter
open scoped Topology
namespace StrongCoupling.Analysis.Sobolev

lemma yukawaKernel_tendsto_zero_parameter (μ : ℕ → ℝ)
    (hμ : Tendsto μ atTop (𝓝 0)) (x : ℝ³) :
    Tendsto (fun n => yukawaKernel (μ n) x) atTop
      (𝓝 ((4 * Real.pi)⁻¹ * ‖x‖⁻¹)) := by
  have hs := (Real.continuous_sqrt.tendsto 0).comp hμ
  have hn : Tendsto (fun n => -(Real.sqrt (μ n) * ‖x‖)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero, zero_mul, neg_zero] using (hs.mul_const ‖x‖).neg
  have he := (Real.continuous_exp.tendsto 0).comp hn
  have ht := he.div_const (4 * Real.pi * ‖x‖)
  simpa only [Function.comp_def, Real.sqrt_zero, zero_mul, neg_zero, Real.exp_zero,
    yukawaKernel, yukawaRadialProfile, one_div, mul_inv] using ht

/-- The spatial half of the Coulomb inverse identification, on the actual
absolutely convergent integrals, including the exact factor 1/(4*pi). -/
theorem yukawaConvolution_tendsto_coulomb (μ : ℕ → ℝ)
    (hμ : Tendsto μ atTop (𝓝 0)) {ρ : ℝ³ → ℂ}
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume)
    (x : ℝ³) :
    Tendsto (fun n => yukawaConvolution (μ n) ρ x) atTop
      (𝓝 (((4 * Real.pi)⁻¹ : ℝ) • coulombPotential ρ x)) := by
  let b := fun y : ℝ³ =>
    (4 * Real.pi)⁻¹ * ‖(‖x-y‖⁻¹ : ℂ) * ρ y‖
  have hb : Integrable b volume :=
    (integrable_coulombPotential h₁ h₃ x).norm.const_mul _
  have hm (n : ℕ) : AEStronglyMeasurable
      (fun y => (yukawaKernel (μ n) (x-y) : ℂ) * ρ y) volume :=
    ((measurable_yukawaKernel (μ n)).comp (measurable_const.sub measurable_id)).complex_ofReal.aestronglyMeasurable.mul
      h₁.aestronglyMeasurable
  have hbound (n : ℕ) : ∀ᵐ y ∂volume,
      ‖(yukawaKernel (μ n) (x-y) : ℂ) * ρ y‖ ≤ b y := by
    filter_upwards [] with y
    simp only [b, norm_mul, norm_inv, Complex.norm_real, norm_norm, Real.norm_of_nonneg
      (yukawaKernel_nonneg (μ n) (x-y))]
    exact (mul_le_mul_of_nonneg_right (yukawaKernel_le_inverse_norm (μ n) (x-y)) (norm_nonneg _)).trans_eq (mul_assoc _ _ _)
  have ht : ∀ᵐ y ∂volume, Tendsto (fun n => (yukawaKernel (μ n) (x-y) : ℂ) * ρ y) atTop
      (𝓝 (((4 * Real.pi)⁻¹ : ℝ) • ((‖x-y‖⁻¹ : ℂ) * ρ y))) := by
    filter_upwards [] with y
    have h := ((Complex.continuous_ofReal.tendsto _).comp
      (yukawaKernel_tendsto_zero_parameter μ hμ (x-y))).mul_const (ρ y)
    simpa only [Function.comp_def, Complex.ofReal_mul, Complex.ofReal_inv, Complex.real_smul, mul_assoc] using h
  have hi := tendsto_integral_of_dominated_convergence b (fun n => hm n) hb hbound ht
  simpa only [yukawaConvolution, MeasureTheory.integral_smul, coulombPotential] using hi

end StrongCoupling.Analysis.Sobolev

end
