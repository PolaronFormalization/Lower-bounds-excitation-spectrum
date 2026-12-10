module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Topology.Homeomorph.Lemmas
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Riesz.Fourier
public import StrongCoupling.Analysis.Sobolev

/-!
# Physical Fourier integrals and the inverse-radius singularity
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

open MeasureTheory Filter
open scoped Topology FourierTransform InnerProductSpace
namespace StrongCoupling.Analysis.Riesz

/-- The inverse transform uses the opposite phase. -/
def inverseFourierIntegral (f : ℝ³ → ℂ) (x : ℝ³) : ℂ := fourierIntegral f (-x)

lemma fourierPhase_joint_continuous :
    Continuous (fun q : ℝ³ × ℝ³ => fourierPhase q.1 q.2) := by
  unfold fourierPhase
  fun_prop

lemma fourierIntegral_norm_bound (f : ℝ³ → ℂ) (hf : Integrable f volume) (p : ℝ³) :
    ‖fourierIntegral f p‖ ≤ dilationAmplitude ℝ³ (2 * Real.pi) * ∫ x, ‖f x‖ := by
  have ha : 0 ≤ dilationAmplitude ℝ³ (2 * Real.pi) :=
    Real.rpow_nonneg fourierScale_pos.le _
  rw [fourierIntegral, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha]
  apply mul_le_mul_of_nonneg_left _ ha
  exact norm_integral_le_of_norm_le hf.norm (Eventually.of_forall (fun x => by
    change ‖fourierPhase p x • f x‖ ≤ ‖f x‖
    rw [norm_smul, fourierPhase_norm, one_mul]))

lemma fourierIntegral_continuous (f : ℝ³ → ℂ) (hf : Integrable f volume) :
    Continuous (fourierIntegral f) := by
  apply continuous_iff_seqContinuous.mpr
  intro p q h
  have hlim : Tendsto (fun n => ∫ x, fourierPhase (p n) x • f x)
      atTop (𝓝 (∫ x, fourierPhase q x • f x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
      (fun n => (fourierPhase_smul_integrable f hf (p n)).1) hf.norm
    · exact fun n => Eventually.of_forall (fun x => by
        change ‖fourierPhase (p n) x • f x‖ ≤ ‖f x‖
        rw [norm_smul, fourierPhase_norm, one_mul])
    · apply Eventually.of_forall
      intro x
      have hc : Continuous (fun y : ℝ³ => fourierPhase y x • f x) :=
        (fourierPhase_joint_continuous.comp (continuous_id.prodMk continuous_const)).smul continuous_const
      exact hc.continuousAt.tendsto.comp h
  exact hlim.const_smul (dilationAmplitude ℝ³ (2 * Real.pi) : ℂ)

def schwartzFourier (f : SchwartzMap ℝ³ ℂ) : SchwartzMap ℝ³ ℂ :=
  schwartzDilation (2 * Real.pi) fourierScale_pos (𝓕 f)

lemma physicalFourier_schwartz (f : SchwartzMap ℝ³ ℂ) :
    physicalFourier ℝ³ ℂ (f.toLp 2) = (schwartzFourier f).toLp 2 := by
  change dilation (2 * Real.pi) fourierScale_pos (𝓕 (f.toLp 2)) = _
  rw [SchwartzMap.toLp_fourier_eq, dilation_schwartz]
  rfl

end StrongCoupling.Analysis.Riesz

section

open MeasureTheory Filter
open scoped Topology FourierTransform InnerProductSpace
namespace StrongCoupling.Analysis.Riesz

lemma fourierIntegral_eq_scaled_fourier (f : ℝ³ → ℂ)
    (k : ℝ³) :
    fourierIntegral f k = (dilationAmplitude ℝ³ (2 * Real.pi) : ℂ) •
      (𝓕 f) ((2 * Real.pi)⁻¹ • k) := by
  rw [Real.fourier_eq', fourierIntegral]
  apply congrArg (fun z : ℂ => (dilationAmplitude ℝ³ (2 * Real.pi) : ℂ) • z)
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by
    have he : -2 * Real.pi * ⟪x, (2 * Real.pi)⁻¹ • k⟫_ℝ = -⟪x, k⟫_ℝ := by
      rw [inner_smul_right]
      field_simp
    change fourierPhase k x • f x =
      Complex.exp ((↑(-2 * Real.pi * ⟪x, (2 * Real.pi)⁻¹ • k⟫_ℝ) : ℂ) * Complex.I) • f x
    rw [he]
    simp only [fourierPhase, Complex.ofReal_neg])

lemma schwartzFourier_apply (f : SchwartzMap ℝ³ ℂ) (p : ℝ³) :
    schwartzFourier f p = fourierIntegral f p := by
  rw [schwartzFourier, schwartzDilation_apply, fourierIntegral_eq_scaled_fourier]
  rfl

lemma fourierIntegral_tendsto_zero (f : ℝ³ → ℂ) :
    Tendsto (fourierIntegral f) (cocompact ℝ³) (𝓝 0) := by
  have hF : Tendsto (𝓕 f) (cocompact ℝ³) (𝓝 (0 : ℂ)) :=
    tendsto_integral_exp_inner_smul_cocompact f
  have hs : Tendsto (fun k : ℝ³ => (2 * Real.pi)⁻¹ • k)
      (cocompact ℝ³) (cocompact ℝ³) :=
    (Homeomorph.smulOfNeZero ((2 * Real.pi)⁻¹)
      (inv_ne_zero fourierScale_pos.ne') :
        ℝ³ ≃ₜ ℝ³).map_cocompact.le
  simpa only [Function.comp_def, ← fourierIntegral_eq_scaled_fourier, smul_zero] using
    (hF.comp hs).const_smul (dilationAmplitude ℝ³ (2 * Real.pi) : ℂ)

lemma inverseFourierIntegral_tendsto_zero (f : ℝ³ → ℂ) :
    Tendsto (inverseFourierIntegral f) (cocompact ℝ³) (𝓝 0) := by
  have hn : Tendsto (fun x : ℝ³ => -x)
      (cocompact ℝ³) (cocompact ℝ³) :=
    (Homeomorph.neg ℝ³).map_cocompact.le
  exact (fourierIntegral_tendsto_zero f).comp hn

/-- Ordinary inverse integrals of L1 functions are continuous and vanish at infinity. -/
theorem inverseFourierIntegral_continuous_vanishes (f : ℝ³ → ℂ)
    (hf : Integrable f volume) :
    Continuous (inverseFourierIntegral f) ∧
      Tendsto (inverseFourierIntegral f) (cocompact ℝ³) (𝓝 0) :=
  ⟨(fourierIntegral_continuous f hf).comp continuous_neg,
    inverseFourierIntegral_tendsto_zero f⟩

end StrongCoupling.Analysis.Riesz

end

section

open MeasureTheory Set Metric Filter

namespace StrongCoupling.Analysis.Riesz

/-- Multiplying an three-dimensional Schwartz function by |x|⁻¹ gives
an L² function. The totalized inverse at zero is harmless. -/
theorem memLp_inverse_radius_smul (f : SchwartzMap ℝ³ ℂ) :
    MemLp (fun x => (‖x‖⁻¹ : ℝ) • f x) 2 volume := by
  let C : ℝ := SchwartzMap.seminorm ℝ 0 0 f
  have hf (x : ℝ³) : ‖f x‖ ≤ C := SchwartzMap.norm_le_seminorm ℝ f x
  let H : ℝ³ → ℝ := fun x => ‖(‖x‖⁻¹ : ℝ) • f x‖ ^ 2
  have hm : AEStronglyMeasurable (fun x : ℝ³ => (‖x‖⁻¹ : ℝ) • f x) volume := by
    have hs : AEStronglyMeasurable (fun x : ℝ³ => (‖x‖⁻¹ : ℝ)) volume :=
      measurable_norm.inv.aestronglyMeasurable
    simpa only [Pi.smul_def'] using hs.smul f.continuous.aestronglyMeasurable
  have hHm : AEStronglyMeasurable H volume := by
    change AEStronglyMeasurable (fun x => ‖(‖x‖⁻¹ : ℝ) • f x‖ ^ 2) volume
    exact hm.norm.pow 2
  have he (x : ℝ³) : H x = (‖x‖⁻¹) ^ 2 * ‖f x‖ ^ 2 := by
    change ‖(‖x‖⁻¹ : ℝ) • f x‖ ^ 2 = _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), mul_pow]
  have hlocal := MathPhys.integrableOn_closedBall_norm_rpow (μ := (volume : Measure ℝ³)) (s := -(2 : ℝ)) (by norm_num) 1
  have hnear : IntegrableOn H (ball 0 1) volume := by
    apply ((hlocal.mono_set ball_subset_closedBall).const_mul (C ^ 2)).mono' hHm.restrict
    exact Eventually.of_forall (fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      change H x ≤ C ^ 2 * ‖x‖ ^ (-(2 : ℝ))
      rw [he]
      have hs : ‖f x‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hf x) 2
      have hp : ‖x‖ ^ (-(2 : ℝ)) = (‖x‖⁻¹) ^ 2 := by norm_num [inv_pow]
      rw [hp]
      exact (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_eq (mul_comm _ _))
  have hi : Integrable (fun x : ℝ³ => ‖f x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm f.continuous.aestronglyMeasurable).mp (f.memLp 2 volume)
  have hfar : IntegrableOn H (ball (0 : ℝ³) 1)ᶜ volume := by
    apply hi.integrableOn.mono' hHm.restrict
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    have hn : 1 ≤ ‖x‖ := le_of_not_gt (fun h => hx (mem_ball_zero_iff.mpr h))
    have hinv : ‖x‖⁻¹ ≤ 1 := by simpa only [inv_one] using inv_anti₀ zero_lt_one hn
    have hs : (‖x‖⁻¹) ^ 2 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg x)) hinv 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change H x ≤ ‖f x‖ ^ 2
    rw [he]
    exact (mul_le_mul_of_nonneg_right hs (sq_nonneg ‖f x‖)).trans_eq (one_mul _)
  have hH : Integrable H volume := by
    simpa only [union_compl_self, integrableOn_univ] using hnear.union hfar
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hH

end StrongCoupling.Analysis.Riesz

namespace StrongCoupling.Analysis.Riesz

/-- The ordinary physical Fourier integral is used only for the given compact test. -/
lemma memLp_inverse_radius_physicalFourier_test (φ : Test) :
    MemLp (fun p => (‖p‖⁻¹ : ℝ) • fourierIntegral φ.val p) 2 volume := by
  have hf := memLp_inverse_radius_smul (schwartzFourier φ.val)
  have he : (fun p => (‖p‖⁻¹ : ℝ) • schwartzFourier φ.val p) =
      (fun p => (‖p‖⁻¹ : ℝ) • fourierIntegral φ.val p) := by
    funext p
    rw [schwartzFourier_apply]
  rw [he] at hf
  exact hf

/-- AE transfer to the physical unitary image of the compact test's class.
There is no pointwise Fourier-integral assertion for arbitrary L² inputs. -/
lemma memLp_inverse_radius_physicalFourierUnitary_test (φ : Test) :
    MemLp (fun p => (‖p‖⁻¹ : ℝ) •
      (physicalFourier ℝ³ ℂ) (Test.toLp 2 φ) p) 2 volume := by
  apply (memLp_inverse_radius_physicalFourier_test φ).ae_eq
  filter_upwards [physicalFourier_schwartz_ae φ.val] with p hp
  exact congrArg (fun z : ℂ => (‖p‖⁻¹ : ℝ) • z) hp.symm

end StrongCoupling.Analysis.Riesz

end
