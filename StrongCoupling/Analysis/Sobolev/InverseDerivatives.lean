module

public import MathPhys.Analysis.Fourier.Physical
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import StrongCoupling.Analysis.Riesz.Transform
public import StrongCoupling.Analysis.Sobolev

/-!
# Differentiation under the inverse Fourier integral
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory
open scoped ContDiff FourierTransform
namespace StrongCoupling.Analysis.Sobolev

/-- Integrable moments through order n give a C^n inverse representative.
The representative is defined by an ordinary integral. -/
theorem inverseFourierIntegral_contDiff (n : ℕ) (f : ℝ³ → ℂ)
    (hf : ∀ j : ℕ, j ≤ n → Integrable (fun k => ‖k‖ ^ j * ‖f k‖) volume) :
    ContDiff ℝ n (inverseFourierIntegral f) := by
  have hF : ContDiff ℝ n (𝓕 f) :=
    Real.contDiff_fourier (N := (n : ℕ∞)) (fun j hj => hf j (by exact_mod_cast hj))
  have hfreq : ContDiff ℝ n
      (fun x : ℝ³ => (2 * Real.pi)⁻¹ • (-x)) := by fun_prop
  have he : inverseFourierIntegral f =
      (fun x => (dilationAmplitude ℝ³ (2 * Real.pi) : ℂ) •
        (𝓕 f) ((2 * Real.pi)⁻¹ • (-x))) := by
    funext x
    exact fourierIntegral_eq_scaled_fourier f (-x)
  rw [he]
  exact (hF.comp hfreq).const_smul (dilationAmplitude ℝ³ (2 * Real.pi) : ℂ)

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter
open scoped FourierTransform InnerProductSpace
namespace StrongCoupling.Analysis.Sobolev

lemma integrable_inverseFourier_coordinateMoment (f : ℝ³ → ℂ)
    (hf : Integrable f volume)
    (hm : Integrable (fun k => ‖k‖ * ‖f k‖) volume) (j : Fin 3) :
    Integrable (fun k => Complex.I * (k j : ℂ) * f k) volume := by
  have hc : Continuous (fun k : ℝ³ => Complex.I * (k j : ℂ)) := by
    fun_prop
  apply hm.mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
  exact Eventually.of_forall (fun k : ℝ³ => by
    change ‖Complex.I * (k j : ℂ) * f k‖ ≤ ‖k‖ * ‖f k‖
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le k j) (norm_nonneg (f k)))

private lemma integrable_inverseFourier_derivativeIntegrand
    (f : ℝ³ → ℂ) (hf : Integrable f volume)
    (hm : Integrable (fun k => ‖k‖ * ‖f k‖) volume) :
    Integrable (VectorFourier.fourierSMulRight (innerSL ℝ) f) volume := by
  have hmeas : AEStronglyMeasurable
      (VectorFourier.fourierSMulRight (innerSL ℝ) f) volume :=
    hf.aestronglyMeasurable.fourierSMulRight
  apply (hm.const_mul (2 * Real.pi * ‖innerSL ℝ (E := ℝ³)‖)).mono' hmeas
  exact Eventually.of_forall (fun k => by
    simpa only [mul_assoc] using
      VectorFourier.norm_fourierSMulRight_le (innerSL ℝ) f k)

/-- The classical coordinate derivative has the exact positive-phase multiplier `+ik_j`.
Evaluation of a continuous linear map commutes with the integrable Fourier integral;
no point evaluation on an `L²` class occurs here. -/
theorem lineDeriv_inverseFourierIntegral (f : ℝ³ → ℂ)
    (hf : Integrable f volume)
    (hm : Integrable (fun k => ‖k‖ * ‖f k‖) volume)
    (x : ℝ³) (j : Fin 3) :
    lineDeriv ℝ (inverseFourierIntegral f) x (axis j) =
      inverseFourierIntegral (fun k => Complex.I * (k j : ℂ) * f k) x := by
  let a : ℝ := 2 * Real.pi
  let c : ℂ := (dilationAmplitude ℝ³ (2 * Real.pi) : ℂ)
  let T : ℝ³ →L[ℝ] ℝ³ :=
    a⁻¹ • (-ContinuousLinearMap.id ℝ ℝ³)
  let G := VectorFourier.fourierSMulRight (innerSL ℝ) f
  have hG : Integrable G volume := integrable_inverseFourier_derivativeIntegrand f hf hm
  have hT : HasFDerivAt (fun y : ℝ³ => a⁻¹ • (-y)) T x := by
    exact (hasFDerivAt_id x).neg.const_smul a⁻¹
  have hform : inverseFourierIntegral f =
      (fun y : ℝ³ => c • (𝓕 f) (a⁻¹ • (-y))) := by
    funext y
    exact fourierIntegral_eq_scaled_fourier f (-y)
  have hD : HasFDerivAt (inverseFourierIntegral f)
      (c • ((𝓕 G) (a⁻¹ • (-x))).comp T) x := by
    rw [hform]
    exact ((Real.hasFDerivAt_fourier hf hm (a⁻¹ • (-x))).comp x hT).const_smul c
  have hfrequency : (fun k => G k (T (axis j))) =
      (fun k => Complex.I * (k j : ℂ) * f k) := by
    funext k
    have haxis : ⟪k, axis j⟫_ℝ = k j := by
      rw [axis, EuclideanSpace.inner_single_right]
      simp
    change VectorFourier.fourierSMulRight (innerSL ℝ) f k
      (a⁻¹ • (-axis j)) = _
    rw [VectorFourier.fourierSMulRight_apply]
    change -(2 * Real.pi * Complex.I) • ⟪k, a⁻¹ • (-axis j)⟫_ℝ • f k = _
    rw [inner_smul_right, inner_neg_right, haxis, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simp only [smul_eq_mul]
    dsimp only [a]
    push_cast
    have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp [Real.pi_ne_zero, hpiC]
    simp only [mul_left_comm, mul_comm]
    exact congrArg (fun z : ℂ => f k * z) (mul_comm (Real.pi : ℂ) (k j : ℂ))
  rw [(hD.hasLineDerivAt (axis j)).lineDeriv]
  change c • ((𝓕 G) (a⁻¹ • (-x)) (T (axis j))) = _
  rw [Real.fourier_continuousLinearMap_apply hG, hfrequency]
  exact (fourierIntegral_eq_scaled_fourier
    (fun k => Complex.I * (k j : ℂ) * f k) (-x)).symm

end StrongCoupling.Analysis.Sobolev

end
