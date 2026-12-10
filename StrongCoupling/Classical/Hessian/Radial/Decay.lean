module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Regularity
public import StrongCoupling.Classical.Decay.Comparison
public import StrongCoupling.Classical.Hessian.Radial.RadialEquation

/-!
# Exponential decay of the rescaled profile and its derivatives
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter Set
open scoped ContDiff Topology
namespace StrongCoupling.Pekar

lemma unitChoquardRadialProfile_eq_scaled (r : ℝ) :
    unitChoquardRadialProfile r = unitChoquardAmplitude *
      radialElectronProfile centeredRealMinimizer (unitChoquardScale⁻¹ * r) := by
  unfold unitChoquardRadialProfile unitChoquardRepresentative radialElectronProfile
  rw [centeredRealMinimizer_barycenter, add_zero, smul_smul]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

lemma unitChoquardRadialProfile_deriv (r : ℝ) :
    deriv unitChoquardRadialProfile r =
      unitChoquardAmplitude * unitChoquardScale⁻¹ *
        deriv (radialElectronProfile centeredRealMinimizer) (unitChoquardScale⁻¹ * r) := by
  have hp := radialElectronProfile_contDiff centeredRealMinimizer
    centeredRealMinimizer_mass centeredMinimizer_energy
  have hs : HasDerivAt (fun t : ℝ => unitChoquardScale⁻¹ * t)
      unitChoquardScale⁻¹ r := by
    have hd := (hasDerivAt_id r).const_mul unitChoquardScale⁻¹
    simpa only [id_eq, mul_one] using hd
  have hd := ((((hp.differentiable (by simp)) (unitChoquardScale⁻¹ * r)).hasDerivAt).comp r hs).const_mul
    unitChoquardAmplitude
  have he : (fun t : ℝ => unitChoquardAmplitude *
      radialElectronProfile centeredRealMinimizer (unitChoquardScale⁻¹ * t)) =
      unitChoquardRadialProfile := by
    funext t
    exact (unitChoquardRadialProfile_eq_scaled t).symm
  change HasDerivAt (fun t : ℝ => unitChoquardAmplitude *
    radialElectronProfile centeredRealMinimizer (unitChoquardScale⁻¹ * t)) _ r at hd
  rw [he] at hd
  rw [hd.deriv]
  ring

lemma unitChoquardRadialProfile_deriv_neg {r : ℝ} (hr : 0 < r) :
    deriv unitChoquardRadialProfile r < 0 := by
  rw [unitChoquardRadialProfile_deriv]
  exact mul_neg_of_pos_of_neg
    (mul_pos unitChoquardAmplitude_pos (inv_pos.mpr unitChoquardScale_pos))
    (radialElectronProfile_deriv_neg centeredRealMinimizer
      centeredRealMinimizer_mass centeredMinimizer_energy
      centeredRealMinimizer_nonneg_ae (mul_pos (inv_pos.mpr unitChoquardScale_pos) hr))

theorem exists_unitChoquardRadialProfile_exp_bound :
    ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ r : ℝ, 0 ≤ r →
      |unitChoquardRadialProfile r| ≤ C * Real.exp (-a * r) := by
  let s := unitChoquardScale
  let a : ℝ := s / 2
  have hs : 0 < s := unitChoquardScale_pos
  have ha : 0 < a := half_pos hs
  have hal : a < Real.sqrt (-3 * massEnergy 1) := half_lt_self hs
  obtain ⟨C, hC, hb⟩ := (centeredRepresentative_exponential_decay ha hal).1 []
  refine ⟨a * s⁻¹, unitChoquardAmplitude * C,
    mul_pos ha (inv_pos.mpr hs), mul_nonneg unitChoquardAmplitude_pos.le hC, ?_⟩
  intro r hr
  have hnorm : ‖s⁻¹ • (r • axis 2)‖ = s⁻¹ * r := by
    rw [smul_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hs.le) hr),
      axis_norm, mul_one]
  have hbound := hb (s⁻¹ • (r • axis 2))
  change ‖centeredRepresentative (s⁻¹ • (r • axis 2))‖ ≤
    C * Real.exp (-a * ‖s⁻¹ • (r • axis 2)‖) at hbound
  have hRe : |unitChoquardRadialProfile r| ≤
      ‖unitChoquardRepresentative (r • axis 2)‖ :=
    Complex.abs_re_le_norm _
  change |unitChoquardRadialProfile r| ≤
    (unitChoquardAmplitude * C) * Real.exp (-(a * s⁻¹) * r)
  calc
    _ ≤ ‖unitChoquardRepresentative (r • axis 2)‖ := hRe
    _ = unitChoquardAmplitude *
        ‖centeredRepresentative (s⁻¹ • (r • axis 2))‖ := by
      rw [unitChoquardRepresentative, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg unitChoquardAmplitude_pos.le]
    _ ≤ unitChoquardAmplitude * (C * Real.exp (-a * (s⁻¹ * r))) := by
      rw [hnorm] at hbound
      exact mul_le_mul_of_nonneg_left hbound unitChoquardAmplitude_pos.le
    _ = _ := by
      rw [show -a * (s⁻¹ * r) = -(a * s⁻¹) * r by ring]
      ring

/-- Every polynomial square boundary term vanishes at infinity. -/
theorem unitChoquardRadialProfile_polynomial_sq_tendsto (n : ℕ) :
    Tendsto (fun r : ℝ => r ^ n * unitChoquardRadialProfile r ^ 2) atTop (𝓝 0) := by
  obtain ⟨a, C, ha, hC, hb⟩ := exists_unitChoquardRadialProfile_exp_bound
  have ht : Tendsto (fun r : ℝ => C ^ 2 * (r ^ n * Real.exp (-(2 * a) * r))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) (2 * a)
      (by positivity)).const_mul (C ^ 2)
    simpa only [Real.rpow_natCast, mul_zero] using h
  apply squeeze_zero' ?_ ?_ ht
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact mul_nonneg (pow_nonneg hr n) (sq_nonneg _)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    have hq := hb r hr
    have hsq : unitChoquardRadialProfile r ^ 2 ≤ C ^ 2 * Real.exp (-(2 * a) * r) := by
      have hs := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hC (Real.exp_pos _).le)).mpr hq
      rw [sq_abs, mul_pow] at hs
      have he : (Real.exp (-a * r)) ^ 2 = Real.exp (-(2 * a) * r) := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring
      simpa only [he] using hs
    calc
      _ ≤ r ^ n * (C ^ 2 * Real.exp (-(2 * a) * r)) :=
        mul_le_mul_of_nonneg_left hsq (pow_nonneg hr n)
      _ = _ := by ring

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped ContDiff
namespace StrongCoupling.Pekar

private lemma smooth_word (f : ℝ³ → ℂ) (hf : ContDiff ℝ ∞ f)
    (w : List (Fin 3)) : ContDiff ℝ ∞ (coordinateWordDerivative w f) := by
  induction w with
  | nil => exact hf
  | cons j w ih =>
    exact ((contDiff_infty_iff_fderiv.mp ih).2).clm_apply contDiff_const

private lemma scaled_direction (f : ℝ³ → ℂ)
    (hf : ContDiff ℝ ∞ f) (c : ℂ) (r : ℝ) (x v : ℝ³) :
    fderiv ℝ (fun y => c * f (r • y)) x v =
      c * (r : ℂ) * fderiv ℝ f (r • x) v := by
  let L : ℝ³ →L[ℝ] ℝ³ :=
    r • ContinuousLinearMap.id ℝ ℝ³
  have hd := ((((hf.differentiable (by simp)) (r • x)).hasFDerivAt).comp x
    L.hasFDerivAt).const_smul c
  have he := congrArg (fun T : ℝ³ →L[ℝ] ℂ => T v) hd.fderiv
  change fderiv ℝ (fun y => c * f (r • y)) x v =
    c • (fderiv ℝ f (r • x) (r • v)) at he
  rw [map_smul] at he
  simpa only [Complex.real_smul, smul_eq_mul, mul_assoc] using he

lemma unitChoquard_word_scaling (w : List (Fin 3)) :
    coordinateWordDerivative w unitChoquardRepresentative =
      fun x => ((unitChoquardAmplitude : ℂ) *
        ((unitChoquardScale⁻¹ : ℝ) : ℂ) ^ w.length) *
        coordinateWordDerivative w centeredRepresentative (unitChoquardScale⁻¹ • x) := by
  induction w with
  | nil =>
    funext x
    simp only [coordinateWordDerivative, ContDiff.orderedDirectionalDerivative, List.map_nil,
      List.length_nil, pow_zero, mul_one, unitChoquardRepresentative]
  | cons j w ih =>
    change (fun x => fderiv ℝ (coordinateWordDerivative w unitChoquardRepresentative) x (axis j)) = _
    rw [ih]
    funext x
    change fderiv ℝ (fun y => ((unitChoquardAmplitude : ℂ) *
        ((unitChoquardScale⁻¹ : ℝ) : ℂ) ^ w.length) *
        coordinateWordDerivative w centeredRepresentative (unitChoquardScale⁻¹ • y)) x (axis j) =
      ((unitChoquardAmplitude : ℂ) * ((unitChoquardScale⁻¹ : ℝ) : ℂ) ^ (w.length + 1)) *
        fderiv ℝ (coordinateWordDerivative w centeredRepresentative)
          (unitChoquardScale⁻¹ • x) (axis j)
    rw [scaled_direction _ (smooth_word _ centeredRepresentative_contDiff w), pow_succ]
    ring

/-- A single positive rate works for every finite coordinate word. -/
theorem exists_unitChoquard_word_exp_bounds :
    ∃ a : ℝ, 0 < a ∧ ∀ w : List (Fin 3), ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : ℝ³,
        ‖coordinateWordDerivative w unitChoquardRepresentative x‖ ≤ C * Real.exp (-a * ‖x‖) := by
  let s := unitChoquardScale
  let b := s / 2
  have hs : 0 < s := unitChoquardScale_pos
  have hb : 0 < b := half_pos hs
  have hbμ : b < Real.sqrt (-3 * massEnergy 1) := half_lt_self hs
  refine ⟨b * s⁻¹, mul_pos hb (inv_pos.mpr hs), ?_⟩
  intro w
  obtain ⟨C, hC, hbound⟩ := (centeredRepresentative_exponential_decay hb hbμ).1 w
  let c : ℂ := (unitChoquardAmplitude : ℂ) * ((s⁻¹ : ℝ) : ℂ) ^ w.length
  refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg _) hC, ?_⟩
  intro x
  rw [unitChoquard_word_scaling]
  change ‖c * coordinateWordDerivative w centeredRepresentative (s⁻¹ • x)‖ ≤ _
  rw [norm_mul]
  have hn : ‖s⁻¹ • x‖ = s⁻¹ * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
  have h := mul_le_mul_of_nonneg_left (hbound (s⁻¹ • x)) (norm_nonneg c)
  rw [hn] at h
  calc
    _ ≤ ‖c‖ * (C * Real.exp (-b * (s⁻¹ * ‖x‖))) := h
    _ = _ := by
      rw [show -b * (s⁻¹ * ‖x‖) = -(b * s⁻¹) * ‖x‖ by ring]
      ring

lemma unitChoquard_word_contDiff (w : List (Fin 3)) :
    ContDiff ℝ ∞ (coordinateWordDerivative w unitChoquardRepresentative) :=
  smooth_word _ unitChoquardRepresentative_contDiff w

/-- All polynomial square moments needed for R and its first derivatives
are finite on the E3 volume. -/
theorem integrable_unitChoquard_word_polynomial_moment (w : List (Fin 3)) (n : ℕ) :
    Integrable (fun x : ℝ³ => ‖x‖ ^ n *
      ‖coordinateWordDerivative w unitChoquardRepresentative x‖ ^ 2) volume := by
  obtain ⟨a, ha, hb⟩ := exists_unitChoquard_word_exp_bounds
  obtain ⟨C, hC, hc⟩ := hb w
  exact integrable_spatial_norm_pow_sq_of_exp_bound _
    (unitChoquard_word_contDiff w).continuous n ha hC hc

end StrongCoupling.Pekar

end
