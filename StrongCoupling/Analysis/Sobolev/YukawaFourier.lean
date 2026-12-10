module

public import MathPhys.Analysis.Fourier.Physical
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import StrongCoupling.Analysis.Riesz.RadialIntegration
public import StrongCoupling.Analysis.Riesz.Transform
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.YukawaKernel

/-!
# Fourier transform of the Yukawa kernel via spherical coordinates
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Set Filter
open scoped InnerProductSpace

namespace Real

lemma integrableOn_exp_neg_mul_sin_Ioi {b : ℝ} (hb : 0 < b) (c : ℝ) :
    IntegrableOn (fun r : ℝ => exp (-(b * r)) * sin (c * r)) (Ioi 0) volume := by
  let z : ℂ := -(b : ℂ) + (c : ℂ) * Complex.I
  have hz : z.re < 0 := by simpa [z] using neg_neg_of_pos hb
  have hi := (integrableOn_exp_mul_complex_Ioi hz 0).im
  apply hi.congr
  exact Eventually.of_forall (fun r => by simp [z, Complex.exp_im, neg_mul])

/-- Sine transform of a decaying exponential at arbitrary frequency. -/
theorem integral_exp_neg_mul_sin_Ioi {b : ℝ} (hb : 0 < b) (c : ℝ) :
    (∫ r in Ioi (0 : ℝ), exp (-(b * r)) * sin (c * r)) = c / (b ^ 2 + c ^ 2) := by
  let z : ℂ := -(b : ℂ) + (c : ℂ) * Complex.I
  have hz : z.re < 0 := by simpa [z] using neg_neg_of_pos hb
  have hi := integrableOn_exp_mul_complex_Ioi hz 0
  have he := integral_exp_mul_complex_Ioi hz 0
  calc
    _ = ∫ r in Ioi (0 : ℝ), (Complex.exp (z * (r : ℂ))).im := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun r => by simp [z, Complex.exp_im, neg_mul])
    _ = (∫ r in Ioi (0 : ℝ), Complex.exp (z * (r : ℂ))).im := integral_im hi
    _ = _ := by
      rw [he]
      simp [z, Complex.div_im, Complex.normSq_apply, pow_two]
      ring

end Real

namespace StrongCoupling.Analysis.Sobolev

/-- The height-fraction phase integral, including frequency zero through `sinc`. -/
theorem integral_polar_height_phase (c : ℝ) :
    (∫ u in (-1 : ℝ)..1, Complex.exp (((-c * u : ℝ) : ℂ) * Complex.I)) =
      ((2 * Real.sinc c : ℝ) : ℂ) := by
  by_cases hc : c = 0
  · subst c
    norm_num
  have hscale := intervalIntegral.integral_comp_mul_left
    (f := fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
    (a := (-1 : ℝ)) (b := 1) (c := -c) (neg_ne_zero.mpr hc)
  simp only [mul_neg_one, neg_neg, mul_one] at hscale
  rw [intervalIntegral.integral_symm (a := -c) (b := c), integral_exp_mul_I_eq_sinc] at hscale
  calc
    _ = (-c)⁻¹ • (-(2 * (c : ℂ) * (Real.sinc c : ℂ))) := hscale
    _ = _ := by
      have hs : (-c)⁻¹ * (-(2 * c * Real.sinc c)) = 2 * Real.sinc c := by
        field_simp [hc]
      have hcast : -(2 * (c : ℂ) * (Real.sinc c : ℂ)) =
          ((-(2 * c * Real.sinc c) : ℝ) : ℂ) := by norm_cast
      rw [hcast]
      calc
        _ = (((-c)⁻¹ * (-(2 * c * Real.sinc c)) : ℝ) : ℂ) :=
          (Complex.ofRealCLM.map_smul ((-c)⁻¹) (-(2 * c * Real.sinc c))).symm
        _ = _ := congrArg Complex.ofReal hs

theorem setIntegral_polar_height_phase (c : ℝ) :
    (∫ u in Ioo (-1 : ℝ) 1, Complex.exp (((-c * u : ℝ) : ℂ) * Complex.I)) =
      ((2 * Real.sinc c : ℝ) : ℂ) := by
  have h := integral_polar_height_phase c
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo] at h
  exact h

lemma fourierPhase_axis_spatialPolarPoint (ρ r u θ : ℝ) :
    fourierPhase (ρ • axis 2) (spatialPolarPoint r u θ) =
      Complex.exp (((-(r * ρ) * u : ℝ) : ℂ) * Complex.I) := by
  unfold fourierPhase
  rw [inner_smul_right, axis, EuclideanSpace.inner_single_right]
  have hz : spatialPolarPoint r u θ 2 = r * u := rfl
  simp only [hz, starRingEnd_apply, star_trivial]
  congr 2
  push_cast
  ring

/-- The full two-angle phase integral on the spatial chart for an axial
frequency. Its constant is exactly `4π`, and frequency zero is included. -/
theorem integral_polar_axis_phase (ρ r : ℝ) :
    (∫ u in Ioo (-1 : ℝ) 1, ∫ θ in Ioo (-Real.pi) Real.pi,
      fourierPhase (ρ • axis 2) (spatialPolarPoint r u θ)) =
        ((4 * Real.pi * Real.sinc (r * ρ) : ℝ) : ℂ) := by
  simp_rw [fourierPhase_axis_spatialPolarPoint]
  have hθ : (volume : Measure ℝ).real (Ioo (-Real.pi) Real.pi) = 2 * Real.pi := by
    change ((volume : Measure ℝ) (Ioo (-Real.pi) Real.pi)).toReal = _
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  simp_rw [setIntegral_const, hθ]
  rw [MeasureTheory.integral_smul, setIntegral_polar_height_phase]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  simp only [smul_eq_mul]
  push_cast
  ring_nf
  exact congrArg (fun z : ℂ => z * 4) (mul_comm _ _)

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter
open scoped InnerProductSpace
namespace StrongCoupling.Analysis.Sobolev

lemma fourierPhase_orthogonal
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (k x : ℝ³) : fourierPhase (U k) (U x) = fourierPhase k x := by
  unfold fourierPhase
  rw [U.inner_map_map]

/-- Orthogonal transformations preserve the transform of a radial function. -/
lemma fourierIntegral_radial_orthogonal (f : ℝ³ → ℂ)
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (hf : ∀ x, f (U x) = f x) (k : ℝ³) :
    fourierIntegral f (U k) = fourierIntegral f k := by
  unfold fourierIntegral
  apply congrArg (fun z : ℂ => (dilationAmplitude ℝ³ (2 * Real.pi) : ℂ) • z)
  have he := (U.measurePreserving).integral_comp
    U.toHomeomorph.measurableEmbedding
    (fun x : ℝ³ => fourierPhase (U k) x • f x)
  calc
    _ = ∫ y : ℝ³, fourierPhase (U k) (U y) • f (U y) := he.symm
    _ = _ := integral_congr_ae (Eventually.of_forall (fun y => by
      change fourierPhase (U k) (U y) • f (U y) = fourierPhase k y • f y
      rw [fourierPhase_orthogonal, hf]))

lemma fourierIntegral_yukawa_orthogonal (μ : ℝ)
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (k : ℝ³) :
    fourierIntegral (fun x => (yukawaKernel μ x : ℂ)) (U k) =
      fourierIntegral (fun x => (yukawaKernel μ x : ℂ)) k := by
  apply fourierIntegral_radial_orthogonal _ U _ k
  intro x
  simp only [yukawaKernel, U.norm_map]

/-- An reflection sends k to its length times the third coordinate axis. -/
theorem fourierIntegral_yukawa_eq_axis (μ : ℝ) (k : ℝ³) :
    fourierIntegral (fun x => (yukawaKernel μ x : ℂ)) k =
      fourierIntegral (fun x => (yukawaKernel μ x : ℂ)) (‖k‖ • axis 2) := by
  have hn : ‖k‖ = ‖‖k‖ • axis 2‖ := by
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), axis_norm, mul_one]
  let U : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
    (ℝ ∙ (k - ‖k‖ • axis 2))ᗮ.reflection
  have hk : U k = ‖k‖ • axis 2 := Submodule.reflection_sub hn
  have he := fourierIntegral_yukawa_orthogonal μ U k
  rw [hk] at he
  exact he.symm

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Set Filter
namespace StrongCoupling.Analysis.Sobolev

lemma integrable_yukawa_phase {μ : ℝ} (hμ : 0 < μ)
    (k : ℝ³) :
    Integrable (fun x => fourierPhase k x * (yukawaKernel μ x : ℂ)) volume := by
  have hi := Complex.ofRealCLM.integrable_comp (yukawaKernel_integrable hμ)
  exact hi.bdd_mul (fourierPhase_continuous k).aestronglyMeasurable
    (Eventually.of_forall (fun x => (fourierPhase_norm k x).le))

lemma integral_yukawa_phase_axis_radial {μ : ℝ} (hμ : 0 < μ) (ρ : ℝ) :
    (∫ x, fourierPhase (ρ • axis 2) x * (yukawaKernel μ x : ℂ)) =
      ∫ r in Ioi (0 : ℝ),
        ((r ^ 2 * yukawaRadialProfile μ r *
          (4 * Real.pi * Real.sinc (r * ρ)) : ℝ) : ℂ) := by
  rw [integral_spatialPolarChart_eq_iterated _ (integrable_yukawa_phase hμ _)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  dsimp only
  have he : (∫ u in Ioo (-1 : ℝ) 1, ∫ θ in Ioo (-Real.pi) Real.pi,
      (r ^ 2 : ℝ) • (fourierPhase (ρ • axis 2) (spatialPolarPoint r u θ) *
        (yukawaKernel μ (spatialPolarPoint r u θ) : ℂ))) =
      ((r ^ 2 * yukawaRadialProfile μ r : ℝ) : ℂ) *
        (∫ u in Ioo (-1 : ℝ) 1, ∫ θ in Ioo (-Real.pi) Real.pi,
          fourierPhase (ρ • axis 2) (spatialPolarPoint r u θ)) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u hu
    dsimp only
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro θ hθ
    dsimp only
    rw [yukawaKernel, norm_spatialPolarPoint hr hu hθ]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simp only [smul_eq_mul]
    push_cast
    ac_rfl
  rw [he, integral_polar_axis_phase]
  push_cast
  ring

lemma yukawa_radial_sinc_eq {μ r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    r ^ 2 * yukawaRadialProfile μ r * (4 * Real.pi * Real.sinc (r * ρ)) =
      ρ⁻¹ * (Real.exp (-(Real.sqrt μ * r)) * Real.sin (ρ * r)) := by
  rw [yukawaRadialProfile, Real.sinc_of_ne_zero (mul_ne_zero hr.ne' hρ.ne')]
  field_simp [hr.ne', hρ.ne', Real.pi_ne_zero]

theorem integral_yukawa_phase_axis {μ ρ : ℝ} (hμ : 0 < μ) (hρ : 0 < ρ) :
    (∫ x, fourierPhase (ρ • axis 2) x * (yukawaKernel μ x : ℂ)) =
      (((ρ ^ 2 + μ)⁻¹ : ℝ) : ℂ) := by
  rw [integral_yukawa_phase_axis_radial hμ]
  have he : (∫ r in Ioi (0 : ℝ),
      ((r ^ 2 * yukawaRadialProfile μ r * (4 * Real.pi * Real.sinc (r * ρ)) : ℝ) : ℂ)) =
      ∫ r in Ioi (0 : ℝ),
        ((ρ⁻¹ * (Real.exp (-(Real.sqrt μ * r)) * Real.sin (ρ * r)) : ℝ) : ℂ) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    dsimp only
    rw [yukawa_radial_sinc_eq hr hρ]
  rw [he, integral_complex_ofReal, integral_const_mul,
    Real.integral_exp_neg_mul_sin_Ioi (Real.sqrt_pos.mpr hμ), Real.sq_sqrt hμ.le]
  congr 1
  field_simp [hρ.ne']
  ring

end StrongCoupling.Analysis.Sobolev

end
