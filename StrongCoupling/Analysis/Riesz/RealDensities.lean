module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Riesz.Fourier
public import StrongCoupling.Analysis.Riesz.NearField
public import StrongCoupling.Analysis.Sobolev

/-!
# Strict positivity of Coulomb potentials
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter

namespace StrongCoupling.Analysis.Riesz

/-- The real density's complex Coulomb integrand has this literal real part. -/
lemma real_coulombIntegrand_re (ρ : ℝ³ → ℝ)
    (x y : ℝ³) :
    (((‖x - y‖⁻¹ : ℂ) * (ρ y : ℂ)).re) = ‖x - y‖⁻¹ * ρ y := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma integrable_real_coulombIntegrand {ρ : ℝ³ → ℝ}
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume) (x : ℝ³) :
    Integrable (fun y => ‖x - y‖⁻¹ * ρ y) volume := by
  have hi := integrable_coulombPotential h₁.ofReal h₃.ofReal x
  have hr := Complex.reCLM.integrable_comp hi
  change Integrable (fun y : ℝ³ =>
    (((‖x - y‖ : ℂ)⁻¹ * (ρ y : ℂ)).re)) volume at hr
  have he : (fun y : ℝ³ => (((‖x - y‖ : ℂ)⁻¹ * (ρ y : ℂ)).re)) =
      (fun y => ‖x - y‖⁻¹ * ρ y) := by
    funext y
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [he] at hr
  exact hr

/-- The complex lift of a real density has an ordinary real Coulomb value. -/
lemma coulombPotential_ofReal {ρ : ℝ³ → ℝ}
    (x : ℝ³) :
    coulombPotential (fun y => (ρ y : ℂ)) x =
      ((∫ y, ‖x - y‖⁻¹ * ρ y : ℝ) : ℂ) := by
  unfold coulombPotential
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  exact Eventually.of_forall (fun y => by
    change (‖x - y‖ : ℂ)⁻¹ * (ρ y : ℂ) = _
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul])

/-- The inverse-distance kernel is positive off its one null singular point. -/
lemma ae_pos_inverse_distance (x : ℝ³) :
    ∀ᵐ y : ℝ³ ∂volume, 0 < ‖x - y‖⁻¹ := by
  have hne : ∀ᵐ y : ℝ³ ∂volume, y ≠ x := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with y hy
  exact inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy)))

/-- Strict positivity depends on nonzero AE density, exactly as for its L¹ class. -/
theorem coulombPotential_ofReal_re_pos {ρ : ℝ³ → ℝ}
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume)
    (hρ : ∀ᵐ y ∂volume, 0 ≤ ρ y) (hne : ¬ ρ =ᵐ[volume] 0)
    (x : ℝ³) :
    0 < (coulombPotential (fun y => (ρ y : ℂ)) x).re := by
  rw [coulombPotential_ofReal, Complex.ofReal_re]
  exact integral_pos_of_ae_pos_mul (ae_pos_inverse_distance x) hρ hne
    (integrable_real_coulombIntegrand h₁ h₃ x)

lemma coulombPotential_ofReal_im (ρ : ℝ³ → ℝ)
    (x : ℝ³) :
    (coulombPotential (fun y => (ρ y : ℂ)) x).im = 0 := by
  rw [coulombPotential_ofReal, Complex.ofReal_im]

end StrongCoupling.Analysis.Riesz

end
