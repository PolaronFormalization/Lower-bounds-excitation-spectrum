module

public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Algebra.Polynomial.Sequence
public import StrongCoupling.Analysis.Oscillator.Hermite

/-!
# Hermite factors and the finite-dimensional polynomial spans
-/

@[expose] public section

set_option autoImplicit false

namespace StrongCoupling.Oscillator
open Polynomial

noncomputable section

/-- The polynomial factors of the normalized oscillator Hermite ladder. -/
def hermiteFactor : ℕ → ℝ[X]
  | 0 => C (Real.pi ^ (-(1 : ℝ) / 4))
  | n + 1 => C ((Real.sqrt (n + 1 : ℝ))⁻¹ * (Real.sqrt 2)⁻¹) *
      (C 2 * (X * hermiteFactor n) - (hermiteFactor n).derivative)

theorem degree_hermiteFactor (n : ℕ) :
    (hermiteFactor n).degree = n := by
  induction n with
  | zero => exact degree_C (by positivity)
  | succ n ih =>
    have hn : hermiteFactor n ≠ 0 := by
      intro h
      rw [h, degree_zero] at ih
      exact WithBot.bot_ne_coe ih
    have hx : (X * hermiteFactor n).degree = (n : WithBot ℕ) + 1 := by
      rw [mul_comm, degree_mul_X, ih]
    have hd : (hermiteFactor n).derivative.degree <
        (C 2 * (X * hermiteFactor n)).degree := by
      rw [degree_C_mul (by norm_num), hx]
      exact (degree_derivative_lt hn).trans_le (by rw [ih]; norm_cast; omega)
    rw [hermiteFactor, degree_C_mul (by positivity),
      degree_sub_eq_left_of_degree_lt hd, degree_C_mul (by norm_num), hx]
    norm_cast

/-- The Hermite factors form a polynomial sequence ordered by degree. -/
def hermiteFactorSequence : Sequence ℝ where
  elems' := hermiteFactor
  degree_eq' := degree_hermiteFactor

theorem span_hermiteFactor_degreeLE (n : ℕ) :
    Submodule.span ℝ (hermiteFactor '' Set.Iic n) = degreeLE ℝ n := by
  exact hermiteFactorSequence.span_degreeLE (fun i _ =>
    isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr
      (hermiteFactorSequence.ne_zero i)))

theorem span_hermiteFactor :
    Submodule.span ℝ (Set.range hermiteFactor) = ⊤ := by
  exact hermiteFactorSequence.span (fun i =>
    isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr
      (hermiteFactorSequence.ne_zero i)))

end
end StrongCoupling.Oscillator

namespace StrongCoupling.Oscillator
open SchwartzMap

/-- Each Hermite function is its polynomial factor times the Gaussian. -/
theorem hermiteFunction_eq_polynomial_mul_gaussian (n : ℕ) (x : ℝ) :
    hermiteFunction n x =
      (hermiteFactor n).eval x * gaussian x := by
  induction n generalizing x with
  | zero => simp [hermiteFunction_zero, hermiteFactor]
  | succ n ih =>
    have hg := gaussian.hasDerivAt x
    rw [← derivCLM_apply ℝ gaussian x, derivCLM_gaussian] at hg
    have hd := ((hermiteFactor n).hasDerivAt x).mul hg
    change HasDerivAt (fun y => (hermiteFactor n).eval y *
      gaussian y) _ x at hd
    have hf : (hermiteFunction n : ℝ → ℝ) =
        (fun y => (hermiteFactor n).eval y * gaussian y) :=
      funext ih
    simp only [hermiteFunction, smul_apply, smul_eq_mul, schwartzRaising_apply]
    rw [ih x, hf, hd.deriv]
    simp only [hermiteFactor, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X, neg_apply, schwartzPosition_apply]
    ring

end StrongCoupling.Oscillator

namespace StrongCoupling.Oscillator
open Polynomial

/-- Multiply a real polynomial by the oscillator Gaussian. -/
noncomputable def hermiteFactorFunction : ℝ[X] →ₗ[ℝ] (ℝ → ℝ) where
  toFun p x := p.eval x * gaussian x
  map_add' p q := by ext x; simp [add_mul]
  map_smul' a p := by ext x; simp [mul_assoc]

@[simp] theorem hermiteFactorFunction_apply (p : ℝ[X]) (x : ℝ) :
    hermiteFactorFunction p x = p.eval x * gaussian x := rfl

end StrongCoupling.Oscillator

namespace StrongCoupling.Oscillator
open SchwartzMap

/-- The first n + 1 Hermite functions span all real polynomials of degree at most n times the
Gaussian. -/
theorem span_hermiteFunction_degreeLE (n : ℕ) :
    Submodule.span ℝ ((fun j => (hermiteFunction j : ℝ → ℝ)) '' Set.Iic n) =
      (Polynomial.degreeLE ℝ n).map hermiteFactorFunction := by
  rw [← span_hermiteFactor_degreeLE n, Submodule.map_span,
    Set.image_image]
  congr 1
  congr 1
  funext j x
  exact hermiteFunction_eq_polynomial_mul_gaussian j x

end StrongCoupling.Oscillator
