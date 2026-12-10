module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.RingTheory.Polynomial.Hermite.Gaussian

/-!
# Gaussian bounds and the ladder operators on real Schwartz functions
-/

@[expose] public section

set_option autoImplicit false

namespace StrongCoupling.Oscillator
open Real

/-- The exponential-series bound controls every polynomial weight of the
standard oscillator Gaussian. -/
theorem exists_bound_pow_mul_gaussian (k : ℕ) :
    ∃ C : ℝ, ∀ x : ℝ, |x| ^ k * exp (-(x ^ 2 / 2)) ≤ C := by
  refine ⟨1 + 2 ^ k * (k.factorial : ℝ), fun x => ?_⟩
  have ht : 0 ≤ x ^ 2 / 2 := by positivity
  have hf : (0 : ℝ) < k.factorial := by positivity
  have h := (div_le_iff₀ hf).mp (pow_div_factorial_le_exp (x ^ 2 / 2) ht k)
  have hp : |x| ^ k * |x| ^ k = 2 ^ k * (x ^ 2 / 2) ^ k := by
    rw [← mul_pow, abs_mul_abs_self, ← mul_pow]
    congr 1
    ring
  have he : exp (-(x ^ 2 / 2)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hepos := exp_pos (-(x ^ 2 / 2))
  have hb : (|x| ^ k * |x| ^ k) * exp (-(x ^ 2 / 2)) ≤
      2 ^ k * (k.factorial : ℝ) := by
    rw [hp]
    calc
      _ ≤ (2 ^ k * (exp (x ^ 2 / 2) * (k.factorial : ℝ))) *
          exp (-(x ^ 2 / 2)) := by gcongr
      _ = _ := by rw [exp_neg]; field_simp
  have hs := sq_nonneg (|x| ^ k - 1 / 2)
  nlinarith

end StrongCoupling.Oscillator

namespace StrongCoupling.Oscillator
open Polynomial

/-- Polynomial factors preserve the weighted Gaussian bound. -/
theorem exists_bound_eval_mul_gaussian (p : ℝ[X]) (k : ℕ) :
    ∃ C : ℝ, ∀ x : ℝ, |x| ^ k * |p.eval x| * Real.exp (-(x ^ 2 / 2)) ≤ C := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨C, hC⟩ := hp
    obtain ⟨D, hD⟩ := hq
    refine ⟨C + D, fun x => ?_⟩
    calc
      _ ≤ |x| ^ k * (|p.eval x| + |q.eval x|) * Real.exp (-(x ^ 2 / 2)) := by
        rw [eval_add]
        gcongr
        exact abs_add_le _ _
      _ = _ + _ := by ring
      _ ≤ C + D := add_le_add (hC x) (hD x)
  | monomial n a =>
    obtain ⟨C, hC⟩ := exists_bound_pow_mul_gaussian (k + n)
    refine ⟨|a| * C, fun x => ?_⟩
    calc
      _ = |a| * (|x| ^ (k + n) * Real.exp (-(x ^ 2 / 2))) := by
        simp only [eval_monomial, abs_mul, abs_pow, pow_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hC x) (abs_nonneg a)

end StrongCoupling.Oscillator

namespace StrongCoupling.Oscillator
open SchwartzMap

/-- The unnormalized ground-state Gaussian of the one-dimensional oscillator. -/
noncomputable def gaussian : SchwartzMap ℝ ℝ where
  toFun x := Real.exp (-(x ^ 2 / 2))
  smooth' := by fun_prop
  decay' k n := by
    obtain ⟨C, hC⟩ := exists_bound_eval_mul_gaussian
      ((Polynomial.hermite n).map (algebraMap ℤ ℝ)) k
    refine ⟨C, fun x => ?_⟩
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
      Polynomial.deriv_gaussian_eq_hermite_mul_gaussian]
    simpa only [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_of_pos (Real.exp_pos _), Polynomial.eval_map,
      Polynomial.aeval_def, mul_assoc] using hC x

@[simp] theorem gaussian_apply (x : ℝ) :
    gaussian x = Real.exp (-(x ^ 2 / 2)) := rfl

end StrongCoupling.Oscillator

namespace StrongCoupling.Oscillator
open SchwartzMap

noncomputable section

/-- Multiplication by the coordinate on real Schwartz space. -/
def schwartzPosition : SchwartzMap ℝ ℝ →L[ℝ] SchwartzMap ℝ ℝ :=
  smulLeftCLM ℝ (fun x : ℝ => x)

@[simp] theorem schwartzPosition_apply (f : SchwartzMap ℝ ℝ) (x : ℝ) :
    schwartzPosition f x = x * f x := by
  exact smulLeftCLM_apply_apply (by fun_prop) f x

/-- The annihilation ladder on the Schwartz core. -/
def schwartzLowering : SchwartzMap ℝ ℝ →L[ℝ] SchwartzMap ℝ ℝ :=
  (Real.sqrt 2)⁻¹ • (schwartzPosition + derivCLM ℝ ℝ)

/-- The creation ladder on the Schwartz core. -/
def schwartzRaising : SchwartzMap ℝ ℝ →L[ℝ] SchwartzMap ℝ ℝ :=
  (Real.sqrt 2)⁻¹ • (schwartzPosition - derivCLM ℝ ℝ)

@[simp] theorem schwartzLowering_apply (f : SchwartzMap ℝ ℝ) (x : ℝ) :
    schwartzLowering f x = (Real.sqrt 2)⁻¹ * (x * f x + deriv f x) := by
  simp only [schwartzLowering, smul_apply, add_apply, smul_eq_mul, schwartzPosition_apply, derivCLM_apply]

@[simp] theorem schwartzRaising_apply (f : SchwartzMap ℝ ℝ) (x : ℝ) :
    schwartzRaising f x = (Real.sqrt 2)⁻¹ * (x * f x - deriv f x) := by
  simp [schwartzRaising]

/-- Product rule for multiplication by the position coordinate. -/
theorem derivCLM_schwartzPosition (f : SchwartzMap ℝ ℝ) :
    derivCLM ℝ ℝ (schwartzPosition f) = f + schwartzPosition (derivCLM ℝ ℝ f) := by
  ext x
  simp only [derivCLM_apply, add_apply, schwartzPosition_apply]
  rw [show (schwartzPosition f : ℝ → ℝ) = (fun y => y * f y) from funext (schwartzPosition_apply f)]
  change deriv (id * ⇑f) x = f x + x * deriv f x
  simpa only [one_mul, id_eq] using ((hasDerivAt_id x).mul (f.hasDerivAt x)).deriv

/-- The canonical commutator on real Schwartz functions. -/
theorem ladder_commutator (f : SchwartzMap ℝ ℝ) :
    schwartzLowering (schwartzRaising f) -
      schwartzRaising (schwartzLowering f) = f := by
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 2 ≠ 0 := by positivity
  simp only [schwartzLowering, schwartzRaising, smul_apply, add_apply, sub_apply,
    map_smul, map_add, map_sub, derivCLM_schwartzPosition]
  ext x
  simp only [smul_apply, smul_eq_mul, add_apply, sub_apply]
  field_simp
  rw [hs]
  ring

@[simp] theorem derivCLM_gaussian :
    derivCLM ℝ ℝ gaussian = -schwartzPosition gaussian := by
  ext x
  simp only [derivCLM_apply, neg_apply, schwartzPosition_apply]
  change deriv (fun y : ℝ => Real.exp (-(y ^ 2 / 2))) x =
    -(x * Real.exp (-(x ^ 2 / 2)))
  rw [deriv_exp (by fun_prop)]
  simp
  ring

@[simp] theorem schwartzLowering_gaussian :
    schwartzLowering gaussian = 0 := by
  unfold schwartzLowering
  simp only [smul_apply, add_apply,
    derivCLM_gaussian, add_neg_cancel, smul_zero]

end
end StrongCoupling.Oscillator
