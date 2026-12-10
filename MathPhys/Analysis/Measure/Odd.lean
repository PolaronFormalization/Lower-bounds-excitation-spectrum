module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith

/-!
# Integration of odd complex functions

Reflection invariance forces the integral of an odd complex function to
vanish. The statement also respects the convention that a nonintegrable
Bochner integral is zero, so a separate integrability hypothesis is not
needed. Applications to Hilbert inner products supply integrability first.
-/

@[expose] public section

open MeasureTheory

namespace MathPhys

variable {X : Type*} [AddGroup X] [MeasurableSpace X] [MeasurableNeg X]
  {μ : Measure X} [μ.IsNegInvariant]

theorem integral_eq_zero_of_odd (f : X → ℂ) (hf : ∀ x, f (-x) = -f x) :
    (∫ x, f x ∂μ) = 0 := by
  have h := integral_neg_eq_self f μ
  simp_rw [hf, integral_neg] at h
  apply Complex.ext
  · have hr := congrArg Complex.re h
    simp only [Complex.zero_re]
    change -(∫ x, f x ∂μ).re = (∫ x, f x ∂μ).re at hr
    linarith
  · have hi := congrArg Complex.im h
    simp only [Complex.zero_im]
    change -(∫ x, f x ∂μ).im = (∫ x, f x ∂μ).im at hi
    linarith

end MathPhys
