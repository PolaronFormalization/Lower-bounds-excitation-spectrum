module

public import Froehlich.Gross.Convolution

/-!
# The singular second moment of the dressing

The coefficient `|k|² b(k)` is controlled by the original Fröhlich tail.
Its resolvent-weighted square is integrable, uniformly in the momentum
translation. These are the coefficient estimates for its annihilation
operator on the free Hamiltonian domain.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Froehlich.Gross

/-- The second momentum moment, without asserting L² membership. -/
def singularCoefficient (α : ℝ≥0) (K : ℝ) (k : Fock.Momentum) : ℂ :=
  (‖k‖ ^ 2 : ℝ) * (coefficient α K k : ℂ)

theorem singularCoefficient_measurable (α : ℝ≥0) (K : ℝ) :
    Measurable (singularCoefficient α K) := by
  unfold singularCoefficient
  exact (Complex.continuous_ofReal.measurable.comp (measurable_norm.pow_const 2)).mul
    (Complex.continuous_ofReal.measurable.comp (coefficient_measurable α K))

theorem singularCoefficient_norm_le (α : ℝ≥0) (K : ℝ) (k : Fock.Momentum) :
    ‖singularCoefficient α K k‖ ≤ formFactor α k := by
  by_cases hk : K < ‖k‖
  · have hd : 0 < 1 + ‖k‖ ^ 2 := by positivity
    simp only [singularCoefficient, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg ‖k‖), coefficient, ite_eq_left hk, abs_div, abs_neg,
      abs_of_nonneg (formFactor_nonneg α k), abs_of_pos hd]
    calc
      ‖k‖ ^ 2 * (formFactor α k / (1 + ‖k‖ ^ 2)) =
          formFactor α k * (‖k‖ ^ 2 / (1 + ‖k‖ ^ 2)) := by ring
      _ ≤ formFactor α k * 1 := mul_le_mul_of_nonneg_left
        ((div_le_one hd).mpr (by linarith)) (formFactor_nonneg α k)
      _ = _ := mul_one _
  · simpa [singularCoefficient, coefficient, hk] using formFactor_nonneg α k

theorem singularCoefficient_norm_sq_le (α : ℝ≥0) (K : ℝ) (k : Fock.Momentum) :
    ‖singularCoefficient α K k‖ ^ 2 ≤ (α : ℝ) * tailFormFactor 1 K k := by
  by_cases hk : K < ‖k‖
  · have hs := pow_le_pow_left₀ (norm_nonneg _) (singularCoefficient_norm_le α K k) 2
    calc
      _ ≤ formFactor α k ^ 2 := hs
      _ = (α : ℝ) * tailFormFactor 1 K k := by
        simp only [formFactor, tailFormFactor, ite_eq_left hk, div_pow,
          Real.sq_sqrt α.coe_nonneg, NNReal.coe_one, Real.sqrt_one]
        ring
  · simp [singularCoefficient, coefficient, tailFormFactor, hk]

theorem singularCoefficient_convolution_integrable (α : ℝ≥0) (K : ℝ) (hK : 0 < K)
    (q : Fock.Momentum) :
    Integrable (fun k => ‖singularCoefficient α K k‖ ^ 2 / (1 + ‖q - k‖ ^ 2)) volume :=
  convolution_integrable α hK (singularCoefficient_measurable α K)
    (singularCoefficient_norm_sq_le α K) q

theorem singularCoefficient_convolution_le (α : ℝ≥0) (K : ℝ) (hK : 0 < K)
    (q : Fock.Momentum) :
    (∫ k, ‖singularCoefficient α K k‖ ^ 2 / (1 + ‖q - k‖ ^ 2)) ≤ convolutionError α K :=
  convolution_le α hK (singularCoefficient_measurable α K)
    (singularCoefficient_norm_sq_le α K) q

end Froehlich.Gross
