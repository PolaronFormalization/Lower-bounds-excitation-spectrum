module

public import MathPhys.QFT.Fock.Convolution
public import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Coefficients approximated in convolution norm

A family of actual one-particle L² coefficients may approximate a singular
coefficient in the weaker uniform convolution norm. Its difference estimate
is stated explicitly at every large pair of cutoff indices. Combined with
the annihilation estimate, it constructs an operator-norm limit on a complete
free graph carrier without requiring a one-particle L² limit.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Fock

/-- Actual L² coefficient approximations with a uniform convolution Cauchy estimate. -/
structure ConvolutionApproximation where
  coefficient : ℝ → OneParticleSpace
  lowerCutoff : ℝ
  error : ℝ → ℝ
  error_nonneg : ∀ R, 0 ≤ error R
  error_tendsto : Tendsto error atTop (𝓝 0)
  difference_bound : ∀ L R S, lowerCutoff ≤ L → L ≤ R → L ≤ S →
    ∀ q, convolutionIntegral (coefficient R - coefficient S) q ≤ error L

namespace ConvolutionApproximation

theorem sqrt_error_tendsto (d : ConvolutionApproximation) :
    Tendsto (fun R => (1 / 2 : ℝ) * Real.sqrt (d.error R)) atTop (𝓝 0) := by
  have h := (Real.continuous_sqrt.tendsto 0).comp d.error_tendsto
  simpa only [Real.sqrt_zero, mul_zero, Function.comp_def] using h.const_mul (1 / 2 : ℝ)

end ConvolutionApproximation
end Fock
