module

public import Froehlich.Gross.Integrability
public import MathPhys.Analysis.Measure.ResolventWeight

/-!
# Uniform convolution estimates for Gross coefficients

The second momentum moment of the dressing coefficient is generally not an
L² function. Its convolution with the free resolvent weight is nevertheless
uniformly small at large dressing cutoff. A pointwise majorant version also
controls differences of ultraviolet cutoffs.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped NNReal Topology

namespace Froehlich.Gross

/-- A uniform convolution bound, vanishing as the lower cutoff grows. -/
def convolutionError (α : ℝ≥0) (K : ℝ) : ℝ :=
  (α : ℝ) * Real.sqrt (4 * Real.pi / K) * MathPhys.resolventWeightNorm (E := Fock.Momentum)

theorem convolutionError_nonneg (α : ℝ≥0) (K : ℝ) : 0 ≤ convolutionError α K := by
  exact mul_nonneg (mul_nonneg α.coe_nonneg (Real.sqrt_nonneg _))
    MathPhys.resolventWeightNorm_nonneg

theorem convolutionError_tendsto (α : ℝ≥0) :
    Tendsto (convolutionError α) atTop (𝓝 0) := by
  change Tendsto (fun K : ℝ => (α : ℝ) * Real.sqrt (4 * Real.pi / K) *
    MathPhys.resolventWeightNorm (E := Fock.Momentum)) atTop (𝓝 0)
  have h := (tendsto_id : Tendsto (fun r : ℝ => r) atTop atTop).const_div_atTop
    (4 * Real.pi)
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp h
  have ht := (hs.const_mul (α : ℝ)).mul_const (MathPhys.resolventWeightNorm (E := Fock.Momentum))
  simpa only [Real.sqrt_zero, mul_zero, zero_mul, Function.comp_def, id_eq] using ht

theorem convolution_integrable (α : ℝ≥0) {K : ℝ} (hK : 0 < K)
    {f : Fock.Momentum → ℂ} (hf : Measurable f)
    (hb : ∀ k, ‖f k‖ ^ 2 ≤ (α : ℝ) * tailFormFactor 1 K k) (q : Fock.Momentum) :
    Integrable (fun k => ‖f k‖ ^ 2 / (1 + ‖q - k‖ ^ 2)) volume := by
  have hi := ((tailFormFactor_real_memLp 1 hK).integrable_mul
    (MathPhys.resolventWeight_shift_memLp (E := Fock.Momentum) (by simp) q)).const_mul (α : ℝ)
  apply hi.mono' (hf.norm.pow_const 2 |>.div
    (measurable_const.add ((measurable_const.sub measurable_id).norm.pow_const 2))
      |>.aestronglyMeasurable)
  filter_upwards [] with k
  change ‖‖f k‖ ^ 2 / (1 + ‖q - k‖ ^ 2)‖ ≤
    (α : ℝ) * (tailFormFactor 1 K k * MathPhys.resolventWeight (q - k))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  simpa only [div_eq_mul_inv, MathPhys.resolventWeight, mul_assoc] using
    mul_le_mul_of_nonneg_right (hb k) (MathPhys.resolventWeight_nonneg (q - k))

theorem convolution_le (α : ℝ≥0) {K : ℝ} (hK : 0 < K)
    {f : Fock.Momentum → ℂ} (hf : Measurable f)
    (hb : ∀ k, ‖f k‖ ^ 2 ≤ (α : ℝ) * tailFormFactor 1 K k) (q : Fock.Momentum) :
    (∫ k, ‖f k‖ ^ 2 / (1 + ‖q - k‖ ^ 2)) ≤ convolutionError α K := by
  have hi := ((tailFormFactor_real_memLp 1 hK).integrable_mul
    (MathPhys.resolventWeight_shift_memLp (E := Fock.Momentum) (by simp) q)).const_mul (α : ℝ)
  calc
    _ ≤ ∫ k, (α : ℝ) * (tailFormFactor 1 K k * MathPhys.resolventWeight (q - k)) := by
      apply integral_mono (convolution_integrable α hK hf hb q) hi
      intro k
      change ‖f k‖ ^ 2 / (1 + ‖q - k‖ ^ 2) ≤
        (α : ℝ) * (tailFormFactor 1 K k * MathPhys.resolventWeight (q - k))
      simpa only [div_eq_mul_inv, MathPhys.resolventWeight, mul_assoc] using
        mul_le_mul_of_nonneg_right (hb k) (MathPhys.resolventWeight_nonneg (q - k))
    _ = (α : ℝ) * ∫ k, tailFormFactor 1 K k * MathPhys.resolventWeight (q - k) :=
      integral_const_mul _ _
    _ ≤ (α : ℝ) * (Real.sqrt (∫ k, tailFormFactor 1 K k ^ 2) *
        MathPhys.resolventWeightNorm (E := Fock.Momentum)) :=
      mul_le_mul_of_nonneg_left (MathPhys.integral_mul_resolventWeight_le (by simp)
        (tailFormFactor_real_memLp 1 hK) (tailFormFactor_nonneg 1 K) q) α.coe_nonneg
    _ = convolutionError α K := by
      rw [tailFormFactor_sq_integral 1 K hK]
      simp [convolutionError, mul_assoc]

end Froehlich.Gross
