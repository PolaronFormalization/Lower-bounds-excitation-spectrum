module

public import Froehlich.Gross.Cutoff
public import MathPhys.QFT.Fock.ConvolutionApproximation

/-!
# Convolution convergence of the second Gross moment

Two upper cutoffs differ only beyond their smaller radius. The explicit
tail majorant gives a convolution Cauchy estimate, even though these
coefficients do not converge in ordinary one-particle L² norm. This file
supplies the actual coefficient approximation used in the annihilation
operator construction.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Froehlich.Gross

theorem singularCutoff_sub_bound (α : ℝ≥0) (K : ℝ) {L R S : ℝ}
    (hKL : K ≤ L) (hLR : L ≤ R) (hLS : L ≤ S) (k : Fock.Momentum) :
    ‖(if ‖k‖ ≤ R then singularCoefficient α K k else 0) -
      (if ‖k‖ ≤ S then singularCoefficient α K k else 0)‖ ^ 2 ≤
        (α : ℝ) * tailFormFactor 1 L k := by
  by_cases hk : ‖k‖ ≤ L
  · simp only [hk.trans hLR, hk.trans hLS, ite_true, sub_self, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg α.coe_nonneg (tailFormFactor_nonneg 1 L k)
  · have hlk : L < ‖k‖ := lt_of_not_ge hk
    have he : singularCoefficient α K k = singularCoefficient α L k := by
      simp [singularCoefficient, coefficient, hlk, hKL.trans_lt hlk]
    have hb := singularCoefficient_norm_sq_le α L k
    rw [← he] at hb
    have h0 := mul_nonneg α.coe_nonneg (tailFormFactor_nonneg 1 L k)
    by_cases hr : ‖k‖ ≤ R <;> by_cases hs : ‖k‖ ≤ S <;> simp [hr, hs] <;> assumption

theorem singularCutoff_convolution_sub_le (α : ℝ≥0) (K : ℝ) {L R S : ℝ}
    (hL : 0 < L) (hKL : K ≤ L) (hLR : L ≤ R) (hLS : L ≤ S) (q : Fock.Momentum) :
    Fock.convolutionIntegral (singularCutoffL2 α K R - singularCutoffL2 α K S) q ≤
      convolutionError α L := by
  let f (k : Fock.Momentum) := (if ‖k‖ ≤ R then singularCoefficient α K k else 0) -
    (if ‖k‖ ≤ S then singularCoefficient α K k else 0)
  have hf : Measurable f :=
    ((singularCoefficient_measurable α K).ite
      (measurableSet_le measurable_norm measurable_const) measurable_const).sub
    ((singularCoefficient_measurable α K).ite
      (measurableSet_le measurable_norm measurable_const) measurable_const)
  have he : Fock.convolutionIntegral (singularCutoffL2 α K R - singularCutoffL2 α K S) q =
      ∫ k, ‖f k‖ ^ 2 / (1 + ‖q - k‖ ^ 2) := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (singularCutoffL2 α K R) (singularCutoffL2 α K S),
      singularCutoffL2_ae α K R, singularCutoffL2_ae α K S] with k hk hR hS
    simp only [hk, Pi.sub_apply, hR, hS, f]
  rw [he]
  exact convolution_le α hL hf (singularCutoff_sub_bound α K hKL hLR hLS) q

/-- The literal cutoff family, with its proved convolution Cauchy estimate. -/
def singularApproximation (α : ℝ≥0) (K : ℝ) (hK : 0 < K) : Fock.ConvolutionApproximation where
  coefficient := singularCutoffL2 α K
  lowerCutoff := K
  error := convolutionError α
  error_nonneg := convolutionError_nonneg α
  error_tendsto := convolutionError_tendsto α
  difference_bound L R S hKL hLR hLS q :=
    singularCutoff_convolution_sub_le α K (L := L) (R := R) (S := S)
      (hK.trans_le hKL) hKL hLR hLS q

end Froehlich.Gross
