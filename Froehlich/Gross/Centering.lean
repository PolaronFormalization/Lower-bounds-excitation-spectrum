module

public import Froehlich.Gross.Cutoff
public import MathPhys.Analysis.Measure.Odd

/-!
# Vanishing first moment of the dressing

The Gross coefficient is real and even in momentum. Its pairing with each
first momentum moment therefore vanishes by reflection symmetry. The same
is true of every radial ultraviolet cutoff, so the momentum displacement
has no extra constant term.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal InnerProductSpace

namespace Froehlich.Gross

theorem coefficient_momentum_inner (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (j : Fin 3) :
    ⟪coefficientL2 α K hK, momentumCoefficient α K hK j⟫_ℂ = 0 := by
  rw [MeasureTheory.L2.inner_def]
  have he : (∫ k, ⟪coefficientL2 α K hK k, momentumCoefficient α K hK j k⟫_ℂ) =
      ∫ k, ((k j * coefficient α K k ^ 2 : ℝ) : ℂ) := by
    apply integral_congr_ae
    filter_upwards [coefficientL2_ae α K hK, momentumCoefficient_ae α K hK j] with k hb hg
    rw [hb, hg]
    simp only [RCLike.inner_apply', Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  rw [he]
  apply MathPhys.integral_eq_zero_of_odd
  intro k
  simp [coefficient_even]

theorem cutoff_coefficient_momentum_inner (α : ℝ≥0) (K : ℝ) (hK : 0 < K)
    (Λ : ℝ) (j : Fin 3) :
    ⟪cutoffCoefficientL2 α K hK Λ, cutoffMomentumCoefficient α K hK Λ j⟫_ℂ = 0 := by
  rw [MeasureTheory.L2.inner_def]
  have he : (∫ k, ⟪cutoffCoefficientL2 α K hK Λ k,
      cutoffMomentumCoefficient α K hK Λ j k⟫_ℂ) =
      ∫ k, if ‖k‖ ≤ Λ then ((k j * coefficient α K k ^ 2 : ℝ) : ℂ) else 0 := by
    apply integral_congr_ae
    filter_upwards [cutoffCoefficientL2_ae α K hK Λ,
      cutoffMomentumCoefficient_ae α K hK Λ j] with k hb hg
    rw [hb, hg]
    by_cases h : ‖k‖ ≤ Λ
    · simp only [h, ite_true, RCLike.inner_apply', Complex.conj_ofReal,
        Complex.ofReal_mul, Complex.ofReal_pow]
      ring
    · simp [h]
  rw [he]
  apply MathPhys.integral_eq_zero_of_odd
  intro k
  by_cases h : ‖k‖ ≤ Λ <;> simp [h, coefficient_even]

end Froehlich.Gross
