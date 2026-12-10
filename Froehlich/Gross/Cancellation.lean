module

public import Froehlich.Gross.Cutoff
public import MathPhys.QFT.Fock.EnergyCommutator

/-!
# Vector cancellation of the finite dressing

The second momentum moments of every finite dressing cutoff are genuine
one-particle vectors. Their sum cancels the high-momentum part of the
ordinary interaction together with the dressing itself. This is the L²
identity used in the transformed cutoff forms.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Froehlich.Gross

def secondFactor (j : Fin 3) (k : Fock.Momentum) : ℂ := momentumDirection j k ^ 2

theorem secondFactor_measurable (j : Fin 3) : Measurable (secondFactor j) :=
  (momentumDirection_measurable j).pow_const 2

theorem secondFactor_bound (j : Fin 3) (k : Fock.Momentum) : ‖secondFactor j k‖ ≤ 1 := by
  simpa only [secondFactor, norm_pow, one_pow] using
    pow_le_pow_left₀ (norm_nonneg _) (momentumDirection_norm_le j k) 2

/-- A diagonal second momentum moment of the finite dressing. -/
def secondCutoffL2 (α : ℝ≥0) (K Λ : ℝ) (j : Fin 3) : Fock.OneParticleSpace :=
  MathPhys.L2.boundedMultiplier (secondFactor j) (secondFactor_measurable j)
    (Filter.Eventually.of_forall (secondFactor_bound j)) (singularCutoffL2 α K Λ)

theorem secondCutoffL2_ae (α : ℝ≥0) (K Λ : ℝ) (j : Fin 3) :
    secondCutoffL2 α K Λ j =ᵐ[volume]
      fun k => if ‖k‖ ≤ Λ then (k j : ℂ) ^ 2 * (coefficient α K k : ℂ) else 0 := by
  filter_upwards [MathPhys.L2.boundedMultiplier_ae (secondFactor j)
    (secondFactor_measurable j) (Filter.Eventually.of_forall (secondFactor_bound j))
    (singularCutoffL2 α K Λ), singularCutoffL2_ae α K Λ] with k hk hb
  rw [secondCutoffL2, ← hk, hb]
  by_cases h : ‖k‖ ≤ Λ
  · simp only [h, ite_true, secondFactor, momentumDirection, singularCoefficient,
      Complex.ofReal_pow, Complex.ofReal_div, smul_eq_mul]
    by_cases hz : ‖k‖ = 0
    · have hkj : k j = 0 := by simpa using congrArg (fun x : Fock.Momentum => x j) (norm_eq_zero.mp hz)
      simp [hz, hkj]
    · have hc : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
      field_simp [hc]
  · simp [h]

theorem cutoff_momentum_ae (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (Λ : ℝ) (j : Fin 3) :
    secondCutoffL2 α K Λ j =ᵐ[volume]
      fun k => (k j : ℂ) * cutoffMomentumCoefficient α K hK Λ j k := by
  filter_upwards [secondCutoffL2_ae α K Λ j,
    cutoffMomentumCoefficient_ae α K hK Λ j] with k hs hm
  rw [hs, hm]
  by_cases h : ‖k‖ ≤ Λ <;> simp [h, sq, mul_assoc]

theorem secondCutoff_sum (α : ℝ≥0) (K Λ : ℝ) :
    ∑ j : Fin 3, secondCutoffL2 α K Λ j = singularCutoffL2 α K Λ := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (secondCutoffL2 α K Λ),
    ae_all_iff.mpr (fun j => secondCutoffL2_ae α K Λ j),
    singularCutoffL2_ae α K Λ] with k hs hj hb
  rw [hs, hb]
  simp only [Finset.sum_apply]
  by_cases h : ‖k‖ ≤ Λ
  · simp only [hj, h, ite_true, singularCoefficient, ← Finset.sum_mul,
      ← Complex.ofReal_pow, ← Complex.ofReal_sum]
    rw [← EuclideanSpace.real_norm_sq_eq]
  · simp [hj, h]

theorem cutoff_cancel (α : ℝ≥0) (K : ℝ) (hK : 0 < K) {Λ : ℝ} (hKΛ : K ≤ Λ) :
    cutoffL2 α Λ + cutoffCoefficientL2 α K hK Λ + singularCutoffL2 α K Λ = cutoffL2 α K := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (cutoffL2 α Λ + cutoffCoefficientL2 α K hK Λ)
    (singularCutoffL2 α K Λ), Lp.coeFn_add (cutoffL2 α Λ) (cutoffCoefficientL2 α K hK Λ),
    cutoffL2_ae α Λ, cutoffCoefficientL2_ae α K hK Λ,
    singularCutoffL2_ae α K Λ, cutoffL2_ae α K] with k hs ha hv hb hc ht
  rw [hs, Pi.add_apply, ha, Pi.add_apply, hv, hb, hc, ht]
  by_cases h : ‖k‖ ≤ Λ
  · simp only [h, ite_true, cutoffFormFactor, singularCoefficient,
      ← Complex.ofReal_mul, ← Complex.ofReal_add]
    exact congrArg Complex.ofReal (coefficient_cancel α K k)
  · have hKk : ¬ ‖k‖ ≤ K := fun hk => h (hk.trans hKΛ)
    simp [h, hKk, cutoffFormFactor]

end Froehlich.Gross
