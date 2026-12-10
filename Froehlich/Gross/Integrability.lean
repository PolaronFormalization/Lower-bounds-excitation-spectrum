module

public import Froehlich.Gross.Coefficient
public import Froehlich.FormFactor.TailVector

/-!
# Gross dressing as a one-particle vector

The high-momentum coefficient `-√α / (|k| (1+|k|²))` and its three first
momentum moments belong to L². Bounded multipliers of the explicit radial
tail construct these vectors and retain their literal coefficient formulas.
Their norms vanish as the dressing cutoff tends to infinity.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Froehlich.Gross

def radialFactor (k : Fock.Momentum) : ℂ := -(‖k‖ / (1 + ‖k‖ ^ 2) : ℝ)

theorem radialFactor_measurable : Measurable radialFactor := by
  unfold radialFactor
  fun_prop

theorem radialFactor_bound (k : Fock.Momentum) : ‖radialFactor k‖ ≤ 1 := by
  have hd : 0 < 1 + ‖k‖ ^ 2 := by positivity
  simp only [radialFactor, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_div, abs_of_nonneg (norm_nonneg k), abs_of_pos hd]
  apply (div_le_one hd).mpr
  nlinarith [sq_nonneg (‖k‖ - 1 / 2)]

theorem coefficient_factorization (α : ℝ≥0) (K : ℝ) (k : Fock.Momentum) :
    (coefficient α K k : ℂ) = radialFactor k * (tailFormFactor α K k : ℂ) := by
  by_cases hk : K < ‖k‖
  · simp only [coefficient, tailFormFactor, ite_eq_left hk, radialFactor, formFactor,
      ← Complex.ofReal_mul, ← Complex.ofReal_neg]
    apply congrArg Complex.ofReal
    by_cases hz : ‖k‖ = 0
    · simp [hz]
    · field_simp [hz]
  · simp [coefficient, tailFormFactor, hk]

theorem coefficient_abs_le_tail (α : ℝ≥0) (K : ℝ) (k : Fock.Momentum) :
    |coefficient α K k| ≤ tailFormFactor α K k := by
  have h := mul_le_mul_of_nonneg_right (radialFactor_bound k)
    (norm_nonneg (tailFormFactor α K k : ℂ))
  rw [← norm_mul, ← coefficient_factorization] at h
  simpa only [one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (tailFormFactor_nonneg α K k)] using h

/-- The infinite-cutoff Gross dressing coefficient as an actual L² vector. -/
def coefficientL2 (α : ℝ≥0) (K : ℝ) (hK : 0 < K) : Fock.OneParticleSpace :=
  MathPhys.L2.boundedMultiplier radialFactor radialFactor_measurable
    (Filter.Eventually.of_forall radialFactor_bound) (tailL2 α K hK)

theorem coefficientL2_ae (α : ℝ≥0) (K : ℝ) (hK : 0 < K) :
    coefficientL2 α K hK =ᵐ[volume] fun k => (coefficient α K k : ℂ) := by
  filter_upwards [MathPhys.L2.boundedMultiplier_ae radialFactor radialFactor_measurable
    (Filter.Eventually.of_forall radialFactor_bound) (tailL2 α K hK), tailL2_ae α K hK]
    with k hk ht
  exact hk.symm.trans ((congrArg (radialFactor k * ·) ht).trans
    (coefficient_factorization α K k).symm)

theorem coefficient_memLp (α : ℝ≥0) (K : ℝ) (hK : 0 < K) :
    MemLp (fun k => (coefficient α K k : ℂ)) 2 volume :=
  (Lp.memLp (coefficientL2 α K hK)).ae_eq (coefficientL2_ae α K hK)

theorem coefficientL2_norm_le (α : ℝ≥0) (K : ℝ) (hK : 0 < K) :
    ‖coefficientL2 α K hK‖ ≤ ‖tailL2 α K hK‖ := by
  let T : Fock.OneParticleSpace →L[ℂ] Fock.OneParticleSpace :=
    MathPhys.L2.boundedMultiplier radialFactor radialFactor_measurable
      (Filter.Eventually.of_forall radialFactor_bound)
  have hb : ‖T‖ ≤ 1 := MathPhys.L2.boundedMultiplier_opNorm_le _ _ zero_le_one _
  exact (T.le_opNorm (tailL2 α K hK)).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hb (norm_nonneg (tailL2 α K hK)))

theorem coefficientL2_norm_sq_le (α : ℝ≥0) (K : ℝ) (hK : 0 < K) :
    ‖coefficientL2 α K hK‖ ^ 2 ≤ 4 * Real.pi * (α : ℝ) / K := by
  rw [← tailL2_norm_sq α K hK]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (coefficientL2_norm_le α K hK)

@[simp] theorem coefficientL2_zero (K : ℝ) (hK : 0 < K) : coefficientL2 0 K hK = 0 := by
  simp [coefficientL2]

end Froehlich.Gross
