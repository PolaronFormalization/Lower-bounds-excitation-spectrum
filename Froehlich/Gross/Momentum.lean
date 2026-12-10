module

public import Froehlich.Gross.Integrability

/-!
# First momentum moments of the Gross coefficient

Each coefficient `kⱼ b(k)` is square integrable. The bounded multiplier
representation gives its exact action and a uniform tail bound. These
are the coefficients in the transformed kinetic energy.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Froehlich.Gross

def momentumFactor (j : Fin 3) (k : Fock.Momentum) : ℂ :=
  -(k j * ‖k‖ / (1 + ‖k‖ ^ 2) : ℝ)

theorem momentumFactor_measurable (j : Fin 3) : Measurable (momentumFactor j) := by
  unfold momentumFactor
  fun_prop

theorem momentumFactor_bound (j : Fin 3) (k : Fock.Momentum) :
    ‖momentumFactor j k‖ ≤ 1 := by
  have hd : 0 < 1 + ‖k‖ ^ 2 := by positivity
  have hj : |k j| ≤ ‖k‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le k j
  simp only [momentumFactor, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_div, abs_mul, abs_of_nonneg (norm_nonneg k), abs_of_pos hd]
  apply (div_le_one hd).mpr
  nlinarith [mul_le_mul_of_nonneg_right hj (norm_nonneg k)]

private theorem momentum_factorization (α : ℝ≥0) (K : ℝ) (j : Fin 3)
    (k : Fock.Momentum) :
    (k j : ℂ) * (coefficient α K k : ℂ) =
      momentumFactor j k * (tailFormFactor α K k : ℂ) := by
  by_cases hk : K < ‖k‖
  · simp only [coefficient, tailFormFactor, ite_eq_left hk, momentumFactor,
      formFactor, ← Complex.ofReal_mul, ← Complex.ofReal_neg]
    apply congrArg Complex.ofReal
    by_cases hz : ‖k‖ = 0
    · simp [hz]
    · field_simp [hz]
  · simp [coefficient, tailFormFactor, hk]

/-- A first momentum moment of the dressing as an actual one-particle vector. -/
def momentumCoefficient (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (j : Fin 3) : Fock.OneParticleSpace :=
  MathPhys.L2.boundedMultiplier (momentumFactor j) (momentumFactor_measurable j)
    (Filter.Eventually.of_forall (momentumFactor_bound j)) (tailL2 α K hK)

theorem momentumCoefficient_ae (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (j : Fin 3) :
    momentumCoefficient α K hK j =ᵐ[volume] fun k => (k j : ℂ) * (coefficient α K k : ℂ) := by
  filter_upwards [MathPhys.L2.boundedMultiplier_ae (momentumFactor j)
    (momentumFactor_measurable j)
    (Filter.Eventually.of_forall (momentumFactor_bound j)) (tailL2 α K hK),
    tailL2_ae α K hK] with k hk ht
  exact hk.symm.trans ((congrArg (momentumFactor j k * ·) ht).trans
    (momentum_factorization α K j k).symm)

theorem momentumCoefficient_memLp (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (j : Fin 3) :
    MemLp (fun k => (k j : ℂ) * (coefficient α K k : ℂ)) 2 volume :=
  (Lp.memLp (momentumCoefficient α K hK j)).ae_eq (momentumCoefficient_ae α K hK j)

theorem coefficient_momentum_ae (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (j : Fin 3) :
    (fun k => (k j : ℂ) * coefficientL2 α K hK k) =ᵐ[volume]
      momentumCoefficient α K hK j := by
  filter_upwards [coefficientL2_ae α K hK, momentumCoefficient_ae α K hK j] with k hb hm
  rw [hb, hm]

theorem momentumCoefficient_norm_le (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (j : Fin 3) :
    ‖momentumCoefficient α K hK j‖ ≤ ‖tailL2 α K hK‖ := by
  let T : Fock.OneParticleSpace →L[ℂ] Fock.OneParticleSpace :=
    MathPhys.L2.boundedMultiplier (momentumFactor j) (momentumFactor_measurable j)
      (Filter.Eventually.of_forall (momentumFactor_bound j))
  have hb : ‖T‖ ≤ 1 := MathPhys.L2.boundedMultiplier_opNorm_le _ _ zero_le_one _
  exact (T.le_opNorm (tailL2 α K hK)).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hb (norm_nonneg (tailL2 α K hK)))

theorem momentumCoefficient_norm_sq_le (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (j : Fin 3) :
    ‖momentumCoefficient α K hK j‖ ^ 2 ≤ 4 * Real.pi * (α : ℝ) / K := by
  rw [← tailL2_norm_sq α K hK]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (momentumCoefficient_norm_le α K hK j)

end Froehlich.Gross
