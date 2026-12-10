module

public import Froehlich.Fiber.Gross.MomentumGraph
public import Froehlich.Fiber.Gross.NumberGraph
public import Froehlich.Fiber.WeightContinuity

/-!
# Uniform momentum continuity of free graph weights

The normalized shifted number coefficient is bounded by one and is
Lipschitz in total momentum. Products with the already normalized kinetic
coefficients control the mixed graph weight. The resulting bounds are
uniform in every particle sector, which is essential for the full-space
operator-valued multipliers.
-/

@[expose] public section

noncomputable section

namespace Froehlich.Fiber.Gross

def shiftedNumberRatio (P : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) : ℝ :=
  Fock.numberWeight n / energyWeight P n k

theorem numberWeight_le_energyWeight (P : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) :
    Fock.numberWeight n ≤ energyWeight P n k := by
  apply (sq_le_sq₀ (Fock.numberWeight_pos n).le (zero_le_one.trans (one_le_energyWeight P n k))).mp
  rw [Fock.numberWeight_sq, energyWeight_sq]
  unfold freeSymbol
  nlinarith [sq_nonneg ‖Fock.sectorMomentum n k - P‖]

theorem shiftedNumberRatio_bound (P : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) :
    |shiftedNumberRatio P n k| ≤ 1 := by
  rw [shiftedNumberRatio, abs_div, abs_of_pos (Fock.numberWeight_pos n),
    abs_of_pos (zero_lt_one.trans_le (one_le_energyWeight P n k))]
  exact (div_le_one (zero_lt_one.trans_le (one_le_energyWeight P n k))).mpr
    (numberWeight_le_energyWeight P n k)

theorem shiftedNumberRatio_sub_le (P Q : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) :
    |shiftedNumberRatio P n k - shiftedNumberRatio Q n k| ≤ ‖P - Q‖ := by
  have h := MathPhys.normalized_sub_le (Fock.numberWeight n) (Fock.numberWeight n)
    (energyWeight P n k) (energyWeight Q n k) (one_le_energyWeight P n k)
    (zero_lt_one.trans_le (one_le_energyWeight Q n k))
    (by simpa only [abs_of_pos (Fock.numberWeight_pos n)] using numberWeight_le_energyWeight Q n k)
  simp only [sub_self, abs_zero, zero_add] at h
  exact h.trans (energyWeight_sub_le P Q n k)

theorem momentumRootRatio_factor (P : Fock.Momentum) (j : Fin 3) (n : ℕ) (k : Fock.Configuration n) :
    momentumRootRatio P j n k = -(shiftedNumberRatio P n k * kineticRatio P j n k) := by
  rw [momentumRootRatio, shiftedNumberRatio, kineticRatio, kineticSymbol,
    div_mul_div_comm, ← pow_two, energyWeight_sq]
  ring

theorem numberGraphRatio_factor (P : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) :
    numberGraphRatio P n k = shiftedNumberRatio P n k ^ 2 := by
  rw [shiftedNumberRatio, div_pow, Fock.numberWeight_sq, energyWeight_sq]
  rfl

private theorem product_sub_le {a b c d : ℝ} (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |a * b - c * d| ≤ |a - c| + |b - d| := by
  have he : a * b - c * d = (a - c) * b + c * (b - d) := by ring
  rw [he]
  calc
    _ ≤ |(a - c) * b| + |c * (b - d)| := abs_add_le _ _
    _ = |a - c| * |b| + |c| * |b - d| := by rw [abs_mul, abs_mul]
    _ ≤ |a - c| * 1 + 1 * |b - d| := add_le_add
      (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
    _ = _ := by ring

theorem momentumRootRatio_sub_le (P Q : Fock.Momentum) (j : Fin 3) (n : ℕ) (k : Fock.Configuration n) :
    |momentumRootRatio P j n k - momentumRootRatio Q j n k| ≤ 3 * ‖P - Q‖ := by
  rw [momentumRootRatio_factor, momentumRootRatio_factor, neg_sub_neg, abs_sub_comm]
  have h := product_sub_le (kineticRatio_bound P j n k) (shiftedNumberRatio_bound Q n k)
    (a := shiftedNumberRatio P n k) (d := kineticRatio Q j n k)
  exact h.trans (by linarith [shiftedNumberRatio_sub_le P Q n k, kineticRatio_sub_le P Q j n k])

theorem numberGraphRatio_sub_le (P Q : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) :
    |numberGraphRatio P n k - numberGraphRatio Q n k| ≤ 2 * ‖P - Q‖ := by
  rw [numberGraphRatio_factor, numberGraphRatio_factor, pow_two, pow_two]
  have h := product_sub_le (shiftedNumberRatio_bound P n k) (shiftedNumberRatio_bound Q n k)
    (a := shiftedNumberRatio P n k) (d := shiftedNumberRatio Q n k)
  exact h.trans (by linarith [shiftedNumberRatio_sub_le P Q n k])

theorem momentumRootGraph_sub_norm_le (P Q : Fock.Momentum) (j : Fin 3) :
    ‖momentumRootGraph P j - momentumRootGraph Q j‖ ≤ 3 * ‖P - Q‖ := by
  apply lp.diagonalMap_sub_norm_le _ _ _ _ _ _ (by positivity)
  intro n
  apply Fock.sectorMultiplier_sub_norm_le n _ _ _ _ _ _ _ _ (by positivity)
  intro k
  simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using
    momentumRootRatio_sub_le P Q j n k

theorem freeNumberGraph_sub_norm_le (P Q : Fock.Momentum) :
    ‖freeNumberGraph P - freeNumberGraph Q‖ ≤ 2 * ‖P - Q‖ := by
  apply lp.diagonalMap_sub_norm_le _ _ _ _ _ _ (by positivity)
  intro n
  apply Fock.sectorMultiplier_sub_norm_le n _ _ _ _ _ _ _ _ (by positivity)
  intro k
  simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using
    numberGraphRatio_sub_le P Q n k

theorem momentumRootGraph_continuous (j : Fin 3) : Continuous (fun P => momentumRootGraph P j) := by
  apply LipschitzWith.continuous (K := 3)
  apply LipschitzWith.of_dist_le_mul
  intro P Q
  simpa only [dist_eq_norm, NNReal.coe_ofNat] using momentumRootGraph_sub_norm_le P Q j

theorem freeNumberGraph_continuous : Continuous freeNumberGraph := by
  apply LipschitzWith.continuous (K := 2)
  apply LipschitzWith.of_dist_le_mul
  intro P Q
  simpa only [dist_eq_norm, NNReal.coe_ofNat] using freeNumberGraph_sub_norm_le P Q

end Froehlich.Fiber.Gross
