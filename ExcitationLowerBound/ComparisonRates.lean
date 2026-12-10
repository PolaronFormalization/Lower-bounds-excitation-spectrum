module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Normalization and the final error power

In the energy comparison after the shifted cutoff, the loss in the
coercivity coefficient is of order δ and the squared norm loss is of
order δ². Dividing by their product preserves an error of order δ.
For the revised choice δ = α^(-1/58), both cutoff errors are smaller.
-/

@[expose] public section

set_option autoImplicit false

namespace ExcitationLowerBound

/-- Division by the retained mass in the comparison. Here `x` is the scaled
excess energy, `p` the squared norm after projection and `q` the unnormalized
quadratic energy. The multiplicative and additive errors have separate constants because the quadratic energy can be negative. -/
theorem projected_quotient_le {x p q δ c a k M : ℝ}
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hc : 0 ≤ c) (ha : 0 ≤ a) (hk : 0 ≤ k) (hM : 0 ≤ M)
    (hsmall : (c + k) * δ ≤ 1 / 2) (hx : x ≤ M)
    (hp : 1 - p ≤ k * δ ^ 2) (hp' : p ≤ 1)
    (hq : (1 - c * δ) * q ≤ x + 3 / 4 + a * δ) :
    q / p ≤ x + 3 / 4 + 2 * (a + (c + k) * (M + 1)) * δ := by
  have hcδ : 0 ≤ c * δ := mul_nonneg hc hδ
  have hkδ : 0 ≤ k * δ := mul_nonneg hk hδ
  have hpδ := hp.trans (mul_le_mul_of_nonneg_left (show δ ^ 2 ≤ δ by nlinarith) hk)
  have hp0 : 0 < p := by linarith
  have hfactor : 0 < 1 - c * δ := by linarith
  let d := (1 - c * δ) * p
  have hd : 1 - d ≤ (c + k) * δ := by
    unfold d
    nlinarith [mul_le_of_le_one_right hcδ hp']
  have hd' : 0 ≤ 1 - d := by
    unfold d
    nlinarith [mul_nonneg hcδ hp0.le]
  have he := (mul_le_mul_of_nonneg_left (show x + 3 / 4 ≤ M + 1 by linarith) hd').trans
    (mul_le_mul_of_nonneg_right hd (by linarith))
  have ht := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ d by linarith)
    (show 0 ≤ 2 * (a + (c + k) * (M + 1)) * δ by positivity)
  rw [div_le_iff₀ hp0, ← mul_le_mul_iff_right₀ hfactor]
  refine hq.trans ?_
  unfold d at he ht
  linarith only [he, ht]

/-- The two shifted-cutoff errors and the projected quotient estimate
give exponent 2 + 1/58 with the same threshold for all trial spaces. -/
theorem shifted_cutoff_quotient_le {α c k z y e q : ℝ} (ha : 1 ≤ α) (hc : 0 ≤ c)
    (hq : q ≤ α ^ 2 * (z - e) + 3 / 4 + k * α ^ (-(1 : ℝ) / 58))
    (hz : z ≤ y + c * (α ^ (-(2 + (1 / 29 : ℝ))) + α ^ (-(4 - (2 / 29 : ℝ))))) :
    α ^ (-2 : ℝ) * q ≤ y - e + 3 / (4 * α ^ 2) +
      (k + 2 * c) * α ^ (-2 - (1 / 58 : ℝ)) := by
  have hα : 0 < α := zero_lt_one.trans_le ha
  have hb : z ≤ y + c * (α ^ (-2 - (1 / 58 : ℝ)) + α ^ (-2 - (1 / 58 : ℝ))) :=
    hz.trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (add_le_add (Real.rpow_le_rpow_of_exponent_le ha (by norm_num))
        (Real.rpow_le_rpow_of_exponent_le ha (by norm_num))) hc) _)
  have hscale : α ^ (-2 : ℝ) * α ^ 2 = 1 := by
    rw [← Real.rpow_two, ← Real.rpow_add hα]
    norm_num
  have herror : α ^ (-2 : ℝ) * α ^ (-(1 : ℝ) / 58) = α ^ (-2 - (1 / 58 : ℝ)) := by
    rw [← Real.rpow_add hα]
    congr 1
    ring
  have hshift : α ^ (-2 : ℝ) * (3 / 4) = 3 / (4 * α ^ 2) := by
    rw [Real.rpow_neg hα.le, Real.rpow_two]
    ring
  refine (mul_le_mul_of_nonneg_left hq (Real.rpow_nonneg hα.le _)).trans ?_
  rw [mul_add, mul_add, ← mul_assoc, hscale, one_mul, hshift,
    mul_left_comm (α ^ (-2 : ℝ)) k, herror]
  linarith only [hb]

end ExcitationLowerBound
