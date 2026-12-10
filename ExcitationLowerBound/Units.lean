module

public import StrongCoupling.Hamiltonian.Fiber

/-!
# Converting the error term to library units

The constants and occupation level can be held fixed across the change
of units. In particular, the same threshold works for all indices.
-/

@[expose] public section

set_option autoImplicit false

open StrongCoupling.Hamiltonian StrongCoupling.MinMax

namespace ExcitationLowerBound

/-- At zero momentum, the manuscript bound is equivalent to the library
bound at the nonnegative coupling corresponding to the signed coefficient. -/
theorem lower_bound_iff_library {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n)
    (e c Λ C : ℝ) :
    e + α ^ (-2 : ℝ) * (c + Λ) - C * α ^ (-2 - (1 / 58 : ℝ)) ≤ fiberLevel α hα 0 n ↔
    α ^ 2 * e + (c + Λ) - C * α ^ (-(1 : ℝ) / 58) ≤
      embeddedValue (Froehlich.Fiber.form (Froehlich.coupling (signedCoupling α)) 0) n := by
  have hcancel : α ^ 2 * α ^ (-2 : ℝ) = 1 := by
    rw [← Real.rpow_two, ← Real.rpow_add hα]
    norm_num
  have herror : α ^ 2 * α ^ (-2 - (1 / 58 : ℝ)) = α ^ (-(1 : ℝ) / 58) := by
    rw [← Real.rpow_two, ← Real.rpow_add hα]
    congr 1
    ring
  rw [fiberLevel_eq_canonical α hα 0 hn, smul_zero,
    ← mul_le_mul_iff_right₀ (sq_pos_of_pos hα), mul_sub, mul_add, ← mul_assoc, hcancel, one_mul,
    mul_left_comm (α ^ 2) C, herror, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hα.ne', one_pow, one_mul]

end ExcitationLowerBound
