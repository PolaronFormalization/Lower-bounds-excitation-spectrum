module

public import MathPhys.Analysis.Operators.Invertibility

/-!
# Resolvents below a lower energy bound

A lower bound `m` on a self-adjoint operator gives a bounded two-sided
resolvent at every real `e < m`, with norm at most `(m-e)⁻¹`. The proof
obtains a norm lower bound by Cauchy–Schwarz and then applies the closed
range inverse construction on the actual shifted operator domain.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem lower_shift_bound (A : H →ₗ.[ℂ] H) {m e : ℝ}
    (hlower : ∀ u : A.domain, m * ‖(u : H)‖ ^ 2 ≤ (⟪(u : H), A u⟫_ℂ).re)
    (he : e < m) (u : A.domain) :
    ‖(u : H)‖ ≤ (m - e)⁻¹ * ‖A.shift (e : ℂ) u‖ := by
  have hr : (⟪(u : H), (u : H)⟫_ℂ).re = ‖(u : H)‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  have hi : (⟪(u : H), A.shift (e : ℂ) u⟫_ℂ).re =
      (⟪(u : H), A u⟫_ℂ).re - e * ‖(u : H)‖ ^ 2 := by
    rw [shift_apply, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hr]
  have hc := (Complex.re_le_norm ⟪(u : H), A.shift (e : ℂ) u⟫_ℂ).trans
    (norm_inner_le_norm (𝕜 := ℂ) (u : H) (A.shift (e : ℂ) u))
  rw [hi] at hc
  have hn : (m - e) * ‖(u : H)‖ ≤ ‖A.shift (e : ℂ) u‖ := by
    by_cases hz : ‖(u : H)‖ = 0
    · simpa only [hz, mul_zero] using norm_nonneg (A.shift (e : ℂ) u)
    · have hp := lt_of_le_of_ne (norm_nonneg (u : H)) (Ne.symm hz)
      nlinarith [hlower u]
  calc
    ‖(u : H)‖ ≤ ‖A.shift (e : ℂ) u‖ / (m - e) :=
      (le_div_iff₀ (sub_pos.mpr he)).mpr ((mul_comm _ _).trans_le hn)
    _ = (m - e)⁻¹ * ‖A.shift (e : ℂ) u‖ := by rw [div_eq_mul_inv, mul_comm]

variable [CompleteSpace H]

/-- A real parameter strictly below a lower energy bound admits a bounded resolvent. -/
theorem exists_resolvent_of_lower_bound (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    {m e : ℝ}
    (hlower : ∀ u : A.domain, m * ‖(u : H)‖ ^ 2 ≤ (⟪(u : H), A u⟫_ℂ).re)
    (he : e < m) :
    ∃ R : H →L[ℂ] H, A.IsResolvent (e : ℂ) R ∧ ‖R‖ ≤ (m - e)⁻¹ := by
  have hC : 0 ≤ (m - e)⁻¹ := inv_nonneg.mpr (sub_pos.mpr he).le
  let R := (A.shift (e : ℂ)).inverseOfBound (A.shift_isSelfAdjoint hA e) hC
    (A.lower_shift_bound hlower he)
  have h := (A.shift (e : ℂ)).inverseOfBound_isResolvent (A.shift_isSelfAdjoint hA e) hC
    (A.lower_shift_bound hlower he)
  refine ⟨R, ⟨h.mem_domain, ?_, ?_⟩,
    (A.shift (e : ℂ)).inverseOfBound_norm_le _ hC (A.lower_shift_bound hlower he)⟩
  · intro f
    have hf := h.left_inv f
    change A.shift (e : ℂ) ⟨R f, h.mem_domain f⟩ - (0 : ℂ) • R f = f at hf
    simpa only [zero_smul, sub_zero] using hf
  · intro u
    have hu := h.right_inv u
    change R (A.shift (e : ℂ) u - (0 : ℂ) • (u : H)) = (u : H) at hu
    simpa only [zero_smul, sub_zero] using hu

end LinearPMap
