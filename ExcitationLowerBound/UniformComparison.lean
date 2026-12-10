module

public import StrongCoupling.Analysis.MinMax.EnergyWindow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The uniform variational comparison

Choose one energy window and one family of maps before fixing the
dimension of the trial space. The quadratic levels carry the same 3/2
shift as the transport estimate. The two shifts cancel exactly.
-/

@[expose] public section

set_option autoImplicit false

open MathPhys MathPhys.Form StrongCoupling.MinMax

namespace ExcitationLowerBound

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The variational step of the excitation bound. The source form is given on
its ambient-norm domain for each admissible coupling. The occupation sequence
starts at zero, so the first trial space uses occupation index zero. -/
theorem uniform_lower_bound_of_transport
    (q : (α : ℝ) → 1 ≤ α → Form E) (r : Form F) (e c : ℝ) (level : ℕ → ℝ)
    (htrial : ∀ n : ℕ, (trialSubspaces (E := E) n).Nonempty)
    {d : ℝ} (hr : ∀ u, d * ‖u‖ ^ 2 ≤ diagonal r u)
    (hlevel : ∀ k, level k < 1)
    (hvalues : ∀ n : ℕ, 1 ≤ n → value r n = c + 3 / 2 + level (n - 1))
    (htransport : ∀ D : ℝ, 0 < D →
      ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧ ∀ (α : ℝ) (hα : 1 ≤ α), A ≤ α →
        ∃ T : E →ₗ[ℂ] F, ∀ u : E, ‖u‖ = 1 → diagonal (q α hα) u ≤ e + D * α⁻¹ ^ 2 →
          1 / 8 ≤ ‖T u‖ ^ 2 ∧
          diagonal r (T u) / ‖T u‖ ^ 2 ≤
            α ^ 2 * (diagonal (q α hα) u - e) + 3 / 2 + C * α ^ (-(1 : ℝ) / 58)) :
    ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ (α : ℝ) (hα : 1 ≤ α), A ≤ α →
      e + α ^ (-2 : ℝ) * (c + level (n - 1)) - C * α ^ (-2 - (1 / 58 : ℝ)) ≤
        value (q α hα) n := by
  let D := |c| + 2
  obtain ⟨A, C, hA, hC, hmap⟩ := htransport D (by unfold D; positivity)
  refine ⟨A, C, hA, hC, ?_⟩
  intro n hn α hα hlarge
  obtain ⟨T, hT⟩ := hmap α hα hlarge
  have hp : 0 < α := zero_lt_one.trans_le hα
  let b := -(α ^ 2 * e) + 3 / 2 + C * α ^ (-(1 : ℝ) / 58)
  refine le_trans ?_ (min_window_le_value (q α hα) r hn (htrial n) hr T
    (w := e + D * α⁻¹ ^ 2) (b := b) (sq_pos_of_pos hp) (by norm_num : (0 : ℝ) < 1 / 8)
    (fun u hu he => ⟨(hT u hu he).1, ?_⟩))
  · apply le_min
    · have hD : c + level (n - 1) ≤ D := by
        unfold D
        linarith only [le_abs_self c, hlevel (n - 1)]
      have hpow : α ^ (-2 : ℝ) = α⁻¹ ^ 2 := by
        rw [Real.rpow_neg hp.le, Real.rpow_two, inv_pow]
      rw [hpow, mul_comm D]
      exact (sub_le_self _ (mul_nonneg hC.le (Real.rpow_nonneg hp.le _))).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left hD (sq_nonneg _)) _)
    · rw [hvalues n hn, le_div_iff₀ (sq_pos_of_pos hp)]
      have hcancel : α ^ 2 * α ^ (-2 : ℝ) = 1 := by
        rw [← Real.rpow_two, ← Real.rpow_add hp]
        norm_num
      have herror : α ^ 2 * α ^ (-2 - (1 / 58 : ℝ)) = α ^ (-(1 : ℝ) / 58) := by
        rw [← Real.rpow_two, ← Real.rpow_add hp]
        congr 1
        ring
      dsimp only [b]
      rw [mul_comm _ (α ^ 2), mul_sub, mul_add, ← mul_assoc, hcancel,
        mul_left_comm (α ^ 2) C, herror]
      exact le_of_eq (by ring)
  · dsimp only [b]
    linarith only [(hT u hu he).2]

end ExcitationLowerBound
