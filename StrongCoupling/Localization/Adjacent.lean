module

public import StrongCoupling.Localization.Sector
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Adjacent weights in a number partition

For a tridiagonal interaction the only factor introduced at an edge is
the inner product of the two neighboring unit vectors. Its loss from one
is half the squared distance. Given a uniform upper bound ε for this loss,
the normalized losses themselves can be realized as adjacent inner products
of another partition. The second partition lets us bound the defect using
the same diagonal interaction estimate, even after cutoff removal.
-/

@[expose] public section

noncomputable section

namespace StrongCoupling.Localization.NumberPartition

/-- Factor acting on a matrix element between sectors n and n + 1. -/
def adjacent (p : NumberPartition) (n : ℕ) : ℝ :=
  p.left n * p.left (n + 1) + p.right n * p.right (n + 1)

theorem adjacent_loss (p : NumberPartition) (n : ℕ) :
    1 - p.adjacent n =
      (|p.left (n + 1) - p.left n| ^ 2 + |p.right (n + 1) - p.right n| ^ 2) / 2 := by
  rw [sq_abs, sq_abs, adjacent]
  linarith only [p.identity n, p.identity (n + 1)]

def ofAngles (θ : ℕ → ℝ) : NumberPartition where
  left := ⟨fun n => Real.cos (θ n), fun _ => Real.abs_cos_le_one _⟩
  right := ⟨fun n => Real.sin (θ n), fun _ => Real.abs_sin_le_one _⟩
  identity _ := Real.cos_sq_add_sin_sq _

theorem adjacent_ofAngles (θ : ℕ → ℝ) (n : ℕ) :
    (ofAngles θ).adjacent n = Real.cos (θ (n + 1) - θ n) := by
  rw [Real.cos_sub, mul_comm (Real.cos (θ (n + 1))), mul_comm (Real.sin (θ (n + 1)))]
  rfl

/-- Prescribe the successive angles by the arccosines of the requested factors. -/
theorem exists_adjacent (d : ℕ → ℝ) (hd : ∀ n, |d n| ≤ 1) :
    ∃ p : NumberPartition, ∀ n, p.adjacent n = d n := by
  let θ (n : ℕ) := ∑ k ∈ Finset.range n, Real.arccos (d k)
  refine ⟨ofAngles θ, ?_⟩
  intro n
  rw [adjacent_ofAngles]
  unfold θ
  rw [Finset.sum_range_succ, add_sub_cancel_left, Real.cos_arccos
    (abs_le.mp (hd n)).1 (abs_le.mp (hd n)).2]

theorem exists_defect_partition (p : NumberPartition) {ε : ℝ} (hε : 0 < ε)
    (hinc : ∀ n, |p.left (n + 1) - p.left n| ^ 2 +
      |p.right (n + 1) - p.right n| ^ 2 ≤ 2 * ε) :
    ∃ q : NumberPartition, ∀ n, 1 - p.adjacent n = ε * q.adjacent n := by
  let d (n : ℕ) := (1 - p.adjacent n) / ε
  have hd (n : ℕ) : |d n| ≤ 1 := by
    dsimp only [d]
    rw [adjacent_loss, abs_of_nonneg (by positivity), div_le_iff₀ hε]
    linarith only [hinc n]
  obtain ⟨q, hq⟩ := exists_adjacent d hd
  refine ⟨q, fun n => ?_⟩
  rw [hq, show d n = (1 - p.adjacent n) / ε from rfl, mul_div_cancel₀ _ hε.ne']

end StrongCoupling.Localization.NumberPartition
