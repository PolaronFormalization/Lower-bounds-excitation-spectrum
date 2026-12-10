module

public import MathPhys.Analysis.Operators.Adjoint
public import Mathlib.Tactic.Linarith

/-!
# Operators perturbed on a fixed domain

For a partially defined operator `A`, an algebraic linear map on `A.domain`
defines the sum `A + B` on exactly that domain. A relative bound controls
the two graph norms in both directions when its coefficient is below one.
The perturbation need not be bounded in the ambient Hilbert norm.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The operator sum with its full, unchanged original domain. -/
def perturb (A : H →ₗ.[ℂ] H) (B : A.domain →ₗ[ℂ] H) : H →ₗ.[ℂ] H where
  domain := A.domain
  toFun := A.toFun + B

@[simp] theorem perturb_domain (A : H →ₗ.[ℂ] H) (B : A.domain →ₗ[ℂ] H) :
    (A.perturb B).domain = A.domain := rfl

@[simp] theorem perturb_apply (A : H →ₗ.[ℂ] H) (B : A.domain →ₗ[ℂ] H)
    (u : A.domain) : A.perturb B u = A u + B u := rfl

theorem perturb_symmetric (A : H →ₗ.[ℂ] H) (hA : A.IsFormalAdjoint A)
    (B : A.domain →ₗ[ℂ] H)
    (hB : ∀ u v : A.domain, ⟪B u, (v : H)⟫_ℂ = ⟪(u : H), B v⟫_ℂ) :
    (A.perturb B).IsFormalAdjoint (A.perturb B) := by
  intro u v
  change ⟪A u + B u, (v : H)⟫_ℂ = ⟪(u : H), A v + B v⟫_ℂ
  rw [inner_add_left, inner_add_right, hA u v, hB u v]

theorem perturb_norm_le (A : H →ₗ.[ℂ] H) (B : A.domain →ₗ[ℂ] H) {a b : ℝ}
    (hB : ∀ u, ‖B u‖ ≤ a * ‖A u‖ + b * ‖(u : H)‖) (u : A.domain) :
    ‖A.perturb B u‖ ≤ (1 + a) * ‖A u‖ + b * ‖(u : H)‖ := by
  have ht := norm_add_le (A u) (B u)
  have hb := hB u
  change ‖A u + B u‖ ≤ _
  linarith

theorem perturb_reverse_bound (A : H →ₗ.[ℂ] H) (B : A.domain →ₗ[ℂ] H) {a b : ℝ}
    (hB : ∀ u, ‖B u‖ ≤ a * ‖A u‖ + b * ‖(u : H)‖) (u : A.domain) :
    (1 - a) * ‖A u‖ ≤ ‖A.perturb B u‖ + b * ‖(u : H)‖ := by
  have he : A u = A.perturb B u - B u := by rw [perturb_apply, add_sub_cancel_right]
  have ht : ‖A u‖ ≤ ‖A.perturb B u‖ + ‖B u‖ := by
    calc
      ‖A u‖ = ‖A.perturb B u - B u‖ := congrArg norm he
      _ ≤ _ := norm_sub_le _ _
  have hb := hB u
  nlinarith

/-- The perturbed graph norm is controlled by the original graph norm. -/
theorem perturb_graph_bound (A : H →ₗ.[ℂ] H) (B : A.domain →ₗ[ℂ] H) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hB : ∀ u, ‖B u‖ ≤ a * ‖A u‖ + b * ‖(u : H)‖) (u : A.domain) :
    ‖(u : H)‖ + ‖A.perturb B u‖ ≤ (2 + a + b) * (‖(u : H)‖ + ‖A u‖) := by
  have h := A.perturb_norm_le B hB u
  have h1 := mul_nonneg (show 0 ≤ 1 + a by linarith) (norm_nonneg (u : H))
  have h2 := mul_nonneg (show 0 ≤ 1 + b by linarith) (norm_nonneg (A u))
  nlinarith

/-- A relative bound below one also controls the original graph norm. -/
theorem perturb_graph_reverse_bound (A : H →ₗ.[ℂ] H) (B : A.domain →ₗ[ℂ] H)
    {a b : ℝ} (ha : a < 1) (hb : 0 ≤ b)
    (hB : ∀ u, ‖B u‖ ≤ a * ‖A u‖ + b * ‖(u : H)‖) (u : A.domain) :
    ‖(u : H)‖ + ‖A u‖ ≤
      (1 + (1 + b) / (1 - a)) * (‖(u : H)‖ + ‖A.perturb B u‖) := by
  have hc : 0 < 1 - a := sub_pos.mpr ha
  have he : 1 + (1 + b) / (1 - a) = (2 - a + b) / (1 - a) := by
    field_simp [ne_of_gt hc]
    ring
  rw [he, div_mul_eq_mul_div]
  apply (le_div_iff₀ hc).mpr
  have h := A.perturb_reverse_bound B hB u
  have hrest := mul_nonneg (show 0 ≤ 1 - a + b by linarith) (norm_nonneg (A.perturb B u))
  nlinarith [norm_nonneg (u : H)]

end LinearPMap
