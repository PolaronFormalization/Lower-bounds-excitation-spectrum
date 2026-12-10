module

public import StrongCoupling.Analysis.Sobolev.WeakGraph
public import StrongCoupling.Analysis.Compactness.Hilbert

/-!
# Weak compactness of Sobolev sequences

The weak subsequence theorem applies to the complex Sobolev graph and to its real form
at every order.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter
open scoped Topology InnerProductSpace
namespace StrongCoupling.Analysis.Sobolev

/-- Bounded complex weak Sobolev sequences have weakly convergent subsequences. -/
theorem WeakSpace.exists_weak_subsequence (m : ℕ)
    (u : ℕ → WeakSpace m) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ x : WeakSpace m, ‖x‖ ≤ C ∧
      (∀ y : WeakSpace m,
        Tendsto (fun n => ⟪u (σ n), y⟫_ℂ) atTop (𝓝 ⟪x, y⟫_ℂ)) ∧
      ‖x‖ ≤ liminf (fun n => ‖u (σ n)‖) atTop :=
  InnerProductSpace.exists_weak_subsequence_of_bounded (𝕜 := ℂ) u hC

/-- The same theorem on the closed real fixed-conjugation graph. -/
theorem RealWeakSpace.exists_weak_subsequence (m : ℕ)
    (u : ℕ → RealWeakSpace m) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ x : RealWeakSpace m, ‖x‖ ≤ C ∧
      (∀ y : RealWeakSpace m,
        Tendsto (fun n => ⟪u (σ n), y⟫_ℝ) atTop (𝓝 ⟪x, y⟫_ℝ)) ∧
      ‖x‖ ≤ liminf (fun n => ‖u (σ n)‖) atTop :=
  InnerProductSpace.exists_weak_subsequence_of_bounded (𝕜 := ℝ) u hC

end StrongCoupling.Analysis.Sobolev
