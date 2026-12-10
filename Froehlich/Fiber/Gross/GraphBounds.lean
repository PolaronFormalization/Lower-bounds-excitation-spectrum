module

public import Froehlich.Fiber.Gross.Admissible

/-!
# Uniform equivalence of free and dressed graph norms

The relative bound controls each complete graph norm by the other with
constants independent of total momentum. These explicit comparisons are
the integrability estimates needed to lift the exact fiber domain equality
to the full direct integral. At the fixed auxiliary cutoff they hold
without extra smallness hypotheses.
-/

@[expose] public section

noncomputable section

open scoped NNReal

namespace Froehlich.Fiber.Gross

def dressingGraphConstant (α : ℝ≥0) (K : ℝ) : ℝ :=
  2 + (1 / 4 + dressingGraphError α K) + dressingRemainder α K (1 / 4)

def freeGraphConstant (α : ℝ≥0) (K : ℝ) : ℝ :=
  1 + (1 + dressingRemainder α K (1 / 4)) / (1 - (1 / 4 + dressingGraphError α K))

theorem dressingGraphConstant_nonneg (α : ℝ≥0) {K : ℝ} (hK : 0 < K) :
    0 ≤ dressingGraphConstant α K := by
  have h₁ := dressingGraphError_nonneg α hK
  have h₂ := dressingRemainder_nonneg α hK (by norm_num : (0 : ℝ) < 1 / 4)
  unfold dressingGraphConstant
  positivity

theorem freeGraphConstant_nonneg (α : ℝ≥0) {K : ℝ} (hK : 0 < K)
    (hsmall : dressingGraphError α K < 1 / 2) : 0 ≤ freeGraphConstant α K := by
  have h₁ : 0 < 1 - (1 / 4 + dressingGraphError α K) := by linarith
  have h₂ := dressingRemainder_nonneg α hK (by norm_num : (0 : ℝ) < 1 / 4)
  unfold freeGraphConstant
  positivity

theorem dressingOperator_graph_bound (α : ℝ≥0) (K : ℝ) (hK : 0 < K)
    (P : Fock.Momentum) (u : (freeHamiltonian P).domain) :
    ‖(u : Fock.Space)‖ + ‖dressingOperator α K hK P u‖ ≤
      dressingGraphConstant α K * (‖(u : Fock.Space)‖ + ‖freeHamiltonian P u‖) := by
  have ha : 0 ≤ 1 / 4 + dressingGraphError α K := by
    have h := dressingGraphError_nonneg α hK
    positivity
  exact (freeHamiltonian P).perturb_graph_bound (dressingRestriction α K hK P) ha
    (dressingRemainder_nonneg α hK (by norm_num))
    (dressingRestriction_relative_bound α K hK P (by norm_num : (0 : ℝ) < 1 / 4)) u

theorem dressingOperator_graph_reverse_bound (α : ℝ≥0) (K : ℝ) (hK : 0 < K)
    (hsmall : dressingGraphError α K < 1 / 2) (P : Fock.Momentum) (u : (freeHamiltonian P).domain) :
    ‖(u : Fock.Space)‖ + ‖freeHamiltonian P u‖ ≤
      freeGraphConstant α K * (‖(u : Fock.Space)‖ + ‖dressingOperator α K hK P u‖) :=
  (freeHamiltonian P).perturb_graph_reverse_bound (dressingRestriction α K hK P)
    (by linarith : 1 / 4 + dressingGraphError α K < 1)
    (dressingRemainder_nonneg α hK (by norm_num))
    (dressingRestriction_relative_bound α K hK P (by norm_num : (0 : ℝ) < 1 / 4)) u

/-- Uniform forward graph comparison at the fixed admissible cutoff. -/
theorem cutoff_graph_bound (α : ℝ≥0) (P : Fock.Momentum) (u : (freeHamiltonian P).domain) :
    ‖(u : Fock.Space)‖ + ‖dressingOperator α (cutoff α) (cutoff_pos α) P u‖ ≤
      dressingGraphConstant α (cutoff α) * (‖(u : Fock.Space)‖ + ‖freeHamiltonian P u‖) :=
  dressingOperator_graph_bound α (cutoff α) (cutoff_pos α) P u

/-- Uniform reverse graph comparison at the fixed admissible cutoff. -/
theorem cutoff_graph_reverse_bound (α : ℝ≥0) (P : Fock.Momentum) (u : (freeHamiltonian P).domain) :
    ‖(u : Fock.Space)‖ + ‖freeHamiltonian P u‖ ≤
      freeGraphConstant α (cutoff α) *
        (‖(u : Fock.Space)‖ + ‖dressingOperator α (cutoff α) (cutoff_pos α) P u‖) :=
  dressingOperator_graph_reverse_bound α (cutoff α) (cutoff_pos α) (cutoff_graph_small α) P u

end Froehlich.Fiber.Gross
