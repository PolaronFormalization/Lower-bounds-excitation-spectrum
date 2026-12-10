module

public import Froehlich.Fiber.Gross.DressedGraph

/-!
# Small relative bounds for the dressed fiber interaction

The high-momentum graph correction tends uniformly to zero as the
dressing cutoff grows. The remaining low field has relative operator
bound zero; its finite remainder may depend on the cutoff. The scalar
energy only contributes to that remainder. Together these estimates give
an operator relative bound strictly below one at sufficiently large
dressing cutoff, uniformly in the total momentum.
-/

@[expose] public section

noncomputable section

open Filter
open scoped NNReal Topology

namespace Froehlich.Fiber.Gross

/-- An explicit uniform bound for the high-momentum graph correction. -/
def dressingGraphError (α : ℝ≥0) (K : ℝ) : ℝ :=
  6 * Real.sqrt (4 * Real.pi * (α : ℝ) / K) +
    Real.sqrt (Froehlich.Gross.convolutionError α K) +
      18 * (4 * Real.pi * (α : ℝ) / K)

theorem dressingGraphError_nonneg (α : ℝ≥0) {K : ℝ} (hK : 0 < K) :
    0 ≤ dressingGraphError α K := by
  unfold dressingGraphError
  positivity

theorem dressingCorrection_bound (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (P : Fock.Momentum) :
    ‖dressingCorrection α K hK P‖ ≤ dressingGraphError α K := by
  have hg (j : Fin 3) : ‖Froehlich.Gross.momentumCoefficient α K hK j‖ ≤
      Real.sqrt (4 * Real.pi * (α : ℝ) / K) := by
    calc
      _ ≤ ‖tailL2 α K hK‖ := Froehlich.Gross.momentumCoefficient_norm_le α K hK j
      _ = _ := by
        rw [← tailL2_norm_sq α K hK, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  have hm : (∑ j : Fin 3, ‖Froehlich.Gross.momentumCoefficient α K hK j‖) ≤
      3 * Real.sqrt (4 * Real.pi * (α : ℝ) / K) := by
    calc
      _ ≤ ∑ _j : Fin 3, Real.sqrt (4 * Real.pi * (α : ℝ) / K) :=
        Finset.sum_le_sum (fun j _ => hg j)
      _ = _ := by simp
  have hs : (∑ j : Fin 3, ‖Froehlich.Gross.momentumCoefficient α K hK j‖ ^ 2) ≤
      3 * (4 * Real.pi * (α : ℝ) / K) := by
    calc
      _ ≤ ∑ _j : Fin 3, 4 * Real.pi * (α : ℝ) / K :=
        Finset.sum_le_sum (fun j _ => Froehlich.Gross.momentumCoefficient_norm_sq_le α K hK j)
      _ = _ := by simp
  have h := dressingCorrection_norm_le α K hK P
  unfold dressingGraphError
  linarith

theorem dressingGraphError_tendsto (α : ℝ≥0) :
    Tendsto (dressingGraphError α) atTop (𝓝 0) := by
  change Tendsto (fun K : ℝ => 6 * Real.sqrt (4 * Real.pi * (α : ℝ) / K) +
    Real.sqrt (Froehlich.Gross.convolutionError α K) +
      18 * (4 * Real.pi * (α : ℝ) / K)) atTop (𝓝 0)
  have h := (tendsto_id : Tendsto (fun r : ℝ => r) atTop atTop).const_div_atTop
    (4 * Real.pi * (α : ℝ))
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp h
  have hc := Real.continuous_sqrt.continuousAt.tendsto.comp
    (Froehlich.Gross.convolutionError_tendsto α)
  simpa only [Function.comp_def, id_eq, Real.sqrt_zero, mul_zero, add_zero]
    using ((hs.const_mul 6).add hc).add (h.const_mul 18)

/-- Any prescribed positive graph-relative coefficient is reached at sufficiently large cutoff. -/
theorem eventually_dressingGraphError_lt (α : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℝ in atTop, 0 < K ∧ dressingGraphError α K < ε :=
  (eventually_gt_atTop 0).and ((dressingGraphError_tendsto α).eventually (gt_mem_nhds hε))

/-- The finite remainder in the relative operator bound. -/
def dressingRemainder (α : ℝ≥0) (K a : ℝ) : ℝ :=
  2 * ‖cutoffL2 α K‖ + (2 * ‖cutoffL2 α K‖) ^ 2 / a +
    dressingGraphError α K + |Froehlich.Gross.energyShift α K|

theorem dressingRemainder_nonneg (α : ℝ≥0) {K a : ℝ} (hK : 0 < K) (ha : 0 < a) :
    0 ≤ dressingRemainder α K a := by
  have h := dressingGraphError_nonneg α hK
  unfold dressingRemainder
  positivity

/-- A uniform relative operator bound for the actual dressed graph action. -/
theorem dressingRestriction_relative_bound (α : ℝ≥0) (K : ℝ) (hK : 0 < K)
    (P : Fock.Momentum) {a : ℝ} (ha : 0 < a) (u : (freeHamiltonian P).domain) :
    ‖dressingRestriction α K hK P u‖ ≤
      (a + dressingGraphError α K) * ‖freeHamiltonian P u‖ +
        dressingRemainder α K a * ‖(u : Fock.Space)‖ := by
  have hlow := fieldGraph_relative_bound P (cutoffL2 α K) ha u
  have hc := (dressingCorrection α K hK P).le_of_opNorm_le
    (dressingCorrection_bound α K hK P) (graphCoordinates P u)
  have hnorm : ‖graphCoordinates P u‖ ≤ ‖freeHamiltonian P u‖ + ‖(u : Fock.Space)‖ :=
    norm_add_le _ _
  have hc' := hc.trans (mul_le_mul_of_nonneg_left hnorm (dressingGraphError_nonneg α hK))
  have he : ‖(Froehlich.Gross.energyShift α K : ℂ) • graphEmbedding P (graphCoordinates P u)‖ =
      |Froehlich.Gross.energyShift α K| * ‖(u : Fock.Space)‖ := by
    rw [graphCoordinates_apply, graphEmbedding_right, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hsum := (norm_add_le
    (fieldGraph P (cutoffL2 α K) (graphCoordinates P u) +
      dressingCorrection α K hK P (graphCoordinates P u))
    ((Froehlich.Gross.energyShift α K : ℂ) • graphEmbedding P (graphCoordinates P u))).trans
      (add_le_add (norm_add_le _ _) (le_of_eq he))
  change ‖fieldGraph P (cutoffL2 α K) (graphCoordinates P u) +
    dressingCorrection α K hK P (graphCoordinates P u) +
    (Froehlich.Gross.energyShift α K : ℂ) • graphEmbedding P (graphCoordinates P u)‖ ≤ _
  unfold dressingRemainder
  nlinarith

end Froehlich.Fiber.Gross
