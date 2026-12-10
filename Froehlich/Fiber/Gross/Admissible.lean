module

public import Froehlich.Fiber.Gross.DressedOperator

/-!
# A fixed sufficiently large Gross cutoff

Both the relative form bound and the relative operator bound follow from
the same vanishing tail estimate. We choose one admissible cutoff for each
coupling, so the main domain results need no technical smallness arguments.
The choice fixes only the auxiliary dressing; it does not change the
Hamiltonian. Explicit bounds for any admissible cutoff remain available.
-/

@[expose] public section

noncomputable section

open Filter
open scoped NNReal

namespace Froehlich.Fiber.Gross

theorem dressingSize_le_graphError (α : ℝ≥0) (K : ℝ) (hK : 0 < K) :
    Fock.KineticEnergy.dressingSize (Froehlich.Gross.momentumCoefficient α K hK) ≤
      2 * dressingGraphError α K := by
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
  have hd : 0 ≤ 4 * Real.pi * (α : ℝ) / K := by positivity
  unfold Fock.KineticEnergy.dressingSize dressingGraphError
  nlinarith [Real.sqrt_nonneg (Froehlich.Gross.convolutionError α K)]

/-- All sufficiently large cutoffs satisfy both form and graph requirements. -/
theorem eventually_admissible (α : ℝ≥0) :
    ∀ᶠ K : ℝ in atTop, ∃ hK : 0 < K, dressingGraphError α K < 1 / 2 ∧
      Fock.KineticEnergy.dressingSize (Froehlich.Gross.momentumCoefficient α K hK) ≤ 1 / 4 := by
  filter_upwards [eventually_dressingGraphError_lt α (by norm_num : (0 : ℝ) < 1 / 8)] with K hK
  refine ⟨hK.1, by linarith [hK.2], ?_⟩
  have h := dressingSize_le_graphError α K hK.1
  linarith [hK.2]

theorem exists_small_cutoff (α : ℝ≥0) :
    ∃ K : ℝ, 0 < K ∧ dressingGraphError α K < 1 / 8 :=
  (eventually_dressingGraphError_lt α (by norm_num : (0 : ℝ) < 1 / 8)).exists

/-- A fixed admissible auxiliary dressing cutoff for the given coupling. -/
def cutoff (α : ℝ≥0) : ℝ := Classical.choose (exists_small_cutoff α)

theorem cutoff_pos (α : ℝ≥0) : 0 < cutoff α := (Classical.choose_spec (exists_small_cutoff α)).1

theorem cutoff_error (α : ℝ≥0) : dressingGraphError α (cutoff α) < 1 / 8 :=
  (Classical.choose_spec (exists_small_cutoff α)).2

theorem cutoff_graph_small (α : ℝ≥0) : dressingGraphError α (cutoff α) < 1 / 2 := by
  linarith [cutoff_error α]

theorem cutoff_form_small (α : ℝ≥0) :
    Fock.KineticEnergy.dressingSize
      (Froehlich.Gross.momentumCoefficient α (cutoff α) (cutoff_pos α)) ≤ 1 / 4 := by
  have h := dressingSize_le_graphError α (cutoff α) (cutoff_pos α)
  linarith [cutoff_error α]

end Froehlich.Fiber.Gross
