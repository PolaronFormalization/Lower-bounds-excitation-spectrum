module

public import Froehlich.Interaction.Basic

/-!
# Uniform ultraviolet tail estimate

The momentum form of the remaining ultraviolet tail is bounded by
`12 √(4π α/Λ) ‖u‖ ‖v‖` in the free energy norm. The bound is independent
of total momentum and tends to zero as the cutoff tends to infinity.
It therefore controls convergence of the actual cutoff interaction forms.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology NNReal

namespace Froehlich.Interaction

/-- A uniform error bound for the ultraviolet commutator tail. -/
def tailError (α : ℝ≥0) (Λ : ℝ) : ℝ :=
  12 * Real.sqrt (4 * Real.pi * (α : ℝ) / Λ)

theorem tailError_nonneg (α : ℝ≥0) (Λ : ℝ) : 0 ≤ tailError α Λ := by
  unfold tailError
  positivity

/-- Increasing a positive cutoff decreases the ultraviolet error estimate. -/
theorem tailError_antitone (α : ℝ≥0) {R Λ : ℝ} (hR : 0 < R) (hRΛ : R ≤ Λ) :
    tailError α Λ ≤ tailError α R := by
  unfold tailError
  apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num : (0 : ℝ) ≤ 12)
  exact div_le_div_of_nonneg_left (by positivity) hR hRΛ

theorem tailError_tendsto (α : ℝ≥0) : Tendsto (tailError α) atTop (𝓝 0) := by
  change Tendsto (fun Λ : ℝ => 12 * Real.sqrt (4 * Real.pi * (α : ℝ) / Λ)) atTop (𝓝 0)
  have h := (tendsto_id : Tendsto (fun r : ℝ => r) atTop atTop).const_div_atTop
    (4 * Real.pi * (α : ℝ))
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp h
  simpa using hs.const_mul 12

variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
variable (d : Fock.KineticEnergy Q (Fin 3))

theorem tail_diagonal_bound (α : ℝ≥0) (Λ : ℝ) (hΛ : 0 < Λ) (u : Q) :
    ‖d.momentumForm (tailVector α Λ hΛ) u u‖ ≤ tailError α Λ * ‖u‖ ^ 2 := by
  have hs : (∑ j : Fin 3, ‖tailVector α Λ hΛ j‖) ≤ 3 * ‖tailL2 α Λ hΛ‖ := by
    calc
      _ ≤ ∑ _j : Fin 3, ‖tailL2 α Λ hΛ‖ :=
        Finset.sum_le_sum (fun j _ => tailVector_norm_le α Λ hΛ j)
      _ = _ := by simp
  have hn : ‖tailL2 α Λ hΛ‖ = Real.sqrt (4 * Real.pi * (α : ℝ) / Λ) := by
    rw [← tailL2_norm_sq α Λ hΛ, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  calc
    _ ≤ 4 * (∑ j, ‖tailVector α Λ hΛ j‖) * ‖u‖ ^ 2 :=
      d.momentumForm_diagonal_bound _ u
    _ ≤ 4 * (3 * ‖tailL2 α Λ hΛ‖) * ‖u‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 4)) (sq_nonneg _)
    _ = _ := by rw [hn]; unfold tailError; ring

/-- The ultraviolet error is small in the full bounded-form norm. -/
theorem tail_mixed_bound (α : ℝ≥0) (Λ : ℝ) (hΛ : 0 < Λ) (u v : Q) :
    ‖d.momentumForm (tailVector α Λ hΛ) u v‖ ≤
      tailError α Λ * ‖u‖ * ‖v‖ :=
  MathPhys.Form.norm_le_of_diagonal_bound _ (d.momentumForm_hermitian _)
    (tailError_nonneg α Λ) (tail_diagonal_bound d α Λ hΛ) u v

end Froehlich.Interaction
