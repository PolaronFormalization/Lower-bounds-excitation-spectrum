module

public import MathPhys.Analysis.Forms.UniformLimit

/-!
# Constructing a form limit from tail estimates

A uniformly diagonally bounded Hermitian family is Cauchy if each member
beyond a fixed radius differs from a comparison form by a decreasing
error tending to zero. The comparison form supplies only estimates;
the limit itself is constructed from the cutoff family by completeness.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace MathPhys.FormApproximation

variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]

/-- A common Cauchy error, including radii below the range of the tail estimate. -/
def tailCauchyError (B R₀ : ℝ) (e : ℝ → ℝ) (R : ℝ) : ℝ :=
  if R < R₀ then 2 * B else 2 * e R

theorem tailCauchyError_nonneg (B R₀ : ℝ) (e : ℝ → ℝ)
    (hB : 0 ≤ B) (he : ∀ R, 0 ≤ e R) (R : ℝ) :
    0 ≤ tailCauchyError B R₀ e R := by
  unfold tailCauchyError
  split
  · exact mul_nonneg (by norm_num) hB
  · exact mul_nonneg (by norm_num) (he R)

theorem tailCauchyError_tendsto (B R₀ : ℝ) (e : ℝ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (tailCauchyError B R₀ e) atTop (𝓝 0) := by
  have h : (fun R : ℝ => 2 * e R) =ᶠ[atTop] tailCauchyError B R₀ e := by
    filter_upwards [eventually_ge_atTop R₀] with R hR
    simp only [tailCauchyError, not_lt.mpr hR, ↓reduceIte]
  simpa only [mul_zero] using (he.const_mul 2).congr' h

/-- Construct the approximation data from uniform diagonal and tail bounds. -/
def ofTail (b : ℝ → Form Q) (hHerm : ∀ Λ, (b Λ).IsHermitian)
    (B R₀ : ℝ) (hB : 0 ≤ B) (hDiag : ∀ Λ u, ‖b Λ u u‖ ≤ B * ‖u‖ ^ 2)
    (e : ℝ → ℝ) (he : ∀ R, 0 ≤ e R) (he₀ : Tendsto e atTop (𝓝 0))
    (hAnti : ∀ R Λ, R₀ ≤ R → R ≤ Λ → e Λ ≤ e R)
    (c : Form Q) (hTail : ∀ Λ, R₀ ≤ Λ → ∀ u,
      ‖b Λ u u - c u u‖ ≤ e Λ * ‖u‖ ^ 2) : FormApproximation ℝ Q where
  form := b
  hermitian := hHerm
  bound := B
  bound_nonnegative := hB
  diagonal_bound := hDiag
  error := tailCauchyError B R₀ e
  error_nonnegative := tailCauchyError_nonneg B R₀ e hB he
  error_tendsto := tailCauchyError_tendsto B R₀ e he₀
  difference_bound R i j hi hj u := by
    change ‖b i u u - b j u u‖ ≤ _
    by_cases hR : R < R₀
    · rw [tailCauchyError, ite_eq_left hR]
      exact (norm_sub_le _ _).trans
        ((add_le_add (hDiag i u) (hDiag j u)).trans_eq (by ring))
    · have hR' : R₀ ≤ R := le_of_not_gt hR
      have hb (Λ : ℝ) (hΛ : R ≤ Λ) :
          ‖b Λ u u - c u u‖ ≤ e R * ‖u‖ ^ 2 :=
        (hTail Λ (hR'.trans hΛ) u).trans
          (mul_le_mul_of_nonneg_right (hAnti R Λ hR' hΛ) (sq_nonneg _))
      rw [tailCauchyError, ite_eq_right hR]
      calc
        _ = ‖(b i u u - c u u) - (b j u u - c u u)‖ := by congr 1; ring
        _ ≤ ‖b i u u - c u u‖ + ‖b j u u - c u u‖ := norm_sub_le _ _
        _ ≤ _ := (add_le_add (hb i hi) (hb j hj)).trans_eq (by ring)

end MathPhys.FormApproximation
