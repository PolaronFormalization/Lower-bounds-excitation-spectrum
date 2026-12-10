module

public import MathPhys.Analysis.Operators.RangeCriterion
public import Mathlib.Tactic.Linarith

/-!
# Lower bounds for nonreal shifts

Symmetry makes diagonal pairings real. Cauchy–Schwarz then bounds
`A - z` below by the absolute imaginary part of `z`, including the exact
operator domain. For a purely imaginary shift its squared norm splits
into `‖A u‖² + t² ‖u‖²`. These estimates control nonreal resolvents and
operator perturbations without any spectral calculus.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem symmetric_diagonal_im (A : H →ₗ.[ℂ] H) (hA : A.IsFormalAdjoint A)
    (u : A.domain) : (⟪(u : H), A u⟫_ℂ).im = 0 := by
  have h := congrArg Complex.im ((inner_conj_symm (A u) (u : H)).trans (hA u u))
  simp only [Complex.conj_im] at h
  linarith

theorem shift_inner_im (A : H →ₗ.[ℂ] H) (hA : A.IsFormalAdjoint A)
    (z : ℂ) (u : A.domain) :
    (⟪(u : H), A.shift z u⟫_ℂ).im = -z.im * ‖(u : H)‖ ^ 2 := by
  rw [shift_apply, inner_sub_right, inner_smul_right, Complex.sub_im, A.symmetric_diagonal_im hA u]
  have hi : (⟪(u : H), (u : H)⟫_ℂ).im = 0 := by
    change RCLike.im ⟪(u : H), (u : H)⟫_ℂ = 0
    exact inner_self_im _
  have hr : (⟪(u : H), (u : H)⟫_ℂ).re = ‖(u : H)‖ ^ 2 := by
    change RCLike.re ⟪(u : H), (u : H)⟫_ℂ = ‖(u : H)‖ ^ 2
    exact inner_self_eq_norm_sq _
  rw [Complex.mul_im, hi, hr]
  ring

theorem shift_norm_lower (A : H →ₗ.[ℂ] H) (hA : A.IsFormalAdjoint A)
    (z : ℂ) (u : A.domain) : |z.im| * ‖(u : H)‖ ≤ ‖A.shift z u‖ := by
  have h := (Complex.abs_im_le_norm ⟪(u : H), A.shift z u⟫_ℂ).trans
    (norm_inner_le_norm (𝕜 := ℂ) (u : H) (A.shift z u))
  rw [A.shift_inner_im hA z u] at h
  simp only [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ‖(u : H)‖)] at h
  by_cases hn : ‖(u : H)‖ = 0
  · simpa only [hn, mul_zero] using norm_nonneg (A.shift z u)
  · have hp := lt_of_le_of_ne (norm_nonneg (u : H)) (Ne.symm hn)
    nlinarith

theorem shift_inverse_bound (A : H →ₗ.[ℂ] H) (hA : A.IsFormalAdjoint A)
    (z : ℂ) (hz : z.im ≠ 0) (u : A.domain) :
    ‖(u : H)‖ ≤ |z.im|⁻¹ * ‖A.shift z u‖ := by
  have h : ‖(u : H)‖ ≤ ‖A.shift z u‖ / |z.im| := (le_div_iff₀ (abs_pos.mpr hz)).mpr
    (by simpa only [mul_comm] using A.shift_norm_lower hA z u)
  simpa only [div_eq_mul_inv, mul_comm] using h

theorem shift_ker_eq_bot (A : H →ₗ.[ℂ] H) (hA : A.IsFormalAdjoint A)
    (z : ℂ) (hz : z.im ≠ 0) : (A.shift z).ker = ⊥ := by
  apply (A.shift z).ker_eq_bot'.mpr
  intro u hu
  have h := A.shift_inverse_bound hA z hz u
  rw [hu, norm_zero, mul_zero] at h
  apply Subtype.ext
  exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))

/-- Purely imaginary shifts separate the action and ambient norms exactly. -/
theorem imaginary_shift_norm_sq (A : H →ₗ.[ℂ] H) (hA : A.IsFormalAdjoint A)
    (t : ℝ) (u : A.domain) :
    ‖A.shift ((t : ℂ) * Complex.I) u‖ ^ 2 = ‖A u‖ ^ 2 + t ^ 2 * ‖(u : H)‖ ^ 2 := by
  have hi : (⟪A u, (u : H)⟫_ℂ).im = 0 :=
    (congrArg Complex.im (hA u u)).trans (A.symmetric_diagonal_im hA u)
  have hc : RCLike.re ⟪A u, ((t : ℂ) * Complex.I) • (u : H)⟫_ℂ = 0 := by
    rw [inner_smul_right]
    change (((t : ℂ) * Complex.I) * ⟪A u, (u : H)⟫_ℂ).re = 0
    rw [Complex.mul_re]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_zero, sub_zero, zero_mul, hi]
  rw [shift_apply, norm_sub_sq (𝕜 := ℂ), hc]
  simp only [norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, mul_zero, sub_zero]

end LinearPMap
