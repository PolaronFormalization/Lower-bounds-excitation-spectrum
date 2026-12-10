module

public import Mathlib.Analysis.Normed.Module.RCLike.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Injectivity from a norm bound

A positive lower bound on the squared norm of images of unit vectors suffices.
-/

@[expose] public section

set_option autoImplicit false

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedSpace ℂ E] [NormedSpace ℂ F]

/-- A squared-norm estimate on unit vectors extends by linear homogeneity. -/
theorem StrongCoupling.MinMax.sq_norm_lower_bound_of_unit (T : E →ₗ[ℂ] F) (c : ℝ)
    (h : ∀ u : E, ‖u‖ = 1 → c ≤ ‖T u‖ ^ 2) (u : E) :
    c * ‖u‖ ^ 2 ≤ ‖T u‖ ^ 2 := by
  by_cases hu : u = 0
  · simp [hu]
  let v : E := ((‖u‖ : ℂ)⁻¹) • u
  have hv : ‖v‖ = 1 := norm_smul_inv_norm hu
  have hu_rep : (‖u‖ : ℂ) • v = u := by
    change (‖u‖ : ℂ) • ((‖u‖ : ℂ)⁻¹ • u) = u
    rw [smul_smul,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)), one_smul]
  have hnorm : ‖T u‖ = ‖u‖ * ‖T v‖ := by
    calc
      ‖T u‖ = ‖T ((‖u‖ : ℂ) • v)‖ :=
        congrArg (fun w => ‖T w‖) hu_rep.symm
      _ = ‖u‖ * ‖T v‖ := by
        simp only [map_smul, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg u)]
  have hscaled := mul_le_mul_of_nonneg_right (h v hv) (sq_nonneg ‖u‖)
  rw [hnorm, mul_pow]
  nlinarith

/-- A positive squared-norm lower bound rules out a nonzero kernel vector. -/
theorem StrongCoupling.MinMax.injective_of_sq_norm_lower_bound (T : E →ₗ[ℂ] F)
    {c : ℝ} (hc : 0 < c) (h : ∀ u : E, c * ‖u‖ ^ 2 ≤ ‖T u‖ ^ 2) :
    Function.Injective T := by
  intro x y hxy
  have hzero := h (x - y)
  rw [map_sub, hxy, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hzero
  have hnorm : ‖x - y‖ = 0 := by
    by_contra hn
    have hp : 0 < c * ‖x - y‖ ^ 2 := mul_pos hc (sq_pos_of_ne_zero hn)
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- Uniform positive norm control on the unit sphere already gives injectivity. -/
theorem StrongCoupling.MinMax.injective_of_unit_sq_norm_lower_bound (T : E →ₗ[ℂ] F)
    {c : ℝ} (hc : 0 < c) (h : ∀ u : E, ‖u‖ = 1 → c ≤ ‖T u‖ ^ 2) :
    Function.Injective T :=
  StrongCoupling.MinMax.injective_of_sq_norm_lower_bound T hc
    (StrongCoupling.MinMax.sq_norm_lower_bound_of_unit T c h)
