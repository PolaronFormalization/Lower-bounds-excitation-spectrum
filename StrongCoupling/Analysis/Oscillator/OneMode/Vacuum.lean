module

public import StrongCoupling.Analysis.Oscillator.OneMode.Dilation

/-!
# Vacuum overlaps under squeezing

For a contraction of the argument the Gaussian increases pointwise. The Jacobian
prefactor therefore bounds the overlap from below. This gives a summable error
for every nonnegative summable sequence of couplings below one.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory MathPhys.L2

namespace StrongCoupling.Oscillator
noncomputable section

private theorem ground_overlap (t : ℝ) (ht : 0 < t) (ht₁ : t ≤ 1) :
    ∃ r : ℝ, inner ℂ (hermiteL2 0) (spatialDilation t ht (hermiteL2 0)) = (r : ℂ) ∧
      t ≤ r ∧ r ≤ 1 := by
  let a := dilationAmplitude ℝ t⁻¹
  have ha : 0 < a := Real.rpow_pos_of_pos (inv_pos.mpr ht) _
  have hasq : a ^ 2 = t := by
    have h := dilationAmplitude_sq (V := ℝ) t⁻¹ (inv_pos.mpr ht)
    rw [Module.finrank_self, pow_one, ← div_eq_mul_inv, div_eq_iff ht.ne', one_mul] at h
    exact h
  have hat : t ≤ a := by nlinarith
  let f := hermiteFunction 0
  let g := schwartzDilation t⁻¹ (inv_pos.mpr ht) (complexHermiteFunction 0)
  have hg (x : ℝ) : g x = ((a * f (t * x) : ℝ) : ℂ) := by
    simp only [g, schwartzDilation_apply, inv_inv, smul_eq_mul, complexHermiteFunction_apply,
      Complex.ofReal_mul, f, a]
  let r := ∫ x : ℝ, a * f (t * x) * f x
  have he : inner ℂ (hermiteL2 0) (spatialDilation t ht (hermiteL2 0)) = (r : ℂ) := by
    rw [hermiteL2, spatialDilation, dilation_symm_apply, dilation_schwartz,
      SchwartzMap.inner_toL2_toL2_eq (complexHermiteFunction 0) g volume]
    change (∫ x : ℝ, inner ℂ (complexHermiteFunction 0 x) (g x)) = _
    simp only [RCLike.inner_apply', complexHermiteFunction_apply, Complex.conj_ofReal,
      hg, ← Complex.ofReal_mul]
    simpa only [f, r, mul_comm] using
      integral_complex_ofReal (μ := volume) (f := fun x : ℝ => a * f (t * x) * f x)
  refine ⟨r, he, ?_, ?_⟩
  · have hnorm : (∫ x : ℝ, f x * f x) = 1 := integralPairing_hermiteFunction_zero
    have hi : Integrable (fun x : ℝ => a * f (t * x) * f x) := by
      have h := ((g.memLp 2 volume).integrable_mul ((complexHermiteFunction 0).memLp 2 volume)).re
      change Integrable (fun x => (g x * complexHermiteFunction 0 x).re) at h
      simpa only [hg, complexHermiteFunction_apply, ← Complex.ofReal_mul, Complex.ofReal_re, f] using h
    calc
      t = ∫ x : ℝ, t * (f x * f x) := by rw [integral_const_mul, hnorm, mul_one]
      _ ≤ r := by
        refine integral_mono (((f.memLp 2 volume).integrable_mul (f.memLp 2 volume)).const_mul t) hi ?_
        intro x
        have hf (z : ℝ) : 0 ≤ f z := by
          simp only [f, hermiteFunction_zero, smul_apply, smul_eq_mul, gaussian_apply]
          positivity
        have hfx : f x ≤ f (t * x) := by
          simp only [f, hermiteFunction_zero, smul_apply, smul_eq_mul, gaussian_apply]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [Real.exp_le_exp, mul_pow]
          nlinarith [mul_le_mul_of_nonneg_right (show t ^ 2 ≤ 1 by nlinarith) (sq_nonneg x)]
        change t * (f x * f x) ≤ _
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hat hfx (hf _) ha.le) (hf _)
  · have hnorm : ‖hermiteL2 0‖ = 1 := orthonormal_hermiteL2.norm_eq_one _
    have hb := norm_inner_le_norm (𝕜 := ℂ) (hermiteL2 0) (spatialDilation t ht (hermiteL2 0))
    rw [he, Complex.norm_real, Real.norm_eq_abs, LinearIsometryEquiv.norm_map, hnorm, one_mul] at hb
    exact (le_abs_self _).trans hb

/-- The vacuum coefficient is real and belongs to the interval [1 - κ, 1]. -/
theorem oneModeDilation_vacuum (κ : ℝ) (h₀ : 0 ≤ κ) (hκ : κ < 1) :
    ∃ r : ℝ, oneModeDilationUnitary κ hκ (lp.single 2 0 (1 : ℂ)) 0 = (r : ℂ) ∧
      1 - κ ≤ r ∧ r ≤ 1 := by
  have hs : 0 < 1 - κ := sub_pos.mpr hκ
  have ht : 0 < Real.sqrt (1 - κ) := Real.sqrt_pos.mpr hs
  have hle : Real.sqrt (1 - κ) ≤ 1 := by nlinarith [Real.sq_sqrt hs.le]
  have ht₁ : Real.sqrt (Real.sqrt (1 - κ)) ≤ 1 := by nlinarith [Real.sq_sqrt ht.le]
  obtain ⟨r, he, hr, hr'⟩ := ground_overlap _ (Real.sqrt_pos.mpr ht) ht₁
  refine ⟨r, ?_, ?_, hr'⟩
  · change hermiteHilbertBasis.repr (spatialDilation _ (Real.sqrt_pos.mpr ht)
      (hermiteHilbertBasis.repr.symm (lp.single 2 0 (1 : ℂ)))) 0 = _
    rw [HilbertBasis.repr_symm_single, HilbertBasis.repr_apply_apply, hermiteHilbertBasis_apply]
    exact he
  · have h₁ : 1 - κ ≤ Real.sqrt (1 - κ) := by nlinarith [Real.sq_sqrt hs.le]
    exact h₁.trans (le_trans (by nlinarith [Real.sq_sqrt ht.le, Real.sqrt_nonneg (Real.sqrt (1 - κ))]) hr)

/-- A linear estimate for the deviation of the squeezed vacuum coefficient from one. -/
theorem oneModeDilation_vacuum_bound (κ : ℝ) (h₀ : 0 ≤ κ) (hκ : κ < 1) :
    ‖1 - oneModeDilationUnitary κ hκ (lp.single 2 0 (1 : ℂ)) 0‖ ≤ κ := by
  obtain ⟨r, he, hl, hu⟩ := oneModeDilation_vacuum κ h₀ hκ
  rw [he, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hu)]
  linarith

/-- The inverse dilation has the same vacuum estimate. -/
theorem oneModeInverseDilation_vacuum_bound (κ : ℝ) (h₀ : 0 ≤ κ) (hκ : κ < 1) :
    ‖1 - (oneModeDilationUnitary κ hκ).symm (lp.single 2 0 (1 : ℂ)) 0‖ ≤ κ := by
  let e : OneModeCoordinates := lp.single 2 0 (1 : ℂ)
  let U := oneModeDilationUnitary κ hκ
  have hc (x : OneModeCoordinates) : inner ℂ e x = x 0 := by
    simp [e, lp.inner_single_left]
  have he : (U.symm e) 0 = star (U e 0) := by
    rw [← hc, ← U.inner_map_map, U.apply_symm_apply, ← hc (U e)]
    exact (inner_conj_symm _ _).symm
  change ‖1 - U.symm e 0‖ ≤ κ
  rw [he, ← star_one ℂ, ← star_sub, norm_star]
  exact oneModeDilation_vacuum_bound κ h₀ hκ

end
end StrongCoupling.Oscillator
