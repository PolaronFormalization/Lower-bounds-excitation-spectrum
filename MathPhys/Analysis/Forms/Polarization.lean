module

public import MathPhys.Analysis.Forms.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Polarization bounds

For a Hermitian sesquilinear form, a bound on the diagonal determines a
bound on mixed values with the same constant. Polarization and a phase
rotation first give the estimate on unit vectors; rescaling gives the
full estimate. No continuity of the algebraic form is assumed.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace MathPhys.Form

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A diagonal bound controls the real part of each mixed value. -/
theorem re_le_of_diagonal_bound (b : Form E)
    (hs : b.IsHermitian) {C : ℝ}
    (hd : ∀ u, ‖b u u‖ ≤ C * ‖u‖ ^ 2) (u v : E) :
    (b u v).re ≤ C / 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have hsym : (b v u).re = (b u v).re := by rw [hs v u]; rfl
  have hpol : 4 * (b u v).re = (b (u+v) (u+v)).re - (b (u-v) (u-v)).re := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      Complex.add_re, Complex.sub_re]
    linarith
  have hplus := (Complex.re_le_norm (b (u+v) (u+v))).trans (hd (u+v))
  have hminus : -(b (u-v) (u-v)).re ≤ C * ‖u-v‖ ^ 2 :=
    ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans (hd (u-v))
  have hpara := congrArg (fun t : ℝ => C*t) (parallelogram_law_with_norm ℂ u v)
  nlinarith

private theorem norm_le_of_unit (b : Form E)
    (hs : b.IsHermitian) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ u, ‖b u u‖ ≤ C * ‖u‖ ^ 2) (u v : E)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ‖b u v‖ ≤ C := by
  by_cases hz : b u v = 0
  · simpa only [hz, norm_zero] using hC
  let z := b u v
  let c : ℂ := star z / (‖z‖ : ℂ)
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hcn : ‖c‖ = 1 := by simp [c, hn]
  have hrot : b u (c • v) = (‖z‖ : ℂ) := by
    rw [map_smul]
    change (star z / (‖z‖ : ℂ)) * z = (‖z‖ : ℂ)
    rw [div_mul_eq_mul_div, div_eq_iff (Complex.ofReal_ne_zero.mpr hn)]
    simpa only [sq, Complex.star_def] using Complex.conj_mul' z
  have hcunit : ‖c • v‖ = 1 := by rw [norm_smul, hcn, hv, one_mul]
  have h := re_le_of_diagonal_bound b hs hd u (c • v)
  rw [hrot, Complex.ofReal_re, hu, hcunit] at h
  change ‖z‖ ≤ C
  linarith

/-- A Hermitian diagonal bound yields the corresponding product norm bound. -/
theorem norm_le_of_diagonal_bound (b : Form E)
    (hs : b.IsHermitian) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ u, ‖b u u‖ ≤ C * ‖u‖ ^ 2) (u v : E) :
    ‖b u v‖ ≤ C * ‖u‖ * ‖v‖ := by
  by_cases hu : u = 0
  · simp [hu]
  by_cases hv : v = 0
  · simp [hv]
  have hun : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let un := (‖u‖⁻¹ : ℂ) • u
  let vn := (‖v‖⁻¹ : ℂ) • v
  have hnu : ‖un‖ = 1 := by simp [un, norm_smul, hun]
  have hnv : ‖vn‖ = 1 := by simp [vn, norm_smul, hvn]
  have hunit := norm_le_of_unit b hs hC hd un vn hnu hnv
  have hscale : b un vn = ((‖u‖⁻¹ : ℂ) * (‖v‖⁻¹ : ℂ)) * b u v := by
    simp only [un, vn, map_smulₛₗ, LinearMap.smul_apply,
      map_inv₀, smul_eq_mul, RingHom.id_apply, Complex.conj_ofReal]
    ring
  have hnscale : ‖b u v‖ = ‖u‖ * ‖v‖ * ‖b un vn‖ := by
    rw [hscale, norm_mul, norm_mul]
    simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    field_simp
  rw [hnscale]
  nlinarith [mul_le_mul_of_nonneg_left hunit (mul_nonneg (norm_nonneg u) (norm_nonneg v))]

/-- A Hermitian form is determined by its real diagonal. -/
theorem eq_of_diagonal (q r : Form E) (hq : q.IsHermitian) (hr : r.IsHermitian)
    (h : ∀ u, q.diagonal u = r.diagonal u) : q = r := by
  have hd (u : E) : q u u = r u u := by
    apply Complex.ext
    · exact h u
    · have hq' := congrArg Complex.im (hq u u)
      have hr' := congrArg Complex.im (hr u u)
      change (q u u).im = -(q u u).im at hq'
      change (r u u).im = -(r u u).im at hr'
      linarith
  ext u v
  have hb (w : E) : ‖(q - r) w w‖ ≤ (0 : ℝ) * ‖w‖ ^ 2 := by
    change ‖q w w - r w w‖ ≤ _
    simp only [hd, sub_self, norm_zero, zero_mul, le_refl]
  have hm := norm_le_of_diagonal_bound (q - r) (hq.sub hr) le_rfl hb u v
  change ‖q u v - r u v‖ ≤ _ at hm
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using hm

end MathPhys.Form
