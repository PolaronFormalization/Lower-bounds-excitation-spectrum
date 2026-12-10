module

public import StrongCoupling.Analysis.Riesz.Interpolation
public import StrongCoupling.Classical.Functional.Scaling

/-!
# Coercivity and fixed-mass estimates

Hölder interpolation controls the density in L^(6/5). Independently, the
Coulomb potential estimate at unit mass and gradient norm one half gives
a linear bound on attraction by scaling. Completing the square then gives
a uniform lower energy bound at each mass.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz
open scoped ENNReal NNReal

namespace StrongCoupling.Pekar

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma sixFifths_ofReal : ENNReal.ofReal (6 / 5 : ℝ) = (6 / 5 : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

theorem memLp_electronDensity_sixFifths (u : WeakSpace 1) :
    MemLp (electronDensity u) (6 / 5) volume :=
  memLp_sixFifths_of_one_three (memLp_electronDensity_one u) (memLp_electronDensity_three u)

private local instance : ENNReal.HolderTriple
    (ENNReal.ofReal (4 / 3 : ℝ)) (ENNReal.ofReal (12 : ℝ))
    (ENNReal.ofReal (6 / 5 : ℝ)) := ⟨by
  rw [← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4 / 3),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 12),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 6 / 5),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  norm_num⟩

/-- Hölder interpolation for the squared density norm.
The factors are |u|^(3/2) in L^(4/3) and |u|^(1/2) in L^12. -/
theorem norm_electronDensity_sq_le (u : WeakSpace 1) :
    (eLpNorm (electronDensity u) (6 / 5) volume).toReal ^ 2 ≤
      ‖u.val (MultiIndex.zero 1)‖ ^ 3 * ‖toLpSix u‖ := by
  let f := u.val (MultiIndex.zero 1)
  have hf := Lp.aestronglyMeasurable f
  have hh := eLpNorm_smul_le_mul_eLpNorm_of_pos
    (μ := (volume : Measure ℝ³))
    (p := ENNReal.ofReal (4 / 3 : ℝ)) (q := ENNReal.ofReal (12 : ℝ))
    (r := ENNReal.ofReal (6 / 5 : ℝ))
    (φ := fun x => ‖f x‖ ^ (3 / 2 : ℝ))
    (f := fun x => ‖f x‖ ^ (1 / 2 : ℝ)) (by positivity)
  have hfun : (fun x => (‖f x‖ ^ (3 / 2 : ℝ)) • (‖f x‖ ^ (1 / 2 : ℝ))) =
      electronDensity u := by
    funext x
    change ‖f x‖ ^ (3 / 2 : ℝ) * ‖f x‖ ^ (1 / 2 : ℝ) = ‖f x‖ ^ (2 : ℕ)
    rw [← Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by norm_num)]
    norm_num
  simp only [Pi.smul_def'] at hh
  rw [hfun, sixFifths_ofReal, eLpNorm_norm_rpow _ hf (by norm_num),
    eLpNorm_norm_rpow _ hf (by norm_num)] at hh
  have hp : ENNReal.ofReal (4 / 3 : ℝ) * ENNReal.ofReal (3 / 2 : ℝ) = 2 := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hq : ENNReal.ofReal (12 : ℝ) * ENNReal.ofReal (1 / 2 : ℝ) = 6 := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [hp, hq] at hh
  have ht : eLpNorm f 2 volume ^ (3 / 2 : ℝ) *
      eLpNorm f 6 volume ^ (1 / 2 : ℝ) ≠ ⊤ := by
    exact ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (Lp.memLp f).eLpNorm_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (memLp_six u).eLpNorm_ne_top)
  have hr := ENNReal.toReal_mono ht hh
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ← Lp.norm_def f] at hr
  have hsix : (eLpNorm f 6 volume).toReal = ‖toLpSix u‖ := by
    rw [toLpSix, Lp.norm_toLp]
  rw [hsix] at hr
  have hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg hr 2
  rw [mul_pow, ← Real.rpow_mul_natCast (norm_nonneg f),
    ← Real.rpow_mul_natCast (norm_nonneg (toLpSix u))] at hsq
  norm_num at hsq
  exact hsq

/-- The third moment of the density agrees with the sixth power of the L⁶ norm. -/
theorem integral_electronDensity_cube (u : WeakSpace 1) :
    (∫ x, electronDensity u x ^ 3) = ‖toLpSix u‖ ^ 6 := by
  let f := u.val (MultiIndex.zero 1)
  have h : 0 ≤ ∫ x, ‖f x‖ ^ 6 := integral_nonneg fun x => by positivity
  have hρ : (fun x => electronDensity u x ^ 3) = fun x => ‖f x‖ ^ 6 := by
    funext x
    exact (pow_mul ‖f x‖ 2 3).symm
  rw [hρ, toLpSix, Lp.norm_toLp,
    (memLp_six u).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    show (6 : ℝ≥0∞).toReal = ((6 : ℕ) : ℝ) by norm_num]
  simp only [Real.rpow_natCast]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg h _)]
  exact (Real.rpow_inv_natCast_pow h (by norm_num : (6 : ℕ) ≠ 0)).symm

/-- A uniform estimate after fixing the mass and bounding the gradient. -/
private theorem attraction_le_two (u : WeakSpace 1)
    (hm : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1) (hg : gradientNorm u ≤ 1 / 2) :
    ‖optimalField u‖ ^ 2 ≤ 2 := by
  have hs : ‖toLpSix u‖ ≤ 2 / Real.sqrt 3 := by
    apply (toLpSix_norm_le u).trans
    exact (mul_le_mul_of_nonneg_left hg (by positivity : (0 : ℝ) ≤ 4 / Real.sqrt 3)).trans_eq
      (by ring)
  have h6 : ‖toLpSix u‖ ^ 6 ≤ 3 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) hs 6).trans
    rw [div_pow, show (6 : ℕ) = 2 * 3 by norm_num, pow_mul (Real.sqrt 3),
      Real.sq_sqrt (by norm_num)]
    norm_num
  have h := coulombPairing_le (measurable_electronDensity u) (electronDensity_nonneg u)
    (memLp_electronDensity_one u) (memLp_electronDensity_three u)
  rw [integral_electronDensity, hm, integral_electronDensity_cube, one_mul, mul_one] at h
  rw [norm_optimalField_sq, one_div, inv_mul_le_iff₀ (by positivity)]
  linarith [Real.two_le_pi]

/-- Adjusting the length scale reduces the estimate to gradient norm one half. -/
theorem attraction_le_four_mul_gradientNorm (u : WeakSpace 1)
    (hm : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1) :
    ‖optimalField u‖ ^ 2 ≤ 4 * gradientNorm u := by
  have hu : u ≠ 0 := fun hz => by simp [hz] at hm
  have hg := gradientNorm_pos u hu
  let a := 2 * gradientNorm u
  have ha : 0 < a := by unfold a; positivity
  have hmass : ‖(dilate a ha u).val (MultiIndex.zero 1)‖ ^ 2 = 1 := by
    rw [dilate_mass, hm]
  have hgrad : gradientNorm (dilate a ha u) = 1 / 2 := by
    rw [gradientNorm_dilate a ha, inv_mul_eq_div]
    unfold a
    field_simp
  have h := attraction_le_two _ hmass hgrad.le
  rw [norm_optimalField_dilate_sq, inv_mul_le_iff₀ ha] at h
  exact h.trans_eq (by unfold a; ring)

/-- A mass and gradient estimate with constant four. -/
theorem norm_optimalField_sq_le_four (u : WeakSpace 1) :
    ‖optimalField u‖ ^ 2 ≤ 4 * ‖u.val (MultiIndex.zero 1)‖ ^ 3 * gradientNorm u := by
  let r := ‖u.val (MultiIndex.zero 1)‖
  by_cases hu : u = 0
  · subst u
    have h := norm_optimalField_real_smul_sq 0 0
    simp at h
    simp [h]
  have hr : 0 < r :=
    norm_pos_iff.mpr fun hz => hu (weakSpace_zero_of_zeroth_zero u hz)
  have hm : ‖(r⁻¹ • u).val (MultiIndex.zero 1)‖ ^ 2 = 1 := by
    change ‖r⁻¹ • u.val (MultiIndex.zero 1)‖ ^ 2 = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact congrArg (fun s : ℝ => s ^ 2) (inv_mul_cancel₀ hr.ne') |>.trans (one_pow 2)
  have hb := attraction_le_four_mul_gradientNorm _ hm
  rw [norm_optimalField_real_smul_sq, gradientNorm_real_smul, abs_of_pos (inv_pos.mpr hr),
    inv_pow, inv_mul_le_iff₀ (pow_pos hr 4)] at hb
  apply hb.trans_eq
  change r ^ 4 * (4 * (r⁻¹ * gradientNorm u)) = 4 * r ^ 3 * gradientNorm u
  field_simp

/-- The conventional Sobolev constant cubed is convenient for subsequent estimates. -/
def coercivityConstant : ℝ := (4 / Real.sqrt 3) ^ 3

lemma coercivityConstant_pos : 0 < coercivityConstant := by
  unfold coercivityConstant
  positivity

theorem norm_optimalField_sq_le (u : WeakSpace 1) :
    ‖optimalField u‖ ^ 2 ≤ coercivityConstant *
      ‖u.val (MultiIndex.zero 1)‖ ^ 3 * gradientNorm u := by
  have hs : 2 ≤ 4 / Real.sqrt 3 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hC : 4 ≤ coercivityConstant :=
    le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ 3) (pow_le_pow_left₀ (by norm_num) hs 3)
  exact (norm_optimalField_sq_le_four u).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity))
      (gradientNorm_nonneg _))

theorem norm_optimalField_sq_le_normalized (u : WeakSpace 1)
    (hm : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1) :
    ‖optimalField u‖ ^ 2 ≤ coercivityConstant * gradientNorm u := by
  have hu := (sq_eq_sq₀ (norm_nonneg (u.val (MultiIndex.zero 1))) zero_le_one).mp
    (hm.trans (one_pow 2).symm)
  simpa only [hu, one_pow, mul_one] using norm_optimalField_sq_le u

/-- Completing the square gives the fixed-mass lower bound. -/
theorem electronEnergy_lower_bound (u : WeakSpace 1) :
    -(coercivityConstant ^ 2 / 4) *
      ‖u.val (MultiIndex.zero 1)‖ ^ 6 ≤ electronEnergy u := by
  have hd := norm_optimalField_sq_le u
  have hs := sq_nonneg (gradientNorm u -
    coercivityConstant * ‖u.val (MultiIndex.zero 1)‖ ^ 3 / 2)
  unfold electronEnergy
  nlinarith [hs]

/-- At fixed mass, an upper energy bound controls the H¹ norm. -/
theorem norm_sq_le_energy (u : WeakSpace 1) :
    ‖u‖ ^ 2 ≤ ‖u.val (MultiIndex.zero 1)‖ ^ 2 +
      2 * electronEnergy u + coercivityConstant ^ 2 *
        ‖u.val (MultiIndex.zero 1)‖ ^ 6 := by
  have hd := norm_optimalField_sq_le u
  have hs := sq_nonneg (gradientNorm u -
    coercivityConstant * ‖u.val (MultiIndex.zero 1)‖ ^ 3)
  rw [firstOrder_norm_sq]
  unfold electronEnergy
  nlinarith [hs]

end StrongCoupling.Pekar
