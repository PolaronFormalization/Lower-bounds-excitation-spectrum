module

public import StrongCoupling.Analysis.Sobolev.LoomisWhitney
public import StrongCoupling.Analysis.Sobolev.Profiles
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.MeanInequalities

/-!
# The L⁶ estimate for compact tests

Apply the three-halves estimate to the fourth power of the modulus. Cauchy–Schwarz
and the arithmetic–geometric mean inequality yield the factor `4 / √3`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

open MeasureTheory Filter
open scoped ENNReal ContDiff InnerProductSpace
namespace StrongCoupling.Analysis.Sobolev

/-- `|φ|⁴` is smooth even at its zeros and belongs to the compact test carrier. -/
def testFourthPower (φ : Test) : Test :=
  Test.ofRealFunction (fun x => (‖φ.val x‖ ^ 2) ^ 2)
    (((contDiff_norm_sq ℝ).comp (φ.val.smooth (⊤ : ℕ∞))).pow 2)
    (φ.property.norm.comp_left (g := fun r : ℝ => (r ^ 2) ^ 2) (by norm_num))

@[simp] lemma testFourthPower_apply (φ : Test)
    (x : ℝ³) :
    (testFourthPower φ).val x = (((‖φ.val x‖ ^ 2) ^ 2 : ℝ) : ℂ) := rfl

lemma testFourthPower_norm (φ : Test) (x : ℝ³) :
    ‖(testFourthPower φ).val x‖ = ‖φ.val x‖ ^ 4 := by
  rw [testFourthPower_apply, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  ring

lemma testFourthPower_eNorm (φ : Test) (x : ℝ³) :
    ‖(testFourthPower φ).val x‖ₑ = ‖φ.val x‖ₑ ^ 4 := by
  rw [← ofReal_norm, testFourthPower_norm, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The exact coordinate derivative follows by differentiating the real norm square twice. -/
lemma testFourthPower_coordinateDerivative (φ : Test)
    (j : Fin 3) (x : ℝ³) :
    (Test.coordinateDerivative j (testFourthPower φ)).val x =
      ((4 * ‖φ.val x‖ ^ 2 *
        ⟪φ.val x, (Test.coordinateDerivative j φ).val x⟫_ℝ : ℝ) : ℂ) := by
  have hline : HasDerivAt (fun t : ℝ => φ.val (x + t • axis j))
      ((Test.coordinateDerivative j φ).val x) 0 := by
    simpa only [zero_smul, add_zero, Test.coordinateDerivative_apply] using
      Differentiable.hasDerivAt_along_affine_line ((φ.val.smooth 1).differentiable (by norm_num))
        x (axis j) 0
  have hfour : HasDerivAt (fun t : ℝ => (‖φ.val (x + t • axis j)‖ ^ 2) ^ 2)
      (4 * ‖φ.val x‖ ^ 2 *
        ⟪φ.val x, (Test.coordinateDerivative j φ).val x⟫_ℝ) 0 := by
    convert hline.norm_sq.pow 2 using 1
    simp only [zero_smul, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hfour
  have he := compact_coordinate_line_deriv (testFourthPower φ) j x 0
  simp only [zero_smul, add_zero] at he
  change fderiv ℝ (testFourthPower φ).val x (axis j) = _
  exact he.symm.trans hc.deriv

lemma testFourthPower_derivative_norm_le (φ : Test)
    (j : Fin 3) (x : ℝ³) :
    ‖(Test.coordinateDerivative j (testFourthPower φ)).val x‖ ≤
      4 * ‖φ.val x‖ ^ 3 * ‖(Test.coordinateDerivative j φ).val x‖ := by
  calc
    _ = (4 * ‖φ.val x‖ ^ 2) *
        |⟪φ.val x, (Test.coordinateDerivative j φ).val x⟫_ℝ| := by
      rw [testFourthPower_coordinateDerivative, Complex.norm_real, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ (4 * ‖φ.val x‖ ^ 2) *
        (‖φ.val x‖ * ‖(Test.coordinateDerivative j φ).val x‖) :=
      mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by positivity)
    _ = _ := by ring

lemma testFourthPower_derivative_eNorm_le (φ : Test)
    (j : Fin 3) (x : ℝ³) :
    testDerivativeNorm (testFourthPower φ) j x ≤
      (4 : ℝ≥0∞) * ‖φ.val x‖ₑ ^ 3 * testDerivativeNorm φ j x := by
  have h := ENNReal.ofReal_le_ofReal (testFourthPower_derivative_norm_le φ j x)
  simpa only [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * ‖φ.val x‖ ^ 3),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, testDerivativeNorm] using h

/-- Cauchy--Schwarz for the exact fourth-power derivative, expressed as nonnegative integrals. -/
theorem testFourthPower_derivative_integral_le (φ : Test) (j : Fin 3) :
    (∫⁻ x, testDerivativeNorm (testFourthPower φ) j x) ≤
      4 * (∫⁻ x, ‖φ.val x‖ₑ ^ (6 : ℕ)) ^ (1 / 2 : ℝ) *
        (∫⁻ x, testDerivativeNorm φ j x ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
  have hu : Measurable (fun x : ℝ³ => ‖φ.val x‖ₑ) :=
    φ.val.continuous.measurable.eNorm
  have hd := measurable_testDerivativeNorm φ j
  have h6 (u : ℝ≥0∞) : (u ^ (6 : ℕ)) ^ (1 / 2 : ℝ) = u ^ (3 : ℕ) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have h2 (u : ℝ≥0∞) : (u ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = u := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hcs : (∫⁻ x, ‖φ.val x‖ₑ ^ (3 : ℕ) * testDerivativeNorm φ j x) ≤
      (∫⁻ x, ‖φ.val x‖ₑ ^ (6 : ℕ)) ^ (1 / 2 : ℝ) *
        (∫⁻ x, testDerivativeNorm φ j x ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
    have h := ENNReal.lintegral_mul_norm_pow_le (μ := (volume : Measure ℝ³))
      (hu.pow_const (6 : ℕ)).aemeasurable (hd.pow_const (2 : ℕ)).aemeasurable
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    simpa only [h6, h2] using h
  calc
    _ ≤ ∫⁻ x, (4 : ℝ≥0∞) * (‖φ.val x‖ₑ ^ (3 : ℕ) * testDerivativeNorm φ j x) :=
      lintegral_mono (fun x => by
        simpa only [mul_assoc] using testFourthPower_derivative_eNorm_le φ j x)
    _ = 4 * ∫⁻ x, ‖φ.val x‖ₑ ^ (3 : ℕ) * testDerivativeNorm φ j x :=
      lintegral_const_mul _ ((hu.pow_const (3 : ℕ)).mul hd)
    _ ≤ 4 * ((∫⁻ x, ‖φ.val x‖ₑ ^ (6 : ℕ)) ^ (1 / 2 : ℝ) *
        (∫⁻ x, testDerivativeNorm φ j x ^ (2 : ℕ)) ^ (1 / 2 : ℝ)) :=
      mul_le_mul' le_rfl hcs
    _ = _ := (mul_assoc _ _ _).symm

/-- Substitution of the fourth-power test turns the three-halves integral into the sixth moment. -/
lemma testFourthPower_three_halves_integral (φ : Test) :
    (∫⁻ x, ‖(testFourthPower φ).val x‖ₑ ^ (3 / 2 : ℝ)) =
      ∫⁻ x, ‖φ.val x‖ₑ ^ (6 : ℕ) := by
  apply lintegral_congr
  intro x
  rw [testFourthPower_eNorm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- The already verified three-halves inequality applied to the smooth fourth-power test. -/
theorem test_sixth_integral_le_fourth_derivatives (φ : Test) :
    (∫⁻ x, ‖φ.val x‖ₑ ^ (6 : ℕ)) ≤
      (∫⁻ x, testDerivativeNorm (testFourthPower φ) 0 x) ^ (1 / 2 : ℝ) *
        (∫⁻ x, testDerivativeNorm (testFourthPower φ) 1 x) ^ (1 / 2 : ℝ) *
        (∫⁻ x, testDerivativeNorm (testFourthPower φ) 2 x) ^ (1 / 2 : ℝ) := by
  have h := test_three_halves_integral (testFourthPower φ)
  rw [testFourthPower_three_halves_integral] at h
  exact h

end StrongCoupling.Analysis.Sobolev

open MeasureTheory
open scoped ENNReal Topology

namespace Real

/-- The numerical cancellation and three-variable arithmetic--geometric mean step.
All analytic inputs are the displayed, finite real inequalities. -/
lemma sobolev_six_of_product_bound (s d₀ d₁ d₂ A₀ A₁ A₂ : ℝ)
    (hs : 0 ≤ s) (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) (_hd₂ : 0 ≤ d₂)
    (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (hbase : s ^ 6 ≤ sqrt A₀ * sqrt A₁ * sqrt A₂)
    (h₀ : A₀ ≤ 4 * s ^ 3 * d₀) (h₁ : A₁ ≤ 4 * s ^ 3 * d₁)
    (h₂ : A₂ ≤ 4 * s ^ 3 * d₂) :
    s ≤ (4 / sqrt 3) * sqrt (d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2) := by
  by_cases hz : s = 0
  · subst s
    positivity
  have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hz)
  have hsquare := pow_le_pow_left₀ (pow_nonneg hs 6) hbase 2
  simp only [mul_pow, sq_sqrt hA₀, sq_sqrt hA₁, sq_sqrt hA₂] at hsquare
  have hprod₀₁ : A₀ * A₁ ≤ (4 * s ^ 3 * d₀) * (4 * s ^ 3 * d₁) :=
    mul_le_mul h₀ h₁ hA₁ (by positivity)
  have hprod := mul_le_mul hprod₀₁ h₂ hA₂ (by positivity)
  have hscaled : s ^ 9 * s ^ 3 ≤ s ^ 9 * (64 * (d₀ * d₁ * d₂)) := by
    convert hsquare.trans hprod using 1 <;> ring
  have hcubic : s ^ 3 ≤ 64 * (d₀ * d₁ * d₂) :=
    (mul_le_mul_iff_right₀ (pow_pos hspos 9)).mp hscaled
  have ham : (d₀ * d₁ * d₂) ^ 2 ≤ ((d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2) / 3) ^ 3 := by
    have hmean := geom_mean_le_arith_mean3_weighted
      (w₁ := (1 / 3 : ℝ)) (w₂ := (1 / 3 : ℝ)) (w₃ := (1 / 3 : ℝ))
      (p₁ := d₀ ^ 2) (p₂ := d₁ ^ 2) (p₃ := d₂ ^ 2)
      (by norm_num) (by norm_num) (by norm_num)
      (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (by norm_num)
    have hmean' : (d₀ ^ 2) ^ (1 / 3 : ℝ) * (d₁ ^ 2) ^ (1 / 3 : ℝ) *
        (d₂ ^ 2) ^ (1 / 3 : ℝ) ≤ (d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2) / 3 := by
      convert hmean using 1
      ring
    have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤
      (d₀ ^ 2) ^ (1 / 3 : ℝ) * (d₁ ^ 2) ^ (1 / 3 : ℝ) * (d₂ ^ 2) ^ (1 / 3 : ℝ)) hmean' 3
    have hr (a : ℝ) (ha : 0 ≤ a) : (a ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = a := by
      simpa only [one_div, Nat.cast_ofNat] using
        rpow_inv_natCast_pow ha (by norm_num : (3 : ℕ) ≠ 0)
    have hr₀ := hr (d₀ ^ 2) (sq_nonneg _)
    have hr₁ := hr (d₁ ^ 2) (sq_nonneg _)
    have hr₂ := hr (d₂ ^ 2) (sq_nonneg _)
    simp only [mul_pow, hr₀, hr₁, hr₂] at hp
    convert hp using 1
    ring
  have hsix : s ^ 6 ≤ 4096 * ((d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2) / 3) ^ 3 := by
    have hsq := pow_le_pow_left₀ (pow_nonneg hs 3) hcubic 2
    have hb := mul_le_mul_of_nonneg_left ham (by norm_num : (0 : ℝ) ≤ 4096)
    calc
      s ^ 6 ≤ 4096 * (d₀ * d₁ * d₂) ^ 2 := by convert hsq using 1 <;> ring
      _ ≤ _ := hb
  have hG : 0 ≤ (d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2) / 3 := by positivity
  have he : (4 * sqrt ((d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2) / 3)) ^ 6 =
      4096 * ((d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2) / 3) ^ 3 := by
    simp only [mul_pow, show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, sq_sqrt hG]
    norm_num
  have hroot : s ≤ 4 * sqrt ((d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2) / 3) :=
    (pow_le_pow_iff_left₀ hs (by positivity) (by norm_num : (6 : ℕ) ≠ 0)).mp (by rwa [he])
  convert hroot using 1
  rw [sqrt_div (by positivity : (0 : ℝ) ≤ d₀ ^ 2 + d₁ ^ 2 + d₂ ^ 2) 3]
  ring

end Real

namespace StrongCoupling.Analysis.Sobolev

def testMoment (φ : Test) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ x, ‖φ.val x‖ₑ ^ n

lemma testMoment_ne_top (φ : Test) (n : ℕ) (hn : n ≠ 0) :
    testMoment φ n ≠ ⊤ := by
  have hp : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn
  have h := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp (ENNReal.natCast_ne_top n)
    (φ.val.memLp (n : ℝ≥0∞) volume).eLpNorm_lt_top
  simpa only [ENNReal.toReal_natCast, ENNReal.rpow_natCast, testMoment] using h.ne

/-- The canonical `Lp` class has exactly the stated finite moment as its norm power. -/
lemma testMoment_norm_pow (φ : Test) (n : ℕ)
    [Fact (1 ≤ (n : ℝ≥0∞))] (hn : n ≠ 0) :
    ‖Test.toLp (n : ℝ≥0∞) φ‖ ^ n = (testMoment φ n).toReal := by
  have hp : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn
  rw [Lp.norm_def, eLpNorm_congr_ae (Test.toLp_ae (n : ℝ≥0∞) φ),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp (ENNReal.natCast_ne_top n)
      (φ.val.memLp (n : ℝ≥0∞) volume).aestronglyMeasurable]
  simp only [ENNReal.toReal_natCast, ENNReal.rpow_natCast, ← ENNReal.toReal_rpow]
  simpa only [one_div, testMoment] using
    Real.rpow_inv_natCast_pow (ENNReal.toReal_nonneg :
      0 ≤ (∫⁻ x, ‖φ.val x‖ₑ ^ n ∂volume).toReal) hn

scoped instance factOneLeSix : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The L⁶ norm of a compact test is bounded by `4 / √3` times its gradient norm. -/
theorem test_six_estimate (φ : Test) :
    ‖Test.toLp 6 φ‖ ≤ (4 / Real.sqrt 3) *
      Real.sqrt (∑ j : Fin 3, ‖Test.toLp 2 (Test.coordinateDerivative j φ)‖ ^ 2) := by
  let s := ‖Test.toLp 6 φ‖
  let d (j : Fin 3) := ‖Test.toLp 2 (Test.coordinateDerivative j φ)‖
  let A (j : Fin 3) :=
    (∫⁻ x, testDerivativeNorm (testFourthPower φ) j x).toReal
  let : Fact (1 ≤ ((6 : ℕ) : ℝ≥0∞)) := ⟨by norm_num⟩
  let : Fact (1 ≤ ((2 : ℕ) : ℝ≥0∞)) := ⟨by norm_num⟩
  have h6 := testMoment_ne_top φ 6 (by norm_num)
  have h2 (j : Fin 3) := testMoment_ne_top
    (Test.coordinateDerivative j φ) 2 (by norm_num)
  have hA (j : Fin 3) :
      (∫⁻ x, testDerivativeNorm (testFourthPower φ) j x) ≠ ⊤ := by
    simpa only [testMoment, pow_one, testDerivativeNorm] using
      testMoment_ne_top
        (Test.coordinateDerivative j (testFourthPower φ)) 1 (by norm_num)
  have hm6 : s ^ 6 = (testMoment φ 6).toReal :=
    testMoment_norm_pow φ 6 (by norm_num)
  have hm2 (j : Fin 3) : d j ^ 2 =
      (testMoment (Test.coordinateDerivative j φ) 2).toReal :=
    testMoment_norm_pow _ 2 (by norm_num)
  have hsqrt6 : Real.sqrt (testMoment φ 6).toReal = s ^ 3 := by
    rw [← hm6, show s ^ 6 = (s ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hsqrt2 (j : Fin 3) : Real.sqrt
      (testMoment (Test.coordinateDerivative j φ) 2).toReal = d j := by
    rw [← hm2, Real.sqrt_sq (norm_nonneg _)]
  have hbound (j : Fin 3) : A j ≤ 4 * s ^ 3 * d j := by
    have hfinite : (4 * (testMoment φ 6) ^ (1 / 2 : ℝ) *
        (testMoment (Test.coordinateDerivative j φ) 2) ^ (1 / 2 : ℝ)) ≠ ⊤ := by
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) h6))
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (h2 j))
    have h := ENNReal.toReal_mono hfinite (testFourthPower_derivative_integral_le φ j)
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← ENNReal.toReal_rpow,
      ← Real.sqrt_eq_rpow] at h
    change A j ≤ 4 * Real.sqrt (testMoment φ 6).toReal *
      Real.sqrt (testMoment (Test.coordinateDerivative j φ) 2).toReal at h
    rw [hsqrt6, hsqrt2] at h
    exact h
  have hbase : s ^ 6 ≤ Real.sqrt (A 0) * Real.sqrt (A 1) * Real.sqrt (A 2) := by
    have hfinite : ((∫⁻ x, testDerivativeNorm (testFourthPower φ) 0 x) ^ (1 / 2 : ℝ) *
      (∫⁻ x, testDerivativeNorm (testFourthPower φ) 1 x) ^ (1 / 2 : ℝ) *
      (∫⁻ x, testDerivativeNorm (testFourthPower φ) 2 x) ^ (1 / 2 : ℝ)) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hA 0))
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hA 1)))
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hA 2))
    have h := ENNReal.toReal_mono hfinite (test_sixth_integral_le_fourth_derivatives φ)
    simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow] at h
    change (testMoment φ 6).toReal ≤ Real.sqrt (A 0) * Real.sqrt (A 1) * Real.sqrt (A 2) at h
    rw [← hm6] at h
    exact h
  have h := Real.sobolev_six_of_product_bound s (d 0) (d 1) (d 2) (A 0) (A 1) (A 2)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    ENNReal.toReal_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg hbase (hbound 0) (hbound 1) (hbound 2)
  simpa only [Fin.sum_univ_three] using h

end StrongCoupling.Analysis.Sobolev
