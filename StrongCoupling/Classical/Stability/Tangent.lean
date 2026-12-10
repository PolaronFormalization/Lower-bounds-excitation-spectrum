module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Classical.Functional.FieldEnergy
public import StrongCoupling.Classical.Functional.SecondVariation
public import StrongCoupling.Classical.Stability.Selection

/-!
# Orthogonal tangent coordinates for normalized electrons
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz StrongCoupling.Pekar

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open scoped InnerProductSpace
namespace StrongCoupling.Pekar

def tangentChartCoefficient (w : WeakSpace 1) : ℝ :=
  (⟪centeredMinimizer.val (MultiIndex.zero 1),
    w.val (MultiIndex.zero 1)⟫_ℂ).re

def tangentChartCoordinate (w : WeakSpace 1) : WeakSpace 1 :=
  (tangentChartCoefficient w)⁻¹ • w - centeredMinimizer

lemma tangentChart_reference_norm :
    ‖centeredMinimizer.val (MultiIndex.zero 1)‖ = 1 := by
  nlinarith [centeredMinimizer_mass,
    norm_nonneg (centeredMinimizer.val (MultiIndex.zero 1))]

lemma tangentChart_reference_inner_self :
    ⟪centeredMinimizer.val (MultiIndex.zero 1),
      centeredMinimizer.val (MultiIndex.zero 1)⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K]
  change (‖centeredMinimizer.val (MultiIndex.zero 1)‖ : ℂ) ^ 2 = 1
  rw [tangentChart_reference_norm]
  norm_num

private lemma tangent_real_inner_eq_re (u v : L²₃) :
    ⟪u, v⟫_ℝ = (⟪u, v⟫_ℂ).re := by
  have hr := norm_add_sq_real u v
  have hc := norm_add_sq (𝕜 := ℂ) u v
  change ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * (⟪u, v⟫_ℂ).re + ‖v‖ ^ 2 at hc
  linarith

private lemma tangent_zeroth_difference_le (w : WeakSpace 1) :
    ‖w.val (MultiIndex.zero 1) - centeredMinimizer.val (MultiIndex.zero 1)‖ ≤
      ‖w - centeredMinimizer‖ := by
  change ‖(w - centeredMinimizer).val (MultiIndex.zero 1)‖ ≤ ‖w - centeredMinimizer‖
  have he := firstOrder_norm_sq (w - centeredMinimizer)
  nlinarith [norm_nonneg (w - centeredMinimizer),
    norm_nonneg ((w - centeredMinimizer).val (MultiIndex.zero 1)),
    sq_nonneg (gradientNorm (w - centeredMinimizer))]

lemma tangentChartCoefficient_difference_le (w : WeakSpace 1) :
    |tangentChartCoefficient w - 1| ≤ ‖w - centeredMinimizer‖ := by
  have he : tangentChartCoefficient w - 1 =
      (⟪centeredMinimizer.val (MultiIndex.zero 1),
        w.val (MultiIndex.zero 1) -
          centeredMinimizer.val (MultiIndex.zero 1)⟫_ℂ).re := by
    rw [inner_sub_right, Complex.sub_re, tangentChart_reference_inner_self]
    rfl
  rw [he]
  calc
    _ ≤ ‖⟪centeredMinimizer.val (MultiIndex.zero 1),
        w.val (MultiIndex.zero 1) -
          centeredMinimizer.val (MultiIndex.zero 1)⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖centeredMinimizer.val (MultiIndex.zero 1)‖ *
        ‖w.val (MultiIndex.zero 1) -
          centeredMinimizer.val (MultiIndex.zero 1)‖ := norm_inner_le_norm _ _
    _ ≤ _ := by rw [tangentChart_reference_norm, one_mul]; exact tangent_zeroth_difference_le w

lemma tangentChartCoefficient_ge_half (w : WeakSpace 1)
    (hw : ‖w - centeredMinimizer‖ ≤ (1 / 2 : ℝ)) : (1 / 2 : ℝ) ≤ tangentChartCoefficient w := by
  have h := (abs_le.mp ((tangentChartCoefficient_difference_le w).trans hw)).1
  linarith

lemma tangentChart_pairing_real (w : WeakSpace 1)
    (ho : ⟪w.val (MultiIndex.zero 1) - centeredMinimizer.val (MultiIndex.zero 1),
      (orbitGenerator none).val (MultiIndex.zero 1)⟫_ℝ = 0) :
    ⟪centeredMinimizer.val (MultiIndex.zero 1),
      w.val (MultiIndex.zero 1)⟫_ℂ = (tangentChartCoefficient w : ℂ) := by
  have he : ⟪w.val (MultiIndex.zero 1) - centeredMinimizer.val (MultiIndex.zero 1),
      (orbitGenerator none).val (MultiIndex.zero 1)⟫_ℝ =
      (⟪centeredMinimizer.val (MultiIndex.zero 1),
        w.val (MultiIndex.zero 1)⟫_ℂ).im := by
    change ⟪w.val (MultiIndex.zero 1) - centeredMinimizer.val (MultiIndex.zero 1),
      Complex.I • centeredMinimizer.val (MultiIndex.zero 1)⟫_ℝ = _
    rw [tangent_real_inner_eq_re, inner_smul_right, inner_sub_left,
      tangentChart_reference_inner_self, ← inner_conj_symm
        (w.val (MultiIndex.zero 1)) (centeredMinimizer.val (MultiIndex.zero 1))]
    change (Complex.I * (star (⟪centeredMinimizer.val (MultiIndex.zero 1),
      w.val (MultiIndex.zero 1)⟫_ℂ) - 1)).re = _
    simp [Complex.mul_re]
    exact (inner_im_symm (𝕜 := ℂ)
      (centeredMinimizer.val (MultiIndex.zero 1))
      (w.val (MultiIndex.zero 1))).symm
  rw [he] at ho
  apply Complex.ext
  · rfl
  · simpa only [Complex.ofReal_im] using ho

theorem tangentChartCoordinate_orthogonal (w : WeakSpace 1)
    (hw : ‖w - centeredMinimizer‖ ≤ (1 / 2 : ℝ))
    (ho : ⟪w.val (MultiIndex.zero 1) - centeredMinimizer.val (MultiIndex.zero 1),
      (orbitGenerator none).val (MultiIndex.zero 1)⟫_ℝ = 0) :
    ⟪centeredMinimizer.val (MultiIndex.zero 1),
      (tangentChartCoordinate w).val (MultiIndex.zero 1)⟫_ℂ = 0 := by
  have hc : 0 < tangentChartCoefficient w := lt_of_lt_of_le (by norm_num) (tangentChartCoefficient_ge_half w hw)
  change ⟪centeredMinimizer.val (MultiIndex.zero 1),
    (tangentChartCoefficient w)⁻¹ • w.val (MultiIndex.zero 1) -
      centeredMinimizer.val (MultiIndex.zero 1)⟫_ℂ = 0
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_sub_right, inner_smul_right,
    tangentChart_pairing_real w ho, tangentChart_reference_inner_self]
  have hreal : (tangentChartCoefficient w)⁻¹ * tangentChartCoefficient w = 1 :=
    inv_mul_cancel₀ hc.ne'
  have hcast : (((tangentChartCoefficient w)⁻¹ : ℝ) : ℂ) * (tangentChartCoefficient w : ℂ) = 1 := by
    exact_mod_cast hreal
  exact sub_eq_zero.mpr hcast

end StrongCoupling.Pekar

end

section

open scoped InnerProductSpace
namespace StrongCoupling.Pekar

lemma tangentChart_recover (w : WeakSpace 1)
    (hc : tangentChartCoefficient w ≠ 0) :
    tangentChartCoefficient w • (centeredMinimizer + tangentChartCoordinate w) = w := by
  have he : centeredMinimizer + tangentChartCoordinate w = (tangentChartCoefficient w)⁻¹ • w := by
    unfold tangentChartCoordinate
    abel
  rw [he, smul_smul, mul_inv_cancel₀ hc, one_smul]

theorem tangentChart_mass_identity (w : WeakSpace 1)
    (hm : ‖w.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (hw : ‖w - centeredMinimizer‖ ≤ (1 / 2 : ℝ))
    (ho : ⟪w.val (MultiIndex.zero 1) - centeredMinimizer.val (MultiIndex.zero 1),
      (orbitGenerator none).val (MultiIndex.zero 1)⟫_ℝ = 0) :
    tangentChartCoefficient w ^ 2 *
      (1 + ‖(tangentChartCoordinate w).val (MultiIndex.zero 1)‖ ^ 2) = 1 := by
  have hc : 0 < tangentChartCoefficient w :=
    lt_of_lt_of_le (by norm_num) (tangentChartCoefficient_ge_half w hw)
  have hz := tangentChartCoordinate_orthogonal w hw ho
  have hs : ‖centeredMinimizer.val (MultiIndex.zero 1) +
      (tangentChartCoordinate w).val (MultiIndex.zero 1)‖ ^ 2 =
      1 + ‖(tangentChartCoordinate w).val (MultiIndex.zero 1)‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ), centeredMinimizer_mass, hz]
    norm_num
  have he := congrArg (fun g : WeakSpace 1 => g.val (MultiIndex.zero 1))
    (tangentChart_recover w hc.ne')
  change tangentChartCoefficient w • (centeredMinimizer.val (MultiIndex.zero 1) +
    (tangentChartCoordinate w).val (MultiIndex.zero 1)) =
      w.val (MultiIndex.zero 1) at he
  have hn := congrArg (fun f : L²₃ => ‖f‖ ^ 2) he
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hs, hm] at hn
  exact hn

theorem tangentChartCoefficient_eq_normalization (w : WeakSpace 1)
    (hm : ‖w.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (hw : ‖w - centeredMinimizer‖ ≤ (1 / 2 : ℝ))
    (ho : ⟪w.val (MultiIndex.zero 1) - centeredMinimizer.val (MultiIndex.zero 1),
      (orbitGenerator none).val (MultiIndex.zero 1)⟫_ℝ = 0) :
    tangentChartCoefficient w =
      (Real.sqrt (1 + ‖(tangentChartCoordinate w).val (MultiIndex.zero 1)‖ ^ 2))⁻¹ := by
  let R := Real.sqrt (1 + ‖(tangentChartCoordinate w).val (MultiIndex.zero 1)‖ ^ 2)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hRs : R ^ 2 = 1 + ‖(tangentChartCoordinate w).val (MultiIndex.zero 1)‖ ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hc : 0 < tangentChartCoefficient w :=
    lt_of_lt_of_le (by norm_num) (tangentChartCoefficient_ge_half w hw)
  have hs : (tangentChartCoefficient w * R) ^ 2 = (1 : ℝ) ^ 2 := by
    rw [mul_pow, hRs]
    simpa only [one_pow] using tangentChart_mass_identity w hm hw ho
  have hp : tangentChartCoefficient w * R = 1 :=
    (sq_eq_sq₀ (mul_nonneg hc.le hR.le) (by norm_num)).mp hs
  calc
    _ = (tangentChartCoefficient w * R) * R⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hR.ne', mul_one]
    _ = _ := by rw [hp, one_mul]

/-- Recover the normalized electron in tangent coordinates. -/
theorem tangentChart_normalized_representation (w : WeakSpace 1)
    (hm : ‖w.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (hw : ‖w - centeredMinimizer‖ ≤ (1 / 2 : ℝ))
    (ho : ⟪w.val (MultiIndex.zero 1) - centeredMinimizer.val (MultiIndex.zero 1),
      (orbitGenerator none).val (MultiIndex.zero 1)⟫_ℝ = 0) :
    w = normalizedTangent centeredMinimizer (tangentChartCoordinate w) 1 := by
  have hc : 0 < tangentChartCoefficient w :=
    lt_of_lt_of_le (by norm_num) (tangentChartCoefficient_ge_half w hw)
  unfold normalizedTangent
  simp only [one_pow, mul_one, one_smul]
  rw [← tangentChartCoefficient_eq_normalization w hm hw ho]
  exact (tangentChart_recover w hc.ne').symm

end StrongCoupling.Pekar

end

section

open scoped InnerProductSpace
namespace StrongCoupling.Pekar

private lemma tangentChart_real_inner_eq_re (u v : L²₃) :
    ⟪u, v⟫_ℝ = (⟪u, v⟫_ℂ).re := by
  have hr := norm_add_sq_real u v
  have hc := norm_add_sq (𝕜 := ℂ) u v
  change ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * (⟪u, v⟫_ℂ).re + ‖v‖ ^ 2 at hc
  linarith

/-- The chart coordinate has an explicit uniform local H¹ bound. -/
theorem tangentChartCoordinate_norm_le (w : WeakSpace 1)
    (hw : ‖w - centeredMinimizer‖ ≤ (1 / 2 : ℝ)) :
    ‖tangentChartCoordinate w‖ ≤
      2 * (1 + ‖centeredMinimizer‖) * ‖w - centeredMinimizer‖ := by
  let c := tangentChartCoefficient w
  have hc : 0 < c := lt_of_lt_of_le (by norm_num) (tangentChartCoefficient_ge_half w hw)
  have hc2 : c⁻¹ ≤ 2 := by
    have hh := tangentChartCoefficient_ge_half w hw
    have hd : 1 / c ≤ 2 := (div_le_iff₀ hc).2 (by dsimp [c]; linarith)
    simpa only [one_div] using hd
  have hdiff : |1 - c| ≤ ‖w - centeredMinimizer‖ := by
    simpa only [abs_sub_comm] using tangentChartCoefficient_difference_le w
  have he : tangentChartCoordinate w =
      c⁻¹ • (w - centeredMinimizer) +
        (c⁻¹ * (1 - c)) • centeredMinimizer := by
    have hi : c⁻¹ * c = 1 := inv_mul_cancel₀ hc.ne'
    unfold tangentChartCoordinate
    change c⁻¹ • w - centeredMinimizer = _
    rw [mul_sub, mul_one, hi, sub_smul, smul_sub, one_smul]
    abel
  have ha : |c⁻¹ * (1 - c)| ≤ 2 * ‖w - centeredMinimizer‖ := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hc.le)]
    exact mul_le_mul hc2 hdiff (abs_nonneg _) (by norm_num)
  rw [he]
  calc
    _ ≤ ‖c⁻¹ • (w - centeredMinimizer)‖ +
        ‖(c⁻¹ * (1 - c)) • centeredMinimizer‖ := norm_add_le _ _
    _ = c⁻¹ * ‖w - centeredMinimizer‖ +
        |c⁻¹ * (1 - c)| * ‖centeredMinimizer‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hc.le)]
    _ ≤ 2 * ‖w - centeredMinimizer‖ +
        (2 * ‖w - centeredMinimizer‖) * ‖centeredMinimizer‖ :=
      add_le_add (mul_le_mul_of_nonneg_right hc2 (norm_nonneg _))
        (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
    _ = _ := by ring

/-- Translation residual orthogonality transfers to the tangent coordinate.
This assertion is independent of complementary quadratic coercivity. -/
theorem tangentChartCoordinate_spatial_orthogonal
    (w : WeakSpace 1) (j : Fin 3)
    (ho : ⟪w.val (MultiIndex.zero 1) -
      centeredMinimizer.val (MultiIndex.zero 1),
      (orbitGenerator (some j)).val (MultiIndex.zero 1)⟫_ℝ = 0) :
    ⟪centeredMinimizer.val (firstIndex j),
      (tangentChartCoordinate w).val (MultiIndex.zero 1)⟫_ℝ = 0 := by
  have href : ⟪centeredMinimizer.val (MultiIndex.zero 1),
      centeredMinimizer.val (firstIndex j)⟫_ℝ = 0 := by
    rw [tangentChart_real_inner_eq_re,
      centeredMinimizer_value_gradient_inner_eq_zero]
    rfl
  change ⟪w.val (MultiIndex.zero 1) -
    centeredMinimizer.val (MultiIndex.zero 1),
    (orbitSpatialGenerator j).val (MultiIndex.zero 1)⟫_ℝ = 0 at ho
  rw [orbitSpatialGenerator_zeroth, inner_neg_right, inner_sub_left, href] at ho
  have hwj : ⟪w.val (MultiIndex.zero 1),
      centeredMinimizer.val (firstIndex j)⟫_ℝ = 0 := by linarith
  change ⟪centeredMinimizer.val (firstIndex j),
    (tangentChartCoefficient w)⁻¹ • w.val (MultiIndex.zero 1) -
      centeredMinimizer.val (MultiIndex.zero 1)⟫_ℝ = 0
  have hwj' : ⟪centeredMinimizer.val (firstIndex j),
      w.val (MultiIndex.zero 1)⟫_ℝ = 0 := by
    rw [real_inner_comm (w.val (MultiIndex.zero 1))
      (centeredMinimizer.val (firstIndex j))]
    exact hwj
  have href' : ⟪centeredMinimizer.val (firstIndex j),
      centeredMinimizer.val (MultiIndex.zero 1)⟫_ℝ = 0 := by
    rw [real_inner_comm (centeredMinimizer.val (MultiIndex.zero 1))
      (centeredMinimizer.val (firstIndex j))]
    exact href
  rw [inner_sub_right, real_inner_smul_right, hwj', href']
  ring

end StrongCoupling.Pekar

end
