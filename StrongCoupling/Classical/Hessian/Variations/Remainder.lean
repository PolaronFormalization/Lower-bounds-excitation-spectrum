module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Classical.Functional.FieldEnergy
public import StrongCoupling.Classical.Hessian.Variations.Expansion
public import StrongCoupling.Classical.Hessian.Variations.Quadratic

/-!
# A cubic remainder estimate in H¹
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

private lemma quartic_abs_sub_le (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)

def quarticHigherTerms (z : WeakSpace 1) : ℝ :=
  ‖z.val (MultiIndex.zero 1)‖ ^ 2 *
      (2 * gradientInnerReal centeredMinimizer z) -
    2 * ⟪quarticLinearField z, optimalField z⟫_ℝ +
    ‖z.val (MultiIndex.zero 1)‖ ^ 2 * gradientNorm z ^ 2 -
    ‖optimalField z‖ ^ 2 - massEnergy 1 *
      (‖z.val (MultiIndex.zero 1)‖ ^ 2) ^ 2

def higherOrderBound : ℝ := 2 * gradientNorm centeredMinimizer +
  2 * quadraticBoundParameter * densityMapConstant + 1 + densityMapConstant ^ 2 +
  |massEnergy 1|

lemma higherOrderBound_nonneg : 0 ≤ higherOrderBound := by
  have hG : 0 ≤ gradientNorm centeredMinimizer := Real.sqrt_nonneg _
  have hS := quadraticBoundParameter_nonneg
  have hJ := densityMapConstant_pos.le
  unfold higherOrderBound
  positivity

theorem quarticHigherTerms_abs_le (z : WeakSpace 1) (hz : ‖z‖ ≤ 1) :
    |quarticHigherTerms z| ≤ higherOrderBound * ‖z‖ ^ 3 := by
  let t := ‖z‖
  let s := ‖z.val (MultiIndex.zero 1)‖ ^ 2
  let G := gradientNorm centeredMinimizer
  let J := densityMapConstant
  let S := quadraticBoundParameter
  have ht : 0 ≤ t := norm_nonneg _
  have hs : 0 ≤ s := sq_nonneg _
  have hst : s ≤ t ^ 2 := quartic_mass_sq_le z
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have hJ : 0 ≤ J := densityMapConstant_pos.le
  have hS : 0 ≤ S := quadraticBoundParameter_nonneg
  have hinner : |2 * gradientInnerReal centeredMinimizer z| ≤ 2 * G * t := by
    calc
      _ = 2 * |gradientInnerReal centeredMinimizer z| := by rw [abs_mul]; norm_num
      _ ≤ 2 * (G * t) :=
        mul_le_mul_of_nonneg_left (quartic_gradient_inner_abs_le _ _) (by norm_num)
      _ = _ := by ring
  have h₁ : |s * (2 * gradientInnerReal centeredMinimizer z)| ≤ 2 * G * t ^ 3 := by
    rw [abs_mul, abs_of_nonneg hs]
    calc
      _ ≤ t ^ 2 * (2 * G * t) := mul_le_mul hst hinner (abs_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have h₂ : |2 * ⟪quarticLinearField z, optimalField z⟫_ℝ| ≤ 2 * S * J * t ^ 3 := by
    rw [abs_mul]
    norm_num
    calc
      _ ≤ 2 * (‖quarticLinearField z‖ * ‖optimalField z‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
      _ ≤ 2 * ((S * t) * (J * t ^ 2)) := mul_le_mul_of_nonneg_left
        (mul_le_mul (quarticLinearField_norm_le z) (quartic_density_norm_le z)
          (norm_nonneg _) (mul_nonneg hS ht)) (by norm_num)
      _ = _ := by ring
  have h₃ : |s * gradientNorm z ^ 2| ≤ t ^ 4 := by
    rw [abs_mul, abs_of_nonneg hs, abs_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ t ^ 2 * t ^ 2 := mul_le_mul hst (quartic_gradient_sq_le z)
        (sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have h₄ : |‖optimalField z‖ ^ 2| ≤ J ^ 2 * t ^ 4 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    have h := pow_le_pow_left₀ (norm_nonneg _) (quartic_density_norm_le z) 2
    calc
      _ ≤ (J * t ^ 2) ^ 2 := h
      _ = _ := by ring
  have h₅ : |massEnergy 1 * s ^ 2| ≤ |massEnergy 1| * t ^ 4 := by
    have hs2 : |s ^ 2| = s ^ 2 := abs_of_nonneg (sq_nonneg s)
    rw [abs_mul, hs2]
    have h := pow_le_pow_left₀ hs hst 2
    calc
      _ ≤ |massEnergy 1| * (t ^ 2) ^ 2 := mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ = _ := by ring
  have hsum : |quarticHigherTerms z| ≤
      (2 * G + 2 * S * J) * t ^ 3 + (1 + J ^ 2 + |massEnergy 1|) * t ^ 4 := by
    have ha := quartic_abs_sub_le (s * (2 * gradientInnerReal centeredMinimizer z))
      (2 * ⟪quarticLinearField z, optimalField z⟫_ℝ)
    have hb := abs_add_le
      (s * (2 * gradientInnerReal centeredMinimizer z) -
        2 * ⟪quarticLinearField z, optimalField z⟫_ℝ)
      (s * gradientNorm z ^ 2)
    have hc := quartic_abs_sub_le
      (s * (2 * gradientInnerReal centeredMinimizer z) -
        2 * ⟪quarticLinearField z, optimalField z⟫_ℝ + s * gradientNorm z ^ 2)
      (‖optimalField z‖ ^ 2)
    have hd := quartic_abs_sub_le
      (s * (2 * gradientInnerReal centeredMinimizer z) -
        2 * ⟪quarticLinearField z, optimalField z⟫_ℝ + s * gradientNorm z ^ 2 -
        ‖optimalField z‖ ^ 2) (massEnergy 1 * s ^ 2)
    change |s * (2 * gradientInnerReal centeredMinimizer z) -
      2 * ⟪quarticLinearField z, optimalField z⟫_ℝ + s * gradientNorm z ^ 2 -
      ‖optimalField z‖ ^ 2 - massEnergy 1 * s ^ 2| ≤ _
    nlinarith [h₁, h₂, h₃, h₄, h₅, ha, hb, hc, hd]
  have ht4 : t ^ 4 ≤ t ^ 3 := by
    have ht1 : t ≤ 1 := hz
    nlinarith [mul_nonneg (pow_nonneg ht 3) (sub_nonneg.mpr ht1)]
  have hcoef : 0 ≤ 1 + J ^ 2 + |massEnergy 1| := by positivity
  have hC : higherOrderBound = (2 * G + 2 * S * J) + (1 + J ^ 2 + |massEnergy 1|) := by
    change 2 * G + 2 * S * J + 1 + J ^ 2 + |massEnergy 1| = _
    ring
  calc
    _ ≤ _ := hsum
    _ ≤ (2 * G + 2 * S * J) * t ^ 3 + (1 + J ^ 2 + |massEnergy 1|) * t ^ 3 :=
      add_le_add_right (mul_le_mul_of_nonneg_left ht4 hcoef) _
    _ = _ := by
      change (2 * G + 2 * S * J) * t ^ 3 + (1 + J ^ 2 + |massEnergy 1|) * t ^ 3 =
        higherOrderBound * t ^ 3
      rw [hC, add_mul]
      ring

end StrongCoupling.Pekar

end

section

open scoped InnerProductSpace
namespace StrongCoupling.Pekar

def quarticRemainderConstant : ℝ := higherOrderBound + 3 * quadraticFormBound

lemma quarticRemainderConstant_pos : 0 < quarticRemainderConstant := by
  have h₀ := higherOrderBound_nonneg
  have hQ := quadraticFormBound_pos
  unfold quarticRemainderConstant
  linarith

/-- The remainder coefficient in terms of T = ‖∇ψ‖². -/
lemma quarticRemainderConstant_eq :
    quarticRemainderConstant = 2 * Real.sqrt (gradientNorm centeredMinimizer ^ 2) +
      2 * quadraticBoundParameter * densityMapConstant + 1 + densityMapConstant ^ 2 +
      |massEnergy 1| + 3 * quadraticFormBound := by
  rw [Real.sqrt_sq (show 0 ≤ gradientNorm centeredMinimizer from Real.sqrt_nonneg _)]
  rfl

theorem quartic_normalized_exact (z : WeakSpace 1)
    (ho : ⟪centeredMinimizer.val (MultiIndex.zero 1),
      z.val (MultiIndex.zero 1)⟫_ℝ = 0) :
    electronEnergy (normalizedTangent centeredMinimizer z 1) - massEnergy 1 =
      (quadraticForm z + quarticHigherTerms z) /
        (1 + ‖z.val (MultiIndex.zero 1)‖ ^ 2) ^ 2 := by
  have he := normalized_energy_exact_quartic centeredMinimizer z
    centeredMinimizer_mass centeredMinimizer_energy ho
  have hn : quadraticForm z + quarticHigherTerms z =
      electronVariationQuadratic centeredMinimizer z -
        3 * massEnergy 1 * ‖z.val (MultiIndex.zero 1)‖ ^ 2 +
        2 * ‖z.val (MultiIndex.zero 1)‖ ^ 2 *
          gradientInnerReal centeredMinimizer z -
        4 * ⟪crossDensityField centeredMinimizer z, optimalField z⟫_ℝ +
        ‖z.val (MultiIndex.zero 1)‖ ^ 2 * gradientNorm z ^ 2 -
        ‖optimalField z‖ ^ 2 -
        massEnergy 1 * ‖z.val (MultiIndex.zero 1)‖ ^ 4 := by
    rw [quadraticForm_eq_constrained]
    unfold quarticHigherTerms quarticLinearField
    rw [real_inner_smul_left]
    ring
  rw [hn]
  exact he

/-- The precise cubic bound with the specified C_R, valid on the
entire unit H¹ tangent ball. -/
theorem quartic_cubic_remainder (z : WeakSpace 1)
    (ho : ⟪centeredMinimizer.val (MultiIndex.zero 1),
      z.val (MultiIndex.zero 1)⟫_ℝ = 0)
    (hz : ‖z‖ ≤ 1) :
    |electronEnergy (normalizedTangent centeredMinimizer z 1) -
      massEnergy 1 - quadraticForm z| ≤ quarticRemainderConstant * ‖z‖ ^ 3 := by
  rw [quartic_normalized_exact z ho]
  exact quartic_scalar_remainder
    (‖z.val (MultiIndex.zero 1)‖ ^ 2) ‖z‖ (quadraticForm z)
    (quarticHigherTerms z) higherOrderBound quadraticFormBound
    (sq_nonneg _) (norm_nonneg _) hz (quartic_mass_sq_le z)
    quadraticFormBound_pos.le (quadraticForm_abs_le z)
    (quarticHigherTerms_abs_le z hz)

theorem quartic_cubic_remainder_complex_tangent (z : WeakSpace 1)
    (ho : ⟪centeredMinimizer.val (MultiIndex.zero 1),
      z.val (MultiIndex.zero 1)⟫_ℂ = 0)
    (hz : ‖z‖ ≤ 1) :
    |electronEnergy (normalizedTangent centeredMinimizer z 1) -
      massEnergy 1 - quadraticForm z| ≤ quarticRemainderConstant * ‖z‖ ^ 3 := by
  have hr := norm_add_sq_real (centeredMinimizer.val (MultiIndex.zero 1))
    (z.val (MultiIndex.zero 1))
  have hc := norm_add_sq (𝕜 := ℂ) (centeredMinimizer.val (MultiIndex.zero 1))
    (z.val (MultiIndex.zero 1))
  change ‖centeredMinimizer.val (MultiIndex.zero 1) + z.val (MultiIndex.zero 1)‖ ^ 2 =
    ‖centeredMinimizer.val (MultiIndex.zero 1)‖ ^ 2 +
      2 * (⟪centeredMinimizer.val (MultiIndex.zero 1),
        z.val (MultiIndex.zero 1)⟫_ℂ).re + ‖z.val (MultiIndex.zero 1)‖ ^ 2 at hc
  rw [ho] at hc
  have hreal : ⟪centeredMinimizer.val (MultiIndex.zero 1),
      z.val (MultiIndex.zero 1)⟫_ℝ = 0 := by
    norm_num at hc
    linarith
  exact quartic_cubic_remainder z hreal hz

/-- In particular the constrained quadratic form is nonnegative
on real tangent vectors (and on the full real-orthogonal complex tangent). -/
theorem quadraticForm_nonneg (z : WeakSpace 1)
    (ho : ⟪centeredMinimizer.val (MultiIndex.zero 1),
      z.val (MultiIndex.zero 1)⟫_ℝ = 0) : 0 ≤ quadraticForm z := by
  rw [quadraticForm_eq_constrained]
  exact minimizer_constrained_quadratic_nonneg centeredMinimizer z
    centeredMinimizer_mass centeredMinimizer_energy ho

end StrongCoupling.Pekar

end
