module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Classical.Functional.FieldEnergy
public import StrongCoupling.Classical.Functional.SecondVariation
public import StrongCoupling.Classical.Hessian.Operator.Variations
public import StrongCoupling.Classical.Reflection.EulerEquation

/-!
# Expansion along a normalized tangent and bounds on the denominator
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz StrongCoupling.Pekar

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Finset
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

private lemma onePhonon_real_inner_eq_re (f g : L²₃) :
    ⟪f, g⟫_ℝ = (⟪f, g⟫_ℂ).re := by
  rw [L2.inner_def, L2.inner_def]
  change (∫ x, ⟪f x, g x⟫_ℝ) =
    RCLike.re (∫ x, ⟪f x, g x⟫_ℂ)
  rw [← integral_re (L2.integrable_inner f g)]
  apply integral_congr_ae
  filter_upwards [] with x
  exact real_inner_eq_re_inner (𝕜 := ℂ) (f x) (g x)

lemma gradientInnerReal_eq_gradientCLM (u z : WeakSpace 1) :
    gradientInnerReal u z =
      (⟪gradientMap u, gradientMap z⟫_ℂ).re := by
  simp only [gradientInnerReal, PiLp.inner_apply,
    gradientMap_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact onePhonon_real_inner_eq_re
    (u.val (firstIndex j)) (z.val (firstIndex j))

/-- The linear gradient and density terms cancel for complex H¹ directions
that are L²-orthogonal to the minimizer. -/
theorem quartic_linear_cancellation (u z : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (horth : ⟪u.val (MultiIndex.zero 1), z.val (MultiIndex.zero 1)⟫_ℂ = 0) :
    2 * gradientInnerReal u z =
      2 * ⟪optimalField u, (2 : ℝ) • crossDensityField u z⟫_ℝ := by
  have h := stationarity_of_minimizer u hmass henergy z
  rw [← gradientInnerReal_eq_gradientCLM] at h
  rw [horth] at h
  simp only [Complex.zero_re, mul_zero] at h
  have hreal : ⟪optimalField u, crossDensityField u z⟫_ℝ =
      (⟪optimalField u, crossDensityField u z⟫_ℂ).re :=
    onePhonon_real_inner_eq_re
      (optimalField u) (crossDensityField u z)
  rw [← hreal] at h
  rw [real_inner_smul_right]
  change 2 * gradientInnerReal u z =
    2 * (2 * ⟪optimalField u, crossDensityField u z⟫_ℝ)
  linarith [h]

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

theorem normalized_energy_exact_quartic (u z : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (horth : ⟪u.val (MultiIndex.zero 1), z.val (MultiIndex.zero 1)⟫_ℝ = 0) :
    electronEnergy (normalizedTangent u z 1) - massEnergy 1 =
      (electronVariationQuadratic u z -
        3 * massEnergy 1 * ‖z.val (MultiIndex.zero 1)‖ ^ 2 +
        2 * ‖z.val (MultiIndex.zero 1)‖ ^ 2 * gradientInnerReal u z -
        4 * ⟪crossDensityField u z, optimalField z⟫_ℝ +
        ‖z.val (MultiIndex.zero 1)‖ ^ 2 * gradientNorm z ^ 2 -
        ‖optimalField z‖ ^ 2 -
        massEnergy 1 * ‖z.val (MultiIndex.zero 1)‖ ^ 4) /
        (1 + ‖z.val (MultiIndex.zero 1)‖ ^ 2) ^ 2 := by
  rw [normalizedTangent_energy, electronEnergy_real_quartic]
  simp only [one_pow, one_smul, mul_one]
  rw [henergy, minimizer_tangent_linear_zero u z hmass henergy horth,
    gradientNorm_add_sq,
    minimizer_kinetic_energy u hmass henergy]
  simp only [mul_zero, add_zero]
  have hden : 1 + ‖z.val (MultiIndex.zero 1)‖ ^ 2 ≠ 0 := by positivity
  field_simp [hden]
  ring

end StrongCoupling.Pekar

end

section

open MeasureTheory
namespace StrongCoupling.Pekar

lemma quartic_mass_sq_le (z : WeakSpace 1) :
    ‖z.val (MultiIndex.zero 1)‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [firstOrder_norm_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma quartic_gradient_sq_le (z : WeakSpace 1) :
    gradientNorm z ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [firstOrder_norm_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

lemma quartic_density_norm_le (z : WeakSpace 1) :
    ‖optimalField z‖ ≤ densityMapConstant * ‖z‖ ^ 2 :=
  norm_optimalField_le_quadratic z

end StrongCoupling.Pekar

end

section

namespace StrongCoupling.Pekar

lemma normalization_error_identity (s q r : ℝ) (hs : 0 ≤ s) :
    (q + r) / (1 + s) ^ 2 - q =
      (r - q * (2 * s + s ^ 2)) / (1 + s) ^ 2 := by
  have hd : 1 + s ≠ 0 := by positivity
  field_simp [hd]
  ring

lemma normalization_factor_error_le (s : ℝ) (hs : 0 ≤ s) :
    (2 * s + s ^ 2) / (1 + s) ^ 2 ≤ 3 * s := by
  have hd : 0 < (1 + s) ^ 2 := by positivity
  apply (div_le_iff₀ hd).mpr
  nlinarith [sq_nonneg s, pow_nonneg hs 3]

lemma normalization_error_abs_le (s q r : ℝ)
    (hs : 0 ≤ s) (hsmall : s ≤ 1) :
    |(q + r) / (1 + s) ^ 2 - q| ≤ |r| + 3 * s * |q| := by
  rw [normalization_error_identity s q r hs, abs_div]
  have hdpos : 0 < (1 + s) ^ 2 := by positivity
  rw [abs_of_pos hdpos]
  have hdone : 1 ≤ (1 + s) ^ 2 := by nlinarith [sq_nonneg s]
  have hkpos : 0 ≤ 2 * s + s ^ 2 := by positivity
  have hkle : 2 * s + s ^ 2 ≤ 3 * s := by
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hsmall)]
  have hdiv : |r - q * (2 * s + s ^ 2)| / (1 + s) ^ 2 ≤
      |r - q * (2 * s + s ^ 2)| := by
    apply (div_le_iff₀ hdpos).mpr
    exact le_mul_of_one_le_right (abs_nonneg _) hdone
  calc
    _ ≤ |r - q * (2 * s + s ^ 2)| := hdiv
    _ ≤ |r| + |q * (2 * s + s ^ 2)| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        (abs_add_le r (-(q * (2 * s + s ^ 2))))
    _ = |r| + |q| * (2 * s + s ^ 2) := by rw [abs_mul, abs_of_nonneg hkpos]
    _ ≤ |r| + |q| * (3 * s) := add_le_add_right
      (mul_le_mul_of_nonneg_left hkle (abs_nonneg q)) |r|
    _ = _ := by ring

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped InnerProductSpace ENNReal
namespace StrongCoupling.Pekar

local instance instExpansionLeThree : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩

lemma quartic_gradient_inner_abs_le (u z : WeakSpace 1) :
    |gradientInnerReal u z| ≤ gradientNorm u * ‖z‖ := by
  rw [gradientInnerReal_eq_gradientCLM]
  calc
    |(⟪gradientMap u, gradientMap z⟫_ℂ).re| ≤
        ‖⟪gradientMap u, gradientMap z⟫_ℂ‖ :=
      Complex.abs_re_le_norm _
    _ ≤ ‖gradientMap u‖ * ‖gradientMap z‖ :=
      norm_inner_le_norm (𝕜 := ℂ) _ _
    _ = gradientNorm u * gradientNorm z := by
      rw [gradientMap_norm, gradientMap_norm]
    _ ≤ gradientNorm u * ‖z‖ :=
      mul_le_mul_of_nonneg_left (by
        nlinarith [quartic_gradient_sq_le z, norm_nonneg z,
          show 0 ≤ gradientNorm z by unfold gradientNorm; positivity])
        (by unfold gradientNorm; positivity)

lemma quartic_cross_norm_le (u z : WeakSpace 1) :
    ‖crossDensityField u z‖ ≤
      (4 / Real.sqrt 3) * ‖toLpThree u‖ * ‖z‖ := by
  have hzero : ‖z.val (MultiIndex.zero 1)‖ ≤ ‖z‖ := by
    nlinarith [quartic_mass_sq_le z, norm_nonneg z,
      norm_nonneg (z.val (MultiIndex.zero 1))]
  calc
    _ ≤ (4 / Real.sqrt 3) * ‖toLpThree u‖ *
        ‖z.val (MultiIndex.zero 1)‖ :=
      crossDensityField_norm_le_three_two u z
    _ ≤ (4 / Real.sqrt 3) * ‖toLpThree u‖ * ‖z‖ :=
      mul_le_mul_of_nonneg_left hzero
        (mul_nonneg (by positivity) (norm_nonneg (toLpThree u)))

end StrongCoupling.Pekar

end

section

namespace StrongCoupling.Pekar

lemma quartic_scalar_remainder (s t q r C₀ C_Q : ℝ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (ht1 : t ≤ 1) (hst : s ≤ t ^ 2)
    (hC_Q : 0 ≤ C_Q)
    (hq : |q| ≤ C_Q * t ^ 2) (hr : |r| ≤ C₀ * t ^ 3) :
    |(q + r) / (1 + s) ^ 2 - q| ≤ (C₀ + 3 * C_Q) * t ^ 3 := by
  have hs1 : s ≤ 1 := by nlinarith [sq_nonneg (1 - t)]
  have hnorm := normalization_error_abs_le s q r hs hs1
  have hqnonneg : 0 ≤ |q| := abs_nonneg q
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  have hsq : s * |q| ≤ t ^ 2 * (C_Q * t ^ 2) :=
    (mul_le_mul_of_nonneg_right hst hqnonneg).trans
      (mul_le_mul_of_nonneg_left hq ht2)
  have ht4 : t ^ 4 ≤ t ^ 3 := by
    nlinarith [mul_nonneg (pow_nonneg ht 3) (sub_nonneg.mpr ht1)]
  have hprod : s * |q| ≤ C_Q * t ^ 3 := by
    calc
      _ ≤ t ^ 2 * (C_Q * t ^ 2) := hsq
      _ = C_Q * t ^ 4 := by ring
      _ ≤ C_Q * t ^ 3 := mul_le_mul_of_nonneg_left ht4 hC_Q
  nlinarith [hnorm, hr, hprod]

end StrongCoupling.Pekar

end
