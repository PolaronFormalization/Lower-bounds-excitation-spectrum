module

public import StrongCoupling.Analysis.Sobolev.Test
public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Star
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import StrongCoupling.Analysis.Sobolev.Identities
public import StrongCoupling.Analysis.Sobolev.Derivatives
public import StrongCoupling.Analysis.Sobolev.Scale

/-!
# The weak product rule with smooth coefficients

The L² operator is the bounded multiplier of PolaronLibrary. A conjugate coefficient
moves the derivative onto the test function.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace StrongCoupling.Analysis.Sobolev
namespace Test

/-- A smooth coefficient times a compact test is a test, even if the coefficient
itself has no compact support and is not bounded. -/
def mulSmooth (b : ℝ³ → ℂ) (hb : ContDiff ℝ ∞ b)
    (φ : Test) : Test :=
  ofFunction (fun x => b x * φ.val x) (hb.mul (φ.val.smooth (⊤ : ℕ∞))) φ.property.mul_left

@[simp] lemma mulSmooth_apply (b : ℝ³ → ℂ)
    (hb : ContDiff ℝ ∞ b) (φ : Test) (x : ℝ³) :
    (mulSmooth b hb φ).val x = b x * φ.val x := rfl

lemma coordinateDerivative_mulSmooth_apply (b : ℝ³ → ℂ)
    (hb : ContDiff ℝ ∞ b) (φ : Test) (j : Fin 3)
    (x : ℝ³) :
    (coordinateDerivative j (mulSmooth b hb φ)).val x =
      fderiv ℝ b x (axis j) * φ.val x +
        b x * (coordinateDerivative j φ).val x := by
  change fderiv ℝ (fun y => b y * φ.val y) x (axis j) = _
  rw [fderiv_fun_mul (hb.differentiable (by simp)).differentiableAt φ.val.differentiableAt]
  simp only [_root_.add_apply, _root_.smul_apply,
    smul_eq_mul, coordinateDerivative_apply]
  ring

/-- The test operation agrees with the maximal multiplier, using only
an explicit bound on the zeroth coefficient. -/
lemma toLp_mulSmooth (b : ℝ³ → ℂ) (hb : ContDiff ℝ ∞ b)
    {C : ℝ} (hC : ∀ᵐ x ∂(volume : Measure ℝ³), ‖b x‖ ≤ C)
    (φ : Test) :
    toLp 2 (mulSmooth b hb φ) = boundedMultiplier b hb.continuous.measurable hC (toLp 2 φ) := by
  apply Lp.ext
  filter_upwards [toLp_ae 2 (mulSmooth b hb φ), toLp_ae 2 φ,
    boundedMultiplier_ae b hb.continuous.measurable hC (toLp 2 φ)] with x hp hφ hm
  rw [hp, mulSmooth_apply, ← hm, hφ, smul_eq_mul]

lemma contDiff_star_coefficient (b : ℝ³ → ℂ)
    (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (fun x => star (b x)) := by
  simpa only [Function.comp_def, Complex.conjCLE_apply, starRingEnd_apply] using
    (Complex.conjCLE.contDiff.comp hb)

/-- Moving a complex coefficient into the first test slot conjugates it. -/
lemma inner_mulSmooth_star (b : ℝ³ → ℂ) (hb : ContDiff ℝ ∞ b)
    {C : ℝ} (hC : ∀ᵐ x ∂(volume : Measure ℝ³), ‖b x‖ ≤ C)
    (φ : Test) (u : L²₃) :
    ⟪toLp 2 (mulSmooth (fun x => star (b x)) (contDiff_star_coefficient b hb) φ), u⟫_ℂ =
      ⟪toLp 2 φ, boundedMultiplier b hb.continuous.measurable hC u⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [toLp_ae 2 (mulSmooth (fun x => star (b x))
      (contDiff_star_coefficient b hb) φ), toLp_ae 2 φ,
    boundedMultiplier_ae b hb.continuous.measurable hC u] with x hp hφ hm
  rw [hp, mulSmooth_apply, ← hm, hφ]
  change ⟪star (b x) • φ.val x, u x⟫_ℂ = ⟪φ.val x, b x • u x⟫_ℂ
  rw [inner_smul_left, inner_smul_right]
  simp only [starRingEnd_apply, star_star]

end Test
end StrongCoupling.Analysis.Sobolev

open MeasureTheory
open scoped ContDiff InnerProductSpace ENNReal
namespace StrongCoupling.Analysis.Sobolev

/-- The ordinary real coordinate derivative of a coefficient. -/
abbrev coordinateCoefficientDerivative (b : ℝ³ → ℂ) (j : Fin 3)
    (x : ℝ³) : ℂ := fderiv ℝ b x (axis j)

lemma contDiff_coordinateCoefficientDerivative (b : ℝ³ → ℂ)
    (hb : ContDiff ℝ ∞ b) (j : Fin 3) :
    ContDiff ℝ ∞ (coordinateCoefficientDerivative b j) :=
  (hb.fderiv_right (by simp)).clm_apply contDiff_const

namespace Test

lemma toLp_add (p : ℝ≥0∞) [Fact (1 ≤ p)] (φ ψ : Test) :
    toLp p (add φ ψ) = toLp p φ + toLp p ψ := by
  apply Lp.ext
  filter_upwards [toLp_ae p (add φ ψ), toLp_ae p φ, toLp_ae p ψ,
    Lp.coeFn_add (toLp p φ) (toLp p ψ)] with x hsum hφ hψ hadd
  rw [hsum, hadd, Pi.add_apply, hφ, hψ]
  rfl

/-- The conjugated coefficient product identity is an equality of compact tests. -/
lemma coordinateDerivative_mulSmooth_star (b : ℝ³ → ℂ)
    (hb : ContDiff ℝ ∞ b) (j : Fin 3) (φ : Test) :
    coordinateDerivative j (mulSmooth (fun x => star (b x)) (contDiff_star_coefficient b hb) φ) =
      add (mulSmooth (fun x => star (coordinateCoefficientDerivative b j x))
        (contDiff_star_coefficient _ (contDiff_coordinateCoefficientDerivative b hb j)) φ)
        (mulSmooth (fun x => star (b x)) (contDiff_star_coefficient b hb)
          (coordinateDerivative j φ)) := by
  apply Subtype.ext
  ext x
  simp only [coordinateDerivative_mulSmooth_apply, add_apply, mulSmooth_apply]
  rw [fderiv_star]
  rfl

end Test

/-- The weak product rule requires bounds on the coefficient and its chosen
coordinate derivative. Each product is a bounded multiplication operator. -/
theorem weak_coordinate_product_rule (j : Fin 3) (b : ℝ³ → ℂ)
    (hb : ContDiff ℝ ∞ b) {C D : ℝ}
    (hC : ∀ᵐ x ∂(volume : Measure ℝ³), ‖b x‖ ≤ C)
    (hD : ∀ᵐ x ∂(volume : Measure ℝ³),
      ‖coordinateCoefficientDerivative b j x‖ ≤ D)
    (u v : L²₃)
    (hweak : ∀ φ : Test,
      ⟪Test.toLp 2 φ, v⟫_ℂ =
        -⟪Test.toLp 2 (Test.coordinateDerivative j φ), u⟫_ℂ) :
    ∀ φ : Test,
      ⟪Test.toLp 2 φ,
        boundedMultiplier b hb.continuous.measurable hC v +
          boundedMultiplier (coordinateCoefficientDerivative b j)
            (contDiff_coordinateCoefficientDerivative b hb j).continuous.measurable hD u⟫_ℂ =
      -⟪Test.toLp 2 (Test.coordinateDerivative j φ),
        boundedMultiplier b hb.continuous.measurable hC u⟫_ℂ := by
  intro φ
  have h := hweak (Test.mulSmooth (fun x => star (b x))
    (Test.contDiff_star_coefficient b hb) φ)
  rw [Test.coordinateDerivative_mulSmooth_star b hb j φ,
    Test.toLp_add, inner_add_left,
    Test.inner_mulSmooth_star
      (coordinateCoefficientDerivative b j) (contDiff_coordinateCoefficientDerivative b hb j) hD φ u,
    Test.inner_mulSmooth_star b hb hC (Test.coordinateDerivative j φ) u,
    Test.inner_mulSmooth_star b hb hC φ v] at h
  rw [inner_add_right, h]
  ring

end StrongCoupling.Analysis.Sobolev

open scoped ContDiff

namespace ContDiff
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma orderedDirectionalDerivative_contDiff_infty {f : E → F} (hf : ContDiff ℝ ∞ f)
    (w : List E) : ContDiff ℝ ∞ (orderedDirectionalDerivative w f) := by
  induction w with
  | nil => exact hf
  | cons v w ih =>
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const
end ContDiff

namespace StrongCoupling.Analysis.Sobolev

/-- The smooth coefficient derivative in the fixed canonical word. -/
def coefficientDerivative {m : ℕ} (β : MultiIndex m)
    (b : ℝ³ → ℂ) : ℝ³ → ℂ :=
  coordinateWordDerivative β.word b

lemma contDiff_coefficientDerivative {m : ℕ} (β : MultiIndex m)
    {b : ℝ³ → ℂ} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (coefficientDerivative β b) :=
  hb.orderedDirectionalDerivative_contDiff_infty (β.word.map axis)

@[simp] lemma coefficientDerivative_zero (m : ℕ) (b : ℝ³ → ℂ) :
    coefficientDerivative (MultiIndex.zero m) b = b := by
  simp [coefficientDerivative, MultiIndex.zero, MultiIndex.word,
    coordinateWordDerivative, ContDiff.orderedDirectionalDerivative]

/-- Taking one further coordinate derivative agrees with incrementing its multiindex. -/
lemma coordinate_coefficientDerivative {m : ℕ} (β : MultiIndex m)
    {b : ℝ³ → ℂ} (hb : ContDiff ℝ ∞ b) (j : Fin 3)
    (horder : β.degree + 1 ≤ m) :
    coordinateCoefficientDerivative (coefficientDerivative β b) j =
      coefficientDerivative (β.increment j horder) b := by
  have hp : (β.increment j horder).word.Perm (j :: β.word) :=
    (β.word_increment_perm j horder).trans (by simp)
  have hf : ContDiff ℝ ((β.increment j horder).word.length : ℕ) b := hb.of_le (by simp)
  exact (coordinateWordDerivative_perm hp hf le_rfl).symm

/-- Bounds for cutoff coefficient derivatives, uniform in the radius,
with precisely the power required by their admitted order. -/
lemma spatialCutoff_coefficientDerivative_bound {m : ℕ} (β : MultiIndex m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R > 0, ∀ x : ℝ³,
      ‖coefficientDerivative β (fun y => (spatialCutoff R y : ℂ)) x‖ ≤
        C * (R⁻¹) ^ β.degree := by
  obtain ⟨C, hC, hb⟩ := spatialCutoff_complex_word_bound β.degree
  exact ⟨C, hC, fun R hR x => hb R hR β.word β.word_length x⟩

end StrongCoupling.Analysis.Sobolev
