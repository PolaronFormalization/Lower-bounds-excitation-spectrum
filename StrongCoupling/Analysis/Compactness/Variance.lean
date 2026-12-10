module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic

/-!
# Variance as a double integral

On a finite measure space, the L² error from replacing a function by its average equals
the integral of its squared pairwise differences divided by twice the total mass.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace MeasureTheory
variable {α : Type*} [MeasurableSpace α]

/-- Both-coordinate squared differences are integrable on the product measure. -/
lemma integrable_norm_sub_sq_prod (μ : Measure α) [IsFiniteMeasure μ]
    {u : α → ℂ} (hu : MemLp u 2 μ) :
    Integrable (fun p : α × α => ‖u p.1 - u p.2‖ ^ 2) (μ.prod μ) :=
  ((hu.comp_fst μ).sub (hu.comp_snd μ)).integrable_norm_pow (by norm_num)

/-- Centering by the ordinary-integral average preserves square integrability. -/
lemma memLp_two_sub_average (μ : Measure α) [IsFiniteMeasure μ]
    {u : α → ℂ} (hu : MemLp u 2 μ) :
    MemLp (fun x => u x - ⨍ y, u y ∂μ) 2 μ :=
  hu.sub (memLp_const _)

/-- Variance identity for complex functions on a finite measure space of positive mass. -/
theorem integral_norm_sub_average_sq_eq_doubleIntegral
    (μ : Measure α) [IsFiniteMeasure μ] (hμ : 0 < μ.real univ)
    {u : α → ℂ} (hu : MemLp u 2 μ) :
    (∫ x, ‖u x - ⨍ y, u y ∂μ‖ ^ 2 ∂μ) =
      (2 * μ.real univ)⁻¹ * (∫ x, ∫ y, ‖u x - u y‖ ^ 2 ∂μ ∂μ) := by
  let v : α → ℂ := fun x => u x - ⨍ y, u y ∂μ
  have hv : MemLp v 2 μ := memLp_two_sub_average μ hu
  have hv1 : Integrable v μ := hv.integrable (by norm_num)
  have hvsq : Integrable (fun x => ‖v x‖ ^ 2) μ := hv.integrable_norm_pow (by norm_num)
  have hz : (∫ x, v x ∂μ) = 0 := integral_sub_average μ u
  have hslice (x : α) :
      (∫ y, ‖v x - v y‖ ^ 2 ∂μ) =
        μ.real univ * ‖v x‖ ^ 2 + ∫ y, ‖v y‖ ^ 2 ∂μ := by
    have hcross : Integrable (fun y => (2 : ℝ) * ⟪v x, v y⟫_ℝ) μ :=
      (hv1.const_inner (v x) (𝕜 := ℝ)).const_mul 2
    have hfirst : Integrable (fun y => ‖v x‖ ^ 2 - 2 * ⟪v x, v y⟫_ℝ) μ :=
      (integrable_const _).sub hcross
    calc
      (∫ y, ‖v x - v y‖ ^ 2 ∂μ) =
          ∫ y, (‖v x‖ ^ 2 - 2 * ⟪v x, v y⟫_ℝ) + ‖v y‖ ^ 2 ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun y => norm_sub_sq_real (v x) (v y))
      _ = _ := by
        rw [integral_add hfirst hvsq, integral_sub (integrable_const _) hcross,
          integral_const_mul, integral_inner hv1, hz, inner_zero_right]
        simp only [integral_const, smul_eq_mul, mul_zero, sub_zero]
  have hdiff (x y : α) : ‖u x - u y‖ ^ 2 = ‖v x - v y‖ ^ 2 := by
    have he : u x - u y = v x - v y := by dsimp [v]; abel
    rw [he]
  have hdouble : (∫ x, ∫ y, ‖u x - u y‖ ^ 2 ∂μ ∂μ) =
      (2 * μ.real univ) * (∫ x, ‖v x‖ ^ 2 ∂μ) := by
    simp_rw [hdiff, hslice]
    rw [integral_add (hvsq.const_mul (μ.real univ)) (integrable_const _),
      integral_const_mul, integral_const]
    simp only [smul_eq_mul]
    ring
  change (∫ x, ‖v x‖ ^ 2 ∂μ) = _
  rw [hdouble, ← mul_assoc, inv_mul_cancel₀ (mul_pos (by norm_num) hμ).ne', one_mul]

/-- Variance on a measurable domain of finite positive measure, with the mean
written as a normalized set integral. -/
theorem setIntegral_norm_sub_average_sq_eq_doubleIntegral
    (μ : Measure α) (C : Set α) [IsFiniteMeasure (μ.restrict C)]
    (hC : 0 < μ.real C) {u : α → ℂ} (hu : MemLp u 2 (μ.restrict C)) :
    (∫ x in C, ‖u x - (μ.real C)⁻¹ • (∫ y in C, u y ∂μ)‖ ^ 2 ∂μ) =
      (2 * μ.real C)⁻¹ * (∫ x in C, ∫ y in C, ‖u x - u y‖ ^ 2 ∂μ ∂μ) := by
  have hmass : 0 < (μ.restrict C).real univ := by
    simpa only [measureReal_restrict_apply_univ] using hC
  have he := integral_norm_sub_average_sq_eq_doubleIntegral (μ.restrict C) hmass hu
  simpa only [average_eq, measureReal_restrict_apply_univ] using he

end MeasureTheory
