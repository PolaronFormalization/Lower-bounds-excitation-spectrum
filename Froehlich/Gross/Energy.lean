module

public import Froehlich.Gross.Integrability

/-!
# The scalar energy in the Gross transformation

The scalar term is the integral of `b² + 2vb`, where `v` is the Fröhlich
coefficient and `b` its high-momentum dressing. Both summands are integrable
at every positive dressing cutoff. An explicit radial majorant controls
the integral without pairing the non-L² function `v` as a Hilbert vector.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Froehlich.Gross

theorem formFactor_mul_coefficient_bound (α : ℝ≥0) (K : ℝ) (k : Fock.Momentum) :
    |formFactor α k * coefficient α K k| ≤ tailFormFactor α K k ^ 2 := by
  by_cases hk : K < ‖k‖
  · by_cases hz : ‖k‖ = 0
    · simp [coefficient, formFactor, tailFormFactor, hz]
    have hr : 0 < ‖k‖ := lt_of_le_of_ne (norm_nonneg k) (Ne.symm hz)
    have hd : 0 < 1 + ‖k‖ ^ 2 := by positivity
    simp only [coefficient, ite_eq_left hk, abs_mul, abs_div, abs_neg,
      abs_of_nonneg (formFactor_nonneg α k), abs_of_pos hd]
    calc
      formFactor α k * (formFactor α k / (1 + ‖k‖ ^ 2)) =
          formFactor α k ^ 2 / (1 + ‖k‖ ^ 2) := by ring
      _ ≤ formFactor α k ^ 2 / ‖k‖ ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hr) (by linarith)
      _ = tailFormFactor α K k ^ 2 := by
        simp only [formFactor, tailFormFactor, ite_eq_left hk]
        ring
  · simp [coefficient, tailFormFactor, hk]

/-- The pointwise scalar term produced by the displacement. -/
def energyDensity (α : ℝ≥0) (K : ℝ) (k : Fock.Momentum) : ℝ :=
  coefficient α K k ^ 2 + 2 * (formFactor α k * coefficient α K k)

theorem energyDensity_measurable (α : ℝ≥0) (K : ℝ) :
    Measurable (energyDensity α K) :=
  (coefficient_measurable α K).pow_const 2 |>.add
    (measurable_const.mul ((formFactor_measurable α).mul (coefficient_measurable α K)))

theorem energyDensity_bound (α : ℝ≥0) (K : ℝ) (k : Fock.Momentum) :
    ‖energyDensity α K k‖ ≤ 3 * tailFormFactor α K k ^ 2 := by
  have hb : coefficient α K k ^ 2 ≤ tailFormFactor α K k ^ 2 := by
    simpa only [sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _) (coefficient_abs_le_tail α K k) 2
  have hc := formFactor_mul_coefficient_bound α K k
  calc
    _ ≤ ‖coefficient α K k ^ 2‖ + ‖2 * (formFactor α k * coefficient α K k)‖ := norm_add_le _ _
    _ = coefficient α K k ^ 2 + 2 * |formFactor α k * coefficient α K k| := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_mul, Real.norm_of_nonneg (by norm_num)]
      rfl
    _ ≤ _ := by linarith

theorem energyDensity_integrable (α : ℝ≥0) (K : ℝ) (hK : 0 < K) :
    Integrable (energyDensity α K) volume := by
  have hi := (memLp_two_iff_integrable_sq
    (tailFormFactor_measurable α K).aestronglyMeasurable).mp (tailFormFactor_real_memLp α hK)
  exact (hi.const_mul 3).mono' (energyDensity_measurable α K).aestronglyMeasurable
    (Filter.Eventually.of_forall (energyDensity_bound α K))

/-- The finite scalar energy term in the infinite-cutoff Gross transformation. -/
def energyShift (α : ℝ≥0) (K : ℝ) : ℝ := ∫ k, energyDensity α K k

theorem energyShift_bound (α : ℝ≥0) (K : ℝ) (hK : 0 < K) :
    |energyShift α K| ≤ 12 * Real.pi * (α : ℝ) / K := by
  have hi := (memLp_two_iff_integrable_sq
    (tailFormFactor_measurable α K).aestronglyMeasurable).mp (tailFormFactor_real_memLp α hK)
  calc
    _ ≤ ∫ k, ‖energyDensity α K k‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ k, 3 * tailFormFactor α K k ^ 2 := integral_mono
      (energyDensity_integrable α K hK).norm (hi.const_mul 3) (energyDensity_bound α K)
    _ = _ := by rw [integral_const_mul, tailFormFactor_sq_integral α K hK]; ring

@[simp] theorem energyShift_zero (K : ℝ) : energyShift 0 K = 0 := by
  simp [energyShift, energyDensity]

end Froehlich.Gross
