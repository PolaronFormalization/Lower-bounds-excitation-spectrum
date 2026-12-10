module

public import Froehlich.FormFactor.Cutoff
public import MathPhys.Analysis.Measure.Radial
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Square-integrable cutoff form factors

The ultraviolet cutoff coefficient belongs to the one-phonon Hilbert space.
Its exact squared norm is `4π α max Λ 0`, for the canonical normalization
`v_α(k) = √α / ‖k‖` and the closed cutoff ball. Nonpositive cutoff radii
give the zero vector, since the coefficient vanishes at the origin.

The uncut coefficient is not asserted to lie in L². These results concern
only the scalar coefficient and its L² equivalence class.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory
open scoped NNReal

namespace Froehlich

theorem formFactor_norm_sq (α : ℝ≥0) (k : Fock.Momentum) :
    ‖(formFactor α k : ℂ)‖ ^ 2 = (α : ℝ) / ‖k‖ ^ 2 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (formFactor_nonneg α k), formFactor_sq]

private theorem cutoff_norm_sq_indicator (α : ℝ≥0) (Λ : ℝ) :
    (fun k : Fock.Momentum => ‖(cutoffFormFactor α Λ k : ℂ)‖ ^ 2) =
      (closedBall (0 : Fock.Momentum) Λ).indicator (fun k => (α : ℝ) * (‖k‖ ^ 2)⁻¹) := by
  funext k
  by_cases hk : ‖k‖ ≤ Λ
  · simp [cutoffFormFactor, hk, Set.indicator, formFactor_sq, div_eq_mul_inv]
  · simp [cutoffFormFactor, hk, Set.indicator]

/-- Squared absolute value of the cutoff coefficient is integrable. -/
theorem cutoffFormFactor_sq_integrable (α : ℝ≥0) (Λ : ℝ) :
    Integrable (fun k : Fock.Momentum => ‖(cutoffFormFactor α Λ k : ℂ)‖ ^ 2) volume := by
  rw [cutoff_norm_sq_indicator]
  apply (integrable_indicator_iff measurableSet_closedBall).mpr
  change Integrable (fun k : Fock.Momentum => (α : ℝ) * (‖k‖ ^ 2)⁻¹)
    (volume.restrict (closedBall 0 Λ))
  have h := (MathPhys.integrableOn_closedBall_norm_rpow
    (E := Fock.Momentum) (μ := volume) (s := -2) (by norm_num) Λ).const_mul (α : ℝ)
  simpa only [Real.rpow_neg (norm_nonneg _), Real.rpow_ofNat] using h

/-- Every finite ultraviolet cutoff gives a square-integrable form factor. -/
theorem cutoffFormFactor_memLp (α : ℝ≥0) (Λ : ℝ) :
    MemLp (fun k : Fock.Momentum => (cutoffFormFactor α Λ k : ℂ)) 2 volume := by
  have hm : AEStronglyMeasurable
      (fun k : Fock.Momentum => (cutoffFormFactor α Λ k : ℂ)) volume :=
    (Complex.continuous_ofReal.measurable.comp
      (cutoffFormFactor_measurable α Λ)).aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq_norm hm).mpr (cutoffFormFactor_sq_integrable α Λ)

/-- The ultraviolet cutoff form factor as an element of the one-phonon space. -/
def cutoffL2 (α : ℝ≥0) (Λ : ℝ) : Fock.OneParticleSpace :=
  (cutoffFormFactor_memLp α Λ).toLp _

/-- The chosen L² representative agrees almost everywhere with the pointwise coefficient. -/
theorem cutoffL2_ae (α : ℝ≥0) (Λ : ℝ) :
    cutoffL2 α Λ =ᵐ[volume] (fun k : Fock.Momentum => (cutoffFormFactor α Λ k : ℂ)) :=
  MemLp.coeFn_toLp _

/-- Exact radial square integral, with no positivity assumption on the cutoff radius. -/
theorem cutoffFormFactor_sq_integral (α : ℝ≥0) (Λ : ℝ) :
    (∫ k : Fock.Momentum, ‖(cutoffFormFactor α Λ k : ℂ)‖ ^ 2) =
      4 * Real.pi * (α : ℝ) * max Λ 0 := by
  rw [cutoff_norm_sq_indicator, integral_indicator measurableSet_closedBall,
    integral_const_mul, MathPhys.integral_closedBall_inv_norm_sq (by simp)]
  simp only [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one,
    one_pow, one_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  ring

/-- The cutoff vector has the expected normalization `‖v_α,Λ‖² = 4π α max Λ 0`. -/
theorem cutoffL2_norm_sq (α : ℝ≥0) (Λ : ℝ) :
    ‖cutoffL2 α Λ‖ ^ 2 = 4 * Real.pi * (α : ℝ) * max Λ 0 := by
  rw [MathPhys.L2.norm_sq (𝕜 := ℂ)]
  exact (integral_congr_ae ((cutoffL2_ae α Λ).mono
    fun k hk => congrArg (fun z : ℂ => ‖z‖ ^ 2) hk)).trans
      (cutoffFormFactor_sq_integral α Λ)

@[simp] theorem cutoffL2_zero (Λ : ℝ) : cutoffL2 0 Λ = 0 := by
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  simp [cutoffL2_norm_sq]

/-- A nonpositive cutoff radius gives the zero one-phonon vector. -/
theorem cutoffL2_eq_zero_of_nonpos (α : ℝ≥0) {Λ : ℝ} (hΛ : Λ ≤ 0) :
    cutoffL2 α Λ = 0 := by
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [cutoffL2_norm_sq, max_eq_right hΛ, mul_zero]

end Froehlich
