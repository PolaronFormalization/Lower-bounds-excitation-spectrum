module

public import Froehlich.FormFactor.Integrability
public import MathPhys.Analysis.Measure.RadialTail

/-!
# Square-integrable ultraviolet tails

Dividing the high-momentum Fröhlich coefficient by the radius gives the
square-integrable tail `√α / ‖k‖²`. Its exact squared norm is `4π α / R`.
This estimate controls the high-momentum commutator form without treating
the uncut Fröhlich coefficient itself as an L² vector.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory
open scoped NNReal

namespace Froehlich

/-- The high-momentum coefficient divided by one power of momentum. -/
def tailFormFactor (α : ℝ≥0) (R : ℝ) (k : Fock.Momentum) : ℝ :=
  if R < ‖k‖ then Real.sqrt (α : ℝ) / ‖k‖ ^ 2 else 0

theorem tailFormFactor_measurable (α : ℝ≥0) (R : ℝ) :
    Measurable (tailFormFactor α R) := by
  unfold tailFormFactor
  exact Measurable.ite (measurableSet_lt measurable_const measurable_norm)
    (measurable_const.div (measurable_norm.pow_const 2)) measurable_const

private theorem tail_norm_sq_indicator (α : ℝ≥0) (R : ℝ) :
    (fun k : Fock.Momentum => ‖(tailFormFactor α R k : ℂ)‖ ^ 2) =
      (closedBall (0 : Fock.Momentum) R)ᶜ.indicator
        (fun k => (α : ℝ) * (‖k‖ ^ 4)⁻¹) := by
  funext k
  by_cases hk : R < ‖k‖
  · simp only [tailFormFactor, ite_eq_left hk, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, div_pow, ← pow_mul]
    simp [Set.indicator, hk, not_le, div_eq_mul_inv]
  · simp [tailFormFactor, hk, Set.indicator, not_le]

theorem tailFormFactor_memLp (α : ℝ≥0) {R : ℝ} (hR : 0 < R) :
    MemLp (fun k : Fock.Momentum => (tailFormFactor α R k : ℂ)) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm
    (Complex.continuous_ofReal.measurable.comp
      (tailFormFactor_measurable α R)).aestronglyMeasurable).mpr
  change Integrable (fun k : Fock.Momentum => ‖(tailFormFactor α R k : ℂ)‖ ^ 2) volume
  rw [tail_norm_sq_indicator]
  apply (integrable_indicator_iff measurableSet_closedBall.compl).mpr
  exact (MathPhys.integrableOn_compl_closedBall_inv_norm_pow_four
    (E := Fock.Momentum) (μ := volume) (by simp) hR).const_mul (α : ℝ)

theorem tailFormFactor_nonneg (α : ℝ≥0) (R : ℝ) (k : Fock.Momentum) :
    0 ≤ tailFormFactor α R k := by
  unfold tailFormFactor
  split_ifs <;> positivity

theorem tailFormFactor_real_memLp (α : ℝ≥0) {R : ℝ} (hR : 0 < R) :
    MemLp (tailFormFactor α R) 2 volume :=
  (tailFormFactor_memLp α hR).of_le (tailFormFactor_measurable α R).aestronglyMeasurable
    (Filter.Eventually.of_forall fun k => by simp)

/-- The radial ultraviolet tail as an actual one-phonon vector. -/
def tailL2 (α : ℝ≥0) (R : ℝ) (hR : 0 < R) : Fock.OneParticleSpace :=
  (tailFormFactor_memLp α hR).toLp _

theorem tailL2_ae (α : ℝ≥0) (R : ℝ) (hR : 0 < R) :
    tailL2 α R hR =ᵐ[volume] (fun k : Fock.Momentum => (tailFormFactor α R k : ℂ)) :=
  MemLp.coeFn_toLp _

/-- Exact ultraviolet decay of the radial tail. -/
theorem tailL2_norm_sq (α : ℝ≥0) (R : ℝ) (hR : 0 < R) :
    ‖tailL2 α R hR‖ ^ 2 = 4 * Real.pi * (α : ℝ) / R := by
  rw [MathPhys.L2.norm_sq (𝕜 := ℂ)]
  rw [integral_congr_ae ((tailL2_ae α R hR).mono
    fun k hk => congrArg (fun z : ℂ => ‖z‖ ^ 2) hk)]
  rw [tail_norm_sq_indicator, integral_indicator measurableSet_closedBall.compl,
    integral_const_mul, MathPhys.integral_compl_closedBall_inv_norm_pow_four (by simp) hR]
  simp only [Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one,
    one_pow, one_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
  ring

theorem tailFormFactor_sq_integral (α : ℝ≥0) (R : ℝ) (hR : 0 < R) :
    (∫ k, tailFormFactor α R k ^ 2) = 4 * Real.pi * (α : ℝ) / R := by
  rw [← tailL2_norm_sq α R hR, MathPhys.L2.norm_sq (𝕜 := ℂ)]
  apply integral_congr_ae
  filter_upwards [tailL2_ae α R hR] with k hk
  simp [hk, Complex.norm_real, Real.norm_eq_abs]

@[simp] theorem tailL2_zero (R : ℝ) (hR : 0 < R) : tailL2 0 R hR = 0 := by
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  simp [tailL2_norm_sq]

end Froehlich
