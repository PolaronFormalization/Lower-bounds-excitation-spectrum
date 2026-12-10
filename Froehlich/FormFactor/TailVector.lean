module

public import Froehlich.FormFactor.Tail
public import MathPhys.Analysis.Measure.Multiplier

/-!
# Vector coefficients for the ultraviolet commutator

The three vector coefficients are `gⱼ(k) = 1_{‖k‖>R} √α kⱼ / ‖k‖³`.
They are L² vectors, and their contraction with momentum recovers the
high-momentum Fröhlich coefficient. The norm bounds tend to zero as the
splitting radius tends to infinity.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Froehlich

/-- A coordinate of the unit momentum direction, zero at the origin. -/
def momentumDirection (j : Fin 3) (k : Fock.Momentum) : ℂ := (k j / ‖k‖ : ℝ)

theorem momentumDirection_measurable (j : Fin 3) : Measurable (momentumDirection j) :=
  Complex.continuous_ofReal.measurable.comp
    ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) j).measurable.div
      measurable_norm)

theorem momentumDirection_norm_le (j : Fin 3) (k : Fock.Momentum) :
    ‖momentumDirection j k‖ ≤ 1 := by
  simp only [momentumDirection, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_nonneg (norm_nonneg k)]
  by_cases hk : ‖k‖ = 0
  · simp [hk]
  · apply (div_le_one (lt_of_le_of_ne (norm_nonneg k) (Ne.symm hk))).mpr
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le k j

/-- Pointwise vector tail coefficient. -/
def tailVectorFunction (α : ℝ≥0) (R : ℝ) (j : Fin 3) (k : Fock.Momentum) : ℂ :=
  momentumDirection j k * (tailFormFactor α R k : ℂ)

/-- The vector tail coefficient as an element of the one-phonon space. -/
def tailVector (α : ℝ≥0) (R : ℝ) (hR : 0 < R) (j : Fin 3) : Fock.OneParticleSpace :=
  MathPhys.L2.boundedMultiplier (momentumDirection j) (momentumDirection_measurable j)
    (Filter.Eventually.of_forall (momentumDirection_norm_le j)) (tailL2 α R hR)

@[simp] theorem tailVector_zero (R : ℝ) (hR : 0 < R) (j : Fin 3) :
    tailVector 0 R hR j = 0 := by simp [tailVector]

theorem tailVector_ae (α : ℝ≥0) (R : ℝ) (hR : 0 < R) (j : Fin 3) :
    tailVector α R hR j =ᵐ[volume] tailVectorFunction α R j := by
  filter_upwards [MathPhys.L2.boundedMultiplier_ae (momentumDirection j)
    (momentumDirection_measurable j)
    (Filter.Eventually.of_forall (momentumDirection_norm_le j)) (tailL2 α R hR),
    tailL2_ae α R hR] with k hk ht
  exact hk.symm.trans (congrArg (momentumDirection j k * ·) ht)

theorem tailVectorFunction_eq (α : ℝ≥0) (R : ℝ) (j : Fin 3) (k : Fock.Momentum) :
    tailVectorFunction α R j k =
      if R < ‖k‖ then ((Real.sqrt (α : ℝ) * k j / ‖k‖ ^ 3 : ℝ) : ℂ) else 0 := by
  by_cases hk : R < ‖k‖
  · simp only [tailVectorFunction, tailFormFactor, ite_eq_left hk, momentumDirection,
      ← Complex.ofReal_mul]
    congr 1
    ring
  · simp [tailVectorFunction, tailFormFactor, hk]

/-- Contracting the vector tail with momentum recovers the high-momentum coefficient. -/
theorem tailVector_momentum_sum (α : ℝ≥0) (R : ℝ) (hR : 0 < R) (k : Fock.Momentum) :
    (∑ j : Fin 3, (k j : ℂ) * tailVectorFunction α R j k) =
      (formFactor α k : ℂ) - (cutoffFormFactor α R k : ℂ) := by
  by_cases hk : R < ‖k‖
  · have hn : ‖k‖ ≠ 0 := ne_of_gt (hR.trans hk)
    simp only [tailVectorFunction_eq, ite_eq_left hk, cutoffFormFactor,
      ite_eq_right (not_le.mpr hk), Complex.ofReal_zero, sub_zero,
      ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    apply congrArg Complex.ofReal
    calc
      _ = Real.sqrt (α : ℝ) / ‖k‖ ^ 3 * ∑ j : Fin 3, (k j) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = Real.sqrt (α : ℝ) / ‖k‖ ^ 3 * ‖k‖ ^ 2 := by
        rw [← EuclideanSpace.real_norm_sq_eq]
      _ = formFactor α k := by unfold formFactor; field_simp [hn]
  · simp [tailVectorFunction_eq, hk, cutoffFormFactor, le_of_not_gt hk]

theorem tailVector_norm_le (α : ℝ≥0) (R : ℝ) (hR : 0 < R) (j : Fin 3) :
    ‖tailVector α R hR j‖ ≤ ‖tailL2 α R hR‖ := by
  let T : Fock.OneParticleSpace →L[ℂ] Fock.OneParticleSpace :=
    MathPhys.L2.boundedMultiplier (momentumDirection j) (momentumDirection_measurable j)
      (Filter.Eventually.of_forall (momentumDirection_norm_le j))
  have hT : ‖T‖ ≤ 1 := MathPhys.L2.boundedMultiplier_opNorm_le _ _ zero_le_one _
  exact (T.le_opNorm _).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hT (norm_nonneg _))

theorem tailVector_norm_sq_le (α : ℝ≥0) (R : ℝ) (hR : 0 < R) (j : Fin 3) :
    ‖tailVector α R hR j‖ ^ 2 ≤ 4 * Real.pi * (α : ℝ) / R := by
  rw [← tailL2_norm_sq α R hR]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (tailVector_norm_le α R hR j)

theorem tailVector_sum_norm_sq_le (α : ℝ≥0) (R : ℝ) (hR : 0 < R) :
    (∑ j : Fin 3, ‖tailVector α R hR j‖ ^ 2) ≤ 12 * Real.pi * (α : ℝ) / R := by
  calc
    _ ≤ ∑ _j : Fin 3, 4 * Real.pi * (α : ℝ) / R :=
      Finset.sum_le_sum (fun j _ => tailVector_norm_sq_le α R hR j)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; ring

end Froehlich
