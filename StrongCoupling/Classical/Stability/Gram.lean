module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Classical.Functional.FieldEnergy
public import StrongCoupling.Classical.Functional.Virial
public import StrongCoupling.Classical.Hessian.Operator.Orthogonality

/-!
# Gram matrix of the symmetry generators
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz StrongCoupling.Pekar

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open scoped InnerProductSpace Matrix
namespace StrongCoupling.Pekar

def orbitGramVector (i : Fin 4) : L²₃ :=
  (orbitGenerator (Fin.cases none some i)).val (MultiIndex.zero 1)

def orbitGramMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => (⟪orbitGramVector i, orbitGramVector j⟫_ℂ).re

def orbitGramDiagonal (i : Fin 4) : ℝ :=
  Fin.cases 1 (fun _ => gradientNorm centeredMinimizer ^ 2 / 3) i

theorem orbitGramMatrix_eq_diagonal :
    orbitGramMatrix = Matrix.diagonal orbitGramDiagonal := by
  ext i j
  refine Fin.cases ?_ (fun k => ?_) i
  · refine Fin.cases ?_ (fun l => ?_) j
    · change (⟪(orbitGenerator none).val (MultiIndex.zero 1),
        (orbitGenerator none).val (MultiIndex.zero 1)⟫_ℂ).re = 1
      rw [inner_self_eq_norm_sq_to_K]
      change ((‖(orbitGenerator none).val (MultiIndex.zero 1)‖ : ℂ) ^ 2).re = 1
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
      exact orbitGenerator_phase_norm_sq
    · have ho : (0 : Fin 4) ≠ l.succ := by
        intro he
        have hv := congrArg Fin.val he
        change 0 = l.val + 1 at hv
        omega
      simpa [orbitGramMatrix, orbitGramVector, Matrix.diagonal, ho] using
        orbitGenerator_phase_spatial_real_inner l
  · refine Fin.cases ?_ (fun l => ?_) j
    · have hs : (⟪orbitGramVector k.succ, orbitGramVector 0⟫_ℂ).re =
          (⟪orbitGramVector 0, orbitGramVector k.succ⟫_ℂ).re :=
        inner_re_symm (𝕜 := ℂ) (orbitGramVector k.succ) (orbitGramVector 0)
      simpa [orbitGramMatrix, orbitGramVector, Matrix.diagonal,
        orbitGenerator_phase_spatial_real_inner] using hs
    · by_cases h : k = l
      · subst l
        rw [Matrix.diagonal_apply_eq]
        change (⟪(orbitSpatialGenerator k).val (MultiIndex.zero 1),
          (orbitSpatialGenerator k).val (MultiIndex.zero 1)⟫_ℂ).re =
            gradientNorm centeredMinimizer ^ 2 / 3
        rw [inner_self_eq_norm_sq_to_K]
        change ((‖(orbitSpatialGenerator k).val (MultiIndex.zero 1)‖ : ℂ) ^ 2).re =
          gradientNorm centeredMinimizer ^ 2 / 3
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
        exact orbitSpatialGenerator_norm_sq k
      · simpa [orbitGramMatrix, orbitGramVector, Matrix.diagonal, h] using
          congrArg Complex.re (orbitGenerator_spatial_inner_eq_zero h)

lemma orbitGramDiagonal_pos (i : Fin 4) : 0 < orbitGramDiagonal i := by
  have hT := minimizer_kinetic_energy centeredMinimizer
    centeredMinimizer_mass centeredMinimizer_energy
  have hn := massEnergy_one_neg
  refine Fin.cases (by norm_num [orbitGramDiagonal]) (fun j => ?_) i
  change 0 < gradientNorm centeredMinimizer ^ 2 / 3
  rw [hT]
  linarith

def orbitGramLowerBound : ℝ :=
  min 1 (gradientNorm centeredMinimizer ^ 2 / 3)

lemma orbitGramLowerBound_pos : 0 < orbitGramLowerBound := by
  have hd := orbitGramDiagonal_pos (1 : Fin 4)
  change 0 < gradientNorm centeredMinimizer ^ 2 / 3 at hd
  exact lt_min (by norm_num) hd

lemma orbitGramLowerBound_le (i : Fin 4) :
    orbitGramLowerBound ≤ orbitGramDiagonal i := by
  refine Fin.cases (min_le_left _ _) (fun j => min_le_right _ _) i

lemma orbitGramDiagonal_inv_le (i : Fin 4) :
    (orbitGramDiagonal i)⁻¹ ≤ orbitGramLowerBound⁻¹ :=
  (inv_le_inv₀ (orbitGramDiagonal_pos i) orbitGramLowerBound_pos).mpr
    (orbitGramLowerBound_le i)

/-- The inverse estimate uses the Euclidean norm on the four parameters. -/
theorem orbitGram_inverse_bound (x : EuclideanSpace ℝ (Fin 4)) :
    ‖WithLp.toLp 2 ((orbitGramMatrix⁻¹) *ᵥ x.ofLp)‖ ≤
      orbitGramLowerBound⁻¹ * ‖x‖ := by
  rw [orbitGramMatrix_eq_diagonal, Matrix.inv_diagonal]
  have hu : IsUnit orbitGramDiagonal := Pi.isUnit_iff.mpr
    (fun i => isUnit_iff_ne_zero.mpr (orbitGramDiagonal_pos i).ne')
  have hinv : Ring.inverse orbitGramDiagonal =
      (fun i => (orbitGramDiagonal i)⁻¹) := by
    funext i
    have hh := congrFun (Ring.mul_inverse_cancel orbitGramDiagonal hu) i
    change orbitGramDiagonal i * (Ring.inverse orbitGramDiagonal) i = 1 at hh
    apply mul_left_cancel₀ (orbitGramDiagonal_pos i).ne'
    calc
      _ = 1 := hh
      _ = orbitGramDiagonal i * (orbitGramDiagonal i)⁻¹ :=
        (mul_inv_cancel₀ (orbitGramDiagonal_pos i).ne').symm
  rw [hinv]
  have hv : (Matrix.diagonal (fun i => (orbitGramDiagonal i)⁻¹)) *ᵥ x.ofLp =
      (fun i => (orbitGramDiagonal i)⁻¹ * x i) := by
    funext i
    exact Matrix.mulVec_diagonal _ _ i
  rw [hv]
  have hb (i : Fin 4) : ‖(orbitGramDiagonal i)⁻¹ * x i‖ ≤
      orbitGramLowerBound⁻¹ * ‖x i‖ := by
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (orbitGramDiagonal_pos i))]
    exact mul_le_mul_of_nonneg_right (orbitGramDiagonal_inv_le i) (norm_nonneg _)
  have hs : ‖WithLp.toLp 2 (fun i => (orbitGramDiagonal i)⁻¹ * x i)‖ ^ 2 ≤
      (orbitGramLowerBound⁻¹ * ‖x‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hb i) 2
  have hp : 0 ≤ orbitGramLowerBound⁻¹ * ‖x‖ :=
    mul_nonneg (inv_nonneg.mpr orbitGramLowerBound_pos.le) (norm_nonneg _)
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun i => (orbitGramDiagonal i)⁻¹ * x i))]

end StrongCoupling.Pekar

end
