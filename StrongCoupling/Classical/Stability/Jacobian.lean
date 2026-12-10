module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.Analysis.Normed.Lp.Matrix
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Classical.Functional.FieldEnergy
public import StrongCoupling.Classical.Stability.Gram
public import StrongCoupling.Classical.Stability.Modulation

/-!
# Invertibility of the modulation Jacobian at the reference point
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

def modulationJacobian : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i k => modulationPairing
    (centeredMinimizer.val (MultiIndex.zero 1))
    (modulationGeneratorDerivative (Fin.cases none some i) (Fin.cases none some k))

lemma modulation_reference_option_hasDerivAt (i k : Option (Fin 3)) :
    HasDerivAt (fun t : ℝ => modulationComponent
      (centeredMinimizer.val (MultiIndex.zero 1)) i (modulationAxisPath k t))
      (modulationPairing (centeredMinimizer.val (MultiIndex.zero 1))
        (modulationGeneratorDerivative i k)) 0 := by
  have hd := modulation_generator_axis_hasDerivAt i k
  have h := (modulationPairing
    (centeredMinimizer.val (MultiIndex.zero 1))).hasFDerivAt.comp_hasDerivAt 0 hd
  exact h

private lemma modulation_option_linearization :
    (fun i k : Option (Fin 3) => modulationPairing
      (centeredMinimizer.val (MultiIndex.zero 1))
      (modulationGeneratorDerivative i k)) =
    (fun i k : Option (Fin 3) =>
      -(⟪(orbitGenerator k).val (MultiIndex.zero 1),
        (orbitGenerator i).val (MultiIndex.zero 1)⟫_ℂ).re) := by
  funext i k
  exact modulation_reference_linearization i k

theorem modulationJacobian_eq_neg_gram :
    modulationJacobian = -orbitGramMatrix := by
  have he := congrArg
    (fun f : Option (Fin 3) → Option (Fin 3) → ℝ =>
      fun i k : Fin 4 => f (Fin.cases none some i) (Fin.cases none some k))
    modulation_option_linearization
  change modulationJacobian =
    (fun i k : Fin 4 => -(⟪orbitGramVector k, orbitGramVector i⟫_ℂ).re) at he
  rw [he]
  ext i k
  change -(⟪orbitGramVector k, orbitGramVector i⟫_ℂ).re =
    -(⟪orbitGramVector i, orbitGramVector k⟫_ℂ).re
  exact congrArg Neg.neg
    (inner_re_symm (𝕜 := ℂ) (orbitGramVector k) (orbitGramVector i))

lemma orbitGramMatrix_isUnit : IsUnit orbitGramMatrix := by
  rw [orbitGramMatrix_eq_diagonal, Matrix.isUnit_diagonal]
  exact Pi.isUnit_iff.mpr
    (fun i => isUnit_iff_ne_zero.mpr (orbitGramDiagonal_pos i).ne')

lemma modulationJacobian_isUnit : IsUnit modulationJacobian := by
  rw [modulationJacobian_eq_neg_gram]
  exact orbitGramMatrix_isUnit.neg

theorem modulationJacobian_inverse_eq :
    modulationJacobian⁻¹ = -orbitGramMatrix⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [modulationJacobian_eq_neg_gram, neg_mul_neg]
  exact Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp orbitGramMatrix_isUnit)

theorem modulationJacobian_mul_inverse :
    modulationJacobian * modulationJacobian⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp modulationJacobian_isUnit)

theorem modulationJacobian_inverse_mul :
    modulationJacobian⁻¹ * modulationJacobian = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp modulationJacobian_isUnit)

theorem modulationJacobian_inverse_bound (x : EuclideanSpace ℝ (Fin 4)) :
    ‖WithLp.toLp 2 ((modulationJacobian⁻¹) *ᵥ x.ofLp)‖ ≤
      orbitGramLowerBound⁻¹ * ‖x‖ := by
  rw [modulationJacobian_inverse_eq, Matrix.neg_mulVec]
  have he : WithLp.toLp 2 (-(orbitGramMatrix⁻¹ *ᵥ x.ofLp)) =
      -(WithLp.toLp 2 (orbitGramMatrix⁻¹ *ᵥ x.ofLp) : EuclideanSpace ℝ (Fin 4)) := rfl
  rw [he, norm_neg]
  exact orbitGram_inverse_bound x

end StrongCoupling.Pekar

end

section

open scoped Matrix
namespace StrongCoupling.Pekar

def orbitGramInverseCLM : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (Matrix.toLpLin 2 2 (orbitGramMatrix⁻¹)).toContinuousLinearMap

@[simp] lemma orbitGramInverseCLM_apply (x : EuclideanSpace ℝ (Fin 4)) :
    orbitGramInverseCLM x = WithLp.toLp 2 (orbitGramMatrix⁻¹ *ᵥ x.ofLp) := rfl

private lemma gram_inverse_diagonal :
    orbitGramMatrix⁻¹ = Matrix.diagonal (fun i => (orbitGramDiagonal i)⁻¹) := by
  rw [orbitGramMatrix_eq_diagonal, Matrix.inv_diagonal]
  congr 1
  have hu : IsUnit orbitGramDiagonal := Pi.isUnit_iff.mpr
    (fun i => isUnit_iff_ne_zero.mpr (orbitGramDiagonal_pos i).ne')
  funext i
  have hh := congrFun (Ring.mul_inverse_cancel orbitGramDiagonal hu) i
  change orbitGramDiagonal i * (Ring.inverse orbitGramDiagonal) i = 1 at hh
  apply mul_left_cancel₀ (orbitGramDiagonal_pos i).ne'
  calc
    _ = 1 := hh
    _ = orbitGramDiagonal i * (orbitGramDiagonal i)⁻¹ :=
      (mul_inv_cancel₀ (orbitGramDiagonal_pos i).ne').symm

private lemma smallest_gram_coordinate :
    ∃ i : Fin 4, orbitGramDiagonal i = orbitGramLowerBound := by
  by_cases h : (1 : ℝ) ≤ gradientNorm centeredMinimizer ^ 2 / 3
  · refine ⟨0, ?_⟩
    change 1 = min 1 (gradientNorm centeredMinimizer ^ 2 / 3)
    exact (min_eq_left h).symm
  · refine ⟨1, ?_⟩
    change gradientNorm centeredMinimizer ^ 2 / 3 =
      min 1 (gradientNorm centeredMinimizer ^ 2 / 3)
    exact (min_eq_right (le_of_not_ge h)).symm

lemma orbitGramInverseCLM_axis (i : Fin 4) :
    orbitGramInverseCLM (EuclideanSpace.single i 1) =
      EuclideanSpace.single i (orbitGramDiagonal i)⁻¹ := by
  change WithLp.toLp 2 (orbitGramMatrix⁻¹ *ᵥ Pi.single i 1) = _
  rw [gram_inverse_diagonal, Matrix.diagonal_mulVec_single, mul_one]
  rfl

/-- The operator norm in terms of the positive scale m. -/
theorem orbitGramInverseCLM_norm :
    ‖orbitGramInverseCLM‖ = orbitGramLowerBound⁻¹ := by
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound orbitGramInverseCLM
      (inv_nonneg.mpr orbitGramLowerBound_pos.le)
      (fun x => orbitGram_inverse_bound x)
  · obtain ⟨i, hi⟩ := smallest_gram_coordinate
    have h := orbitGramInverseCLM.le_opNorm (EuclideanSpace.single i 1)
    rw [orbitGramInverseCLM_axis] at h
    simp only [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs,
      abs_one, mul_one] at h
    rw [hi, abs_of_pos (inv_pos.mpr orbitGramLowerBound_pos)] at h
    exact h

end StrongCoupling.Pekar

end
