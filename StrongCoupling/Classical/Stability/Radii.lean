module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Classical.Functional.FieldEnergy
public import StrongCoupling.Classical.Stability.DerivativeBounds
public import StrongCoupling.Classical.Stability.Jacobian

/-!
# Explicit neighborhoods where the Jacobian stays close to its reference value
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz StrongCoupling.Pekar

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open scoped Matrix
namespace StrongCoupling.Pekar

def modulationRadius : ℝ :=
  min 1 (orbitGramLowerBound / (4 * (modulationB + 1)))

def modulationInputRadius : ℝ :=
  min 1 (min (orbitGramLowerBound / (4 * (modulationA + 1)))
    (orbitGramLowerBound * modulationRadius / (2 * (modulationInputBound + 1))))

lemma modulationRadius_pos : 0 < modulationRadius := by
  have hm := orbitGramLowerBound_pos
  have hB := modulationB_nonneg
  unfold modulationRadius
  apply lt_min (by norm_num)
  positivity

lemma modulationInputRadius_pos : 0 < modulationInputRadius := by
  have hm := orbitGramLowerBound_pos
  have hr := modulationRadius_pos
  have hA := modulationA_nonneg
  have hL := modulationInputBound_nonneg
  unfold modulationInputRadius
  apply lt_min (by norm_num)
  apply lt_min <;> positivity

lemma modulation_radius_B_bound :
    modulationB * modulationRadius ≤ orbitGramLowerBound / 4 := by
  have hB := modulationB_nonneg
  have hr := modulationRadius_pos
  have hp : 0 < 4 * (modulationB + 1) := by positivity
  have h := (le_div_iff₀ hp).mp (show modulationRadius ≤
    orbitGramLowerBound / (4 * (modulationB + 1)) from min_le_right _ _)
  nlinarith

lemma modulation_input_radius_A_bound :
    modulationA * modulationInputRadius ≤ orbitGramLowerBound / 4 := by
  have hA := modulationA_nonneg
  have hd := modulationInputRadius_pos
  have hp : 0 < 4 * (modulationA + 1) := by positivity
  have hl : modulationInputRadius ≤ orbitGramLowerBound / (4 * (modulationA + 1)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have h := (le_div_iff₀ hp).mp hl
  nlinarith

theorem modulation_derivative_radius_bound :
    modulationA * modulationInputRadius +
      modulationB * modulationRadius ≤ orbitGramLowerBound / 2 := by
  linarith [modulation_input_radius_A_bound, modulation_radius_B_bound]

lemma modulation_input_radius_L0_bound :
    modulationInputBound * modulationInputRadius ≤
      orbitGramLowerBound * modulationRadius / 2 := by
  have hL := modulationInputBound_nonneg
  have hd := modulationInputRadius_pos
  have hp : 0 < 2 * (modulationInputBound + 1) := by positivity
  have hl : modulationInputRadius ≤ orbitGramLowerBound * modulationRadius /
      (2 * (modulationInputBound + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have h := (le_div_iff₀ hp).mp hl
  nlinarith

/-- The first vector in the explicitly prescribed fixed-point iteration. -/
def modulationFirstStep (u : L²₃) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (orbitGramMatrix⁻¹ *ᵥ (modulationMap u (0, 0)).ofLp)

theorem modulation_first_step_bound (u : L²₃)
    (hu : ‖u - centeredMinimizer.val (MultiIndex.zero 1)‖ ≤ modulationInputRadius) :
    ‖modulationFirstStep u‖ ≤ modulationRadius / 2 := by
  have hm := orbitGramLowerBound_pos
  calc
    _ ≤ orbitGramLowerBound⁻¹ * ‖modulationMap u (0, 0)‖ :=
      orbitGram_inverse_bound _
    _ ≤ orbitGramLowerBound⁻¹ * (modulationInputBound *
        ‖u - centeredMinimizer.val (MultiIndex.zero 1)‖) :=
      mul_le_mul_of_nonneg_left (modulationMap_reference_input_bound u) (inv_nonneg.mpr hm.le)
    _ ≤ orbitGramLowerBound⁻¹ * (modulationInputBound * modulationInputRadius) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu modulationInputBound_nonneg)
        (inv_nonneg.mpr hm.le)
    _ ≤ orbitGramLowerBound⁻¹ *
        (orbitGramLowerBound * modulationRadius / 2) :=
      mul_le_mul_of_nonneg_left modulation_input_radius_L0_bound (inv_nonneg.mpr hm.le)
    _ = _ := by field_simp [hm.ne']

end StrongCoupling.Pekar

end

section

open scoped Matrix
namespace StrongCoupling.Pekar

def modulationGramCLM : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (Matrix.toLpLin 2 2 orbitGramMatrix).toContinuousLinearMap

lemma modulationDerivativeMatrix_reference_zero :
    modulationDerivativeMatrix
      (centeredMinimizer.val (MultiIndex.zero 1)) (0, 0) = modulationJacobian := by
  funext i k
  change modulationPairing
    (centeredMinimizer.val (MultiIndex.zero 1))
    (orbitAction (0, 0) (modulationGeneratorDerivative
      (Fin.cases none some i) (Fin.cases none some k))) =
    modulationPairing (centeredMinimizer.val (MultiIndex.zero 1))
      (modulationGeneratorDerivative (Fin.cases none some i) (Fin.cases none some k))
  rw [orbitAction_zero]

lemma modulationEuclideanDerivative_reference_zero :
    modulationEuclideanDerivative
      (centeredMinimizer.val (MultiIndex.zero 1)) 0 = -modulationGramCLM := by
  apply ContinuousLinearMap.ext
  intro h
  apply WithLp.ofLp_injective 2
  funext i
  change (modulationDerivativeMatrix
    (centeredMinimizer.val (MultiIndex.zero 1)) (0, 0) *ᵥ h.ofLp) i =
    -(orbitGramMatrix *ᵥ h.ofLp) i
  rw [modulationDerivativeMatrix_reference_zero, modulationJacobian_eq_neg_gram,
    Matrix.neg_mulVec]
  rfl

private lemma derivative_difference_apply (u v : L²₃)
    (x z h : EuclideanSpace ℝ (Fin 4)) :
    (modulationEuclideanDerivative u x - modulationEuclideanDerivative v z) h =
      WithLp.toLp 2 ((modulationDerivativeMatrix u (modulationParameterCLM x) -
        modulationDerivativeMatrix v (modulationParameterCLM z)) *ᵥ h.ofLp) := by
  apply WithLp.ofLp_injective 2
  funext i
  change (modulationDerivativeMatrix u (modulationParameterCLM x) *ᵥ h.ofLp) i -
    (modulationDerivativeMatrix v (modulationParameterCLM z) *ᵥ h.ofLp) i = _
  rw [Matrix.sub_mulVec]
  rfl

theorem modulation_derivative_deviation_apply (u : L²₃)
    (x h : EuclideanSpace ℝ (Fin 4)) :
    ‖(modulationEuclideanDerivative u x + modulationGramCLM) h‖ ≤
      (modulationA * ‖u - centeredMinimizer.val (MultiIndex.zero 1)‖ +
        modulationB * ‖x‖) * ‖h‖ := by
  let ψ := centeredMinimizer.val (MultiIndex.zero 1)
  have ha : ‖(modulationEuclideanDerivative u x - modulationEuclideanDerivative ψ x) h‖ ≤
      modulationA * ‖u - ψ‖ * ‖h‖ := by
    rw [derivative_difference_apply]
    exact modulationDerivativeMatrix_input_bound u ψ (modulationParameterCLM x) h
  have hb : ‖(modulationEuclideanDerivative ψ x - modulationEuclideanDerivative ψ 0) h‖ ≤
      modulationB * ‖x‖ * ‖h‖ := by
    rw [derivative_difference_apply]
    have he := modulationDerivativeMatrix_parameter_bound
      (modulationParameterCLM x) (modulationParameterCLM 0) h
    rw [modulationParameterCLM_euclidean_distance, sub_zero] at he
    exact he
  have he : modulationEuclideanDerivative u x + modulationGramCLM =
      (modulationEuclideanDerivative u x - modulationEuclideanDerivative ψ x) +
        (modulationEuclideanDerivative ψ x - modulationEuclideanDerivative ψ 0) := by
    rw [modulationEuclideanDerivative_reference_zero]
    abel
  rw [he, add_apply]
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ modulationA * ‖u - ψ‖ * ‖h‖ + modulationB * ‖x‖ * ‖h‖ := add_le_add ha hb
    _ = _ := by ring

theorem modulation_derivative_deviation_bound (u : L²₃)
    (hu : ‖u - centeredMinimizer.val (MultiIndex.zero 1)‖ ≤ modulationInputRadius)
    (x : EuclideanSpace ℝ (Fin 4)) (hx : ‖x‖ ≤ modulationRadius) :
    ‖modulationEuclideanDerivative u x + modulationGramCLM‖ ≤
      orbitGramLowerBound / 2 := by
  refine ContinuousLinearMap.opNorm_le_bound
    (modulationEuclideanDerivative u x + modulationGramCLM)
    (div_nonneg orbitGramLowerBound_pos.le (by norm_num)) ?_
  intro h
  apply (modulation_derivative_deviation_apply u x h).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg h)
  exact (add_le_add (mul_le_mul_of_nonneg_left hu modulationA_nonneg)
    (mul_le_mul_of_nonneg_left hx modulationB_nonneg)).trans
      modulation_derivative_radius_bound

end StrongCoupling.Pekar

end
