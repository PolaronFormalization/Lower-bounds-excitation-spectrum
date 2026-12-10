module
public import StrongCoupling.Spatial.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

@[expose] public section
noncomputable section
open Filter Finset
open scoped Topology
namespace Spatial.Analysis

/-- Real three-dimensional response matrices, with the Euclidean operator norm. -/
abbrev ResponseOperator := Spatial.EuclideanSpace3 →L[ℝ] Spatial.EuclideanSpace3

/-- The inverse is selected by its geometric series, independently of any determinant choice. -/
def responseNeumannInverse (A : ResponseOperator) : ResponseOperator :=
  ∑' j : ℕ, (1 - A) ^ j

/-- The first `m` terms of the polynomial inverse approximants. -/
def responseNeumannPartial (A : ResponseOperator) (m : ℕ) : ResponseOperator :=
  ∑ j ∈ range m, (1 - A) ^ j

lemma response_defect_norm (A : ResponseOperator) (hA : ‖A - 1‖ ≤ (1 / 2 : ℝ)) :
    ‖1 - A‖ ≤ (1 / 2 : ℝ) := by
  simpa only [norm_sub_rev] using hA

lemma response_defect_norm_lt_one (A : ResponseOperator) (hA : ‖A - 1‖ ≤ (1 / 2 : ℝ)) :
    ‖1 - A‖ < 1 :=
  lt_of_le_of_lt (response_defect_norm A hA) (by norm_num)

lemma responseNeumann_hasSum (A : ResponseOperator) (hA : ‖A - 1‖ ≤ (1 / 2 : ℝ)) :
    HasSum (fun j : ℕ => (1 - A) ^ j) (responseNeumannInverse A) :=
  (summable_geometric_of_norm_lt_one (response_defect_norm_lt_one A hA)).hasSum

lemma responseNeumannPartial_tendsto (A : ResponseOperator)
    (hA : ‖A - 1‖ ≤ (1 / 2 : ℝ)) :
    Tendsto (responseNeumannPartial A) atTop (𝓝 (responseNeumannInverse A)) :=
  (responseNeumann_hasSum A hA).tendsto_sum_nat

/-- The inclusive partial sums converge to the represented inverse. -/
lemma responseNeumannPartial_succ_tendsto (A : ResponseOperator)
    (hA : ‖A - 1‖ ≤ (1 / 2 : ℝ)) :
    Tendsto (fun m => responseNeumannPartial A (m + 1)) atTop
      (𝓝 (responseNeumannInverse A)) :=
  (responseNeumannPartial_tendsto A hA).comp (tendsto_add_atTop_nat 1)

lemma response_mul_neumannInverse (A : ResponseOperator)
    (hA : ‖A - 1‖ ≤ (1 / 2 : ℝ)) :
    A * responseNeumannInverse A = 1 := by
  simpa only [sub_sub_cancel, responseNeumannInverse] using
    mul_neg_geom_series (1 - A) (response_defect_norm_lt_one A hA)

lemma response_neumannInverse_mul (A : ResponseOperator)
    (hA : ‖A - 1‖ ≤ (1 / 2 : ℝ)) :
    responseNeumannInverse A * A = 1 := by
  simpa only [sub_sub_cancel, responseNeumannInverse] using
    geom_series_mul_neg (1 - A) (response_defect_norm_lt_one A hA)

lemma response_defect_pow_bound (A : ResponseOperator)
    (hA : ‖A - 1‖ ≤ (1 / 2 : ℝ)) (j : ℕ) :
    ‖(1 - A) ^ j‖ ≤ 1 * (1 / 2 : ℝ) ^ j := by
  rw [one_mul]
  exact (norm_pow_le _ _).trans
    (pow_le_pow_left₀ (norm_nonneg _) (response_defect_norm A hA) j)

/-- A quantitative tail bound for every polynomial approximant. -/
lemma responseNeumannPartial_error (A : ResponseOperator)
    (hA : ‖A - 1‖ ≤ (1 / 2 : ℝ)) (m : ℕ) :
    ‖responseNeumannPartial A m - responseNeumannInverse A‖ ≤
      2 * (1 / 2 : ℝ) ^ m := by
  have h := norm_sub_le_of_geometric_bound_of_hasSum
    (show (1 / 2 : ℝ) < 1 by norm_num) (response_defect_pow_bound A hA)
    (responseNeumann_hasSum A hA) m
  simpa only [responseNeumannPartial] using (show
    ‖(∑ j ∈ range m, (1 - A) ^ j) - responseNeumannInverse A‖ ≤
      2 * (1 / 2 : ℝ) ^ m by convert h using 1; ring)

lemma responseNeumannInverse_norm (A : ResponseOperator)
    (hA : ‖A - 1‖ ≤ (1 / 2 : ℝ)) : ‖responseNeumannInverse A‖ ≤ 2 := by
  simpa [responseNeumannPartial] using responseNeumannPartial_error A hA 0

lemma responseNeumannPartial_succ_error (A : ResponseOperator)
    (hA : ‖A - 1‖ ≤ (1 / 2 : ℝ)) (m : ℕ) :
    ‖responseNeumannPartial A (m + 1) - responseNeumannInverse A‖ ≤
      2 * (1 / 2 : ℝ) ^ m := by
  apply (responseNeumannPartial_error A hA (m + 1)).trans
  rw [pow_succ]
  nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) m]

/-- Every finite inverse approximant is a continuous polynomial in the response operator. -/
lemma continuous_responseNeumannPartial (m : ℕ) :
    Continuous (fun A : ResponseOperator => responseNeumannPartial A m) := by
  unfold responseNeumannPartial
  fun_prop

/-- On the fixed norm region the inverse is Borel, as a pointwise limit of polynomials. -/
lemma measurable_responseNeumannInverse :
    Measurable (fun A : {A : ResponseOperator // ‖A - 1‖ ≤ (1 / 2 : ℝ)} =>
      responseNeumannInverse A.val) := by
  apply measurable_of_tendsto_metrizable
    (f := fun m A => responseNeumannPartial A.val m)
  · intro m
    exact ((continuous_responseNeumannPartial m).comp continuous_subtype_val).measurable
  · exact tendsto_pi_nhds.mpr (fun A => responseNeumannPartial_tendsto A.val A.property)

end Spatial.Analysis
