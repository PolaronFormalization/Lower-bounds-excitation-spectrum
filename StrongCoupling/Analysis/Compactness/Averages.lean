module

public import StrongCoupling.Analysis.Compactness.Partition
public import StrongCoupling.Analysis.Sobolev.FiniteMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# The averaging map on a cubical partition

Each cell mean is a bounded linear functional. The piecewise constant approximation
belongs to the finite-dimensional span of the cell indicators and vanishes outside the
cube.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

open StrongCoupling.Analysis.Sobolev

open MeasureTheory Set Filter
namespace StrongCoupling.Analysis.Compactness

variable (a b : ℝ) (N : ℕ) (hab : a < b) (hN : 0 < N)
include hab hN

lemma isFiniteMeasure_cell (i : Fin 3 → Fin N) :
    IsFiniteMeasure ((volume : Measure ℝ³).restrict (cell a b N i)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_cell a b N hab hN i]
      exact ENNReal.ofReal_lt_top⟩

lemma real_volume_cell_pos (i : Fin 3 → Fin N) :
    0 < (volume : Measure ℝ³).real (cell a b N i) := by
  change 0 < ((volume : Measure ℝ³) (cell a b N i)).toReal
  rw [volume_cell a b N hab hN i, ENNReal.toReal_ofReal
    (pow_nonneg (mesh_pos a b N hab hN).le 3)]
  exact pow_pos (mesh_pos a b N hab hN) 3

/-- The global L² class of the cell indicator. -/
def cellIndicator (i : Fin 3 → Fin N) : L²₃ :=
  indicatorConstLp 2 (measurableSet_cell a b N i)
    (by rw [volume_cell a b N hab hN i]; exact ENNReal.ofReal_ne_top) (1 : ℂ)

lemma cellIndicator_ae (i : Fin 3 → Fin N) :
    cellIndicator a b N hab hN i =ᵐ[volume]
      (cell a b N i).indicator (fun _ => (1 : ℂ)) :=
  indicatorConstLp_coeFn

/-- Literal normalized ordinary cell integral, as a bounded functional. -/
def cellMean (i : Fin 3 → Fin N) : L²₃ →L[ℂ] ℂ := by
  let := isFiniteMeasure_cell a b N hab hN i
  exact ((volume : Measure ℝ³).real (cell a b N i))⁻¹ •
    Lp.setIntegralOfFiniteMeasure (volume : Measure ℝ³) 2 (by norm_num)
      (cell a b N i)

lemma cellMean_apply (i : Fin 3 → Fin N) (u : L²₃) :
    cellMean a b N hab hN i u =
      ((volume : Measure ℝ³).real (cell a b N i))⁻¹ •
        (∫ x in cell a b N i, u x) := by
  let := isFiniteMeasure_cell a b N hab hN i
  exact congrArg (fun z : ℂ =>
    ((volume : Measure ℝ³).real (cell a b N i))⁻¹ • z)
      (Lp.setIntegralOfFiniteMeasure_apply volume 2 (by norm_num) (cell a b N i) u)

/-- Finite sum of rank-one operators, with output in the global L² space. -/
def cellAverages : L²₃ →L[ℂ] L²₃ :=
  ∑ i : Fin 3 → Fin N,
    (ContinuousLinearMap.toSpanSingleton ℂ (cellIndicator a b N hab hN i)).comp
      (cellMean a b N hab hN i)

lemma cellAverages_apply (u : L²₃) :
    cellAverages a b N hab hN u = ∑ i : Fin 3 → Fin N,
      cellMean a b N hab hN i u • cellIndicator a b N hab hN i := by
  simp only [cellAverages, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply]

/-- Global AE agreement with the finite piecewise-constant function. -/
theorem cellAverages_ae (u : L²₃) :
    cellAverages a b N hab hN u =ᵐ[volume]
      fun x => ∑ i : Fin 3 → Fin N,
        (cell a b N i).indicator (fun _ => cellMean a b N hab hN i u) x := by
  have ht (i : Fin 3 → Fin N) :
      (cellMean a b N hab hN i u • cellIndicator a b N hab hN i :
        L²₃) =ᵐ[volume]
      (cell a b N i).indicator (fun _ => cellMean a b N hab hN i u) := by
    filter_upwards [Lp.coeFn_smul (cellMean a b N hab hN i u)
      (cellIndicator a b N hab hN i), cellIndicator_ae a b N hab hN i]
      with x hs he
    rw [hs]
    change cellMean a b N hab hN i u * cellIndicator a b N hab hN i x = _
    rw [he]
    by_cases hx : x ∈ cell a b N i
    · simp only [Set.indicator_of_mem hx, mul_one]
    · simp only [Set.indicator_of_notMem hx, mul_zero]
  have hall : ∀ᵐ x : ℝ³ ∂volume, ∀ i : Fin 3 → Fin N,
      (cellMean a b N hab hN i u • cellIndicator a b N hab hN i :
        L²₃) x =
        (cell a b N i).indicator (fun _ => cellMean a b N hab hN i u) x := by
    rw [ae_all_iff]
    intro i
    filter_upwards [ht i] with x hx
    exact hx
  rw [cellAverages_apply]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun i : Fin 3 → Fin N => cellMean a b N hab hN i u •
      cellIndicator a b N hab hN i), hall] with x hs hx
  rw [hs]
  exact Finset.sum_congr rfl (fun i _ => hx i)

/-- On each half-open cell the output equals that cell's mean. -/
theorem cellAverages_ae_cell (u : L²₃) (i : Fin 3 → Fin N) :
    ∀ᵐ x : ℝ³ ∂volume,
      x ∈ cell a b N i → cellAverages a b N hab hN u x =
        ((volume : Measure ℝ³).real (cell a b N i))⁻¹ •
          (∫ y in cell a b N i, u y) := by
  filter_upwards [cellAverages_ae a b N hab hN u] with x hx
  intro hxi
  rw [hx, ← cellMean_apply a b N hab hN]
  rw [Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hxi _
  · intro k _ hki
    have hxk : x ∉ cell a b N k := by
      intro hxk
      exact Set.disjoint_left.mp (pairwise_disjoint_cell a b N hab hN hki) hxk hxi
    exact Set.indicator_of_notMem hxk _
  · simp

/-- Outside the outer half-open cube the global output vanishes. -/
theorem cellAverages_ae_outside (u : L²₃) :
    ∀ᵐ x : ℝ³ ∂volume,
      (¬ ∀ j : Fin 3, x j ∈ Ico a b) → cellAverages a b N hab hN u x = 0 := by
  filter_upwards [cellAverages_ae a b N hab hN u] with x hx
  intro hout
  rw [hx]
  apply Finset.sum_eq_zero
  intro i _
  apply Set.indicator_of_notMem
  intro hxi
  apply hout
  change x ∈ {z : ℝ³ | ∀ j : Fin 3, z j ∈ Ico a b}
  rw [← iUnion_cell a b N hab hN]
  exact Set.mem_iUnion.mpr ⟨i, hxi⟩

/-- The finite-dimensional space containing the range. -/
def averageSpan : Submodule ℂ L²₃ :=
  Submodule.span ℂ (Set.range (cellIndicator a b N hab hN))

theorem finiteDimensional_averageSpan :
    FiniteDimensional ℂ (averageSpan a b N hab hN) :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

theorem cellAverages_mem_span (u : L²₃) :
    cellAverages a b N hab hN u ∈ averageSpan a b N hab hN := by
  rw [cellAverages_apply]
  apply Submodule.sum_mem
  intro i _
  exact (averageSpan a b N hab hN).smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)

theorem range_cellAverages_le_span :
    (cellAverages a b N hab hN).toLinearMap.range ≤ averageSpan a b N hab hN := by
  rintro _ ⟨u, rfl⟩
  exact cellAverages_mem_span a b N hab hN u

end StrongCoupling.Analysis.Compactness
