module

public import StrongCoupling.Analysis.Spectral.DiagonalTrace

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Spectral.DiagonalTrace
public import StrongCoupling.Classical.Functional.Polarization
public import StrongCoupling.Classical.Hessian.Covariance
public import StrongCoupling.Classical.Hessian.Eigenbasis
public import StrongCoupling.Classical.Hessian.Operator.Definition
public import StrongCoupling.Classical.Hessian.Operator.Trace
public import StrongCoupling.Classical.Hessian.SquareRoot

/-!
# The trace formula for the Bogoliubov correction
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz StrongCoupling.Analysis.Spectral

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter
open scoped InnerProductSpace ENNReal

namespace StrongCoupling.Pekar
lemma orthonormalTrace_eq_hessianPositiveTrace
    (A : Lp ℝ 2 (volume : Measure ℝ³) →L[ℝ]
      Lp ℝ 2 (volume : Measure ℝ³)) :
    A.orthonormalTrace = hessianPositiveTrace A := rfl
private lemma eigenWeight_nonneg (i : Fin 3 ⊕ ℕ) : 0 ≤ hessianEigenvalueWeight i := by
  rcases i with j|n
  · exact zero_le_one
  · exact (internalHessianEigenvalue_pos n).le

private lemma eigenWeight_le_one (i : Fin 3 ⊕ ℕ) : hessianEigenvalueWeight i ≤ 1 := by
  rcases i with j|n
  · exact le_rfl
  · exact (internalHessianEigenvalue_lt_one n).le

/-- The full positive K diagonal, with three literal unit eigenvalues. -/
def hessianEigenvalueWeights (𝕜 : Type*) [RCLike 𝕜] : lp (fun _ : Fin 3 ⊕ ℕ => 𝕜) ∞ :=
  ⟨fun i => (hessianEigenvalueWeight i : 𝕜),memℓp_infty ⟨1,by
    rintro _ ⟨i,rfl⟩
    change ‖(hessianEigenvalueWeight i : 𝕜)‖ ≤ 1
    rw [RCLike.norm_ofReal,abs_of_nonneg (eigenWeight_nonneg i)]
    exact eigenWeight_le_one i⟩⟩

/-- The positive I−S diagonal, including the three translation contributions. -/
def hessianDefectWeight (i : Fin 3 ⊕ ℕ) : ℝ := 1-hessianRootWeight i

private lemma defectWeight_nonneg (i : Fin 3 ⊕ ℕ) : 0 ≤ hessianDefectWeight i :=
  sub_nonneg.mpr (hessianRootWeight_le_one i)

private lemma defectWeight_le_one (i : Fin 3 ⊕ ℕ) : hessianDefectWeight i ≤ 1 := by
  unfold hessianDefectWeight
  linarith [hessianRootWeight_nonneg i]

def hessianDefectWeights (𝕜 : Type*) [RCLike 𝕜] : lp (fun _ : Fin 3 ⊕ ℕ => 𝕜) ∞ :=
  ⟨fun i => (hessianDefectWeight i : 𝕜),memℓp_infty ⟨1,by
    rintro _ ⟨i,rfl⟩
    change ‖(hessianDefectWeight i : 𝕜)‖ ≤ 1
    rw [RCLike.norm_ofReal,abs_of_nonneg (defectWeight_nonneg i)]
    exact defectWeight_le_one i⟩⟩

private lemma translation_unit_hasSum : HasSum (fun _ : Fin 3 => (1 : ℝ)) 3 := by
  convert hasSum_fintype (fun _ : Fin 3 => (1 : ℝ)) using 1; norm_num

lemma hessianEigenvalueWeight_hasSum :
    HasSum hessianEigenvalueWeight (3+∑' n,internalHessianEigenvalue n) := by
  apply HasSum.sum
  · simpa only [Function.comp_def,hessianEigenvalueWeight,Sum.elim_inl] using translation_unit_hasSum
  · simpa only [Function.comp_def,hessianEigenvalueWeight,Sum.elim_inr] using
      internalHessianEigenvalue_summable.hasSum

lemma hessianDefectWeight_hasSum :
    HasSum hessianDefectWeight (3+∑' n,(1-internalModeFrequency n)) := by
  apply HasSum.sum
  · simpa only [Function.comp_def,hessianDefectWeight,hessianRootWeight,Sum.elim_inl,sub_zero] using
      translation_unit_hasSum
  · simpa only [Function.comp_def,hessianDefectWeight,hessianRootWeight,Sum.elim_inr] using
      internalModeFrequency_defect_summable.hasSum

lemma hessian_diagonal_operator :
    hessian = hessianRealBasis.weightedDiagonal (hessianEigenvalueWeights ℝ) := by
  apply hessianRealBasis.ext_on_hilbertBasis
  intro i
  rw [HilbertBasis.weightedDiagonal_basis]
  exact hessian_realBasis i

lemma complexHessian_diagonal :
    complexHessian = hessianComplexBasis.weightedDiagonal (hessianEigenvalueWeights ℂ) := by
  apply hessianComplexBasis.ext_on_hilbertBasis
  intro i
  rw [HilbertBasis.weightedDiagonal_basis]
  exact complexHessian_basis i

lemma realHessianDefect_diagonal :
    ContinuousLinearMap.id ℝ _-realHessianSquareRoot =
      hessianRealBasis.weightedDiagonal (hessianDefectWeights ℝ) := by
  apply hessianRealBasis.ext_on_hilbertBasis
  intro i
  rw [sub_apply,ContinuousLinearMap.id_apply,
    realHessianSquareRoot_basis,HilbertBasis.weightedDiagonal_basis]
  change _ = (1-hessianRootWeight i) • hessianRealBasis i
  rw [sub_smul,one_smul]

lemma complexHessianDefect_diagonal :
    ContinuousLinearMap.id ℂ _-complexHessianSquareRoot =
      hessianComplexBasis.weightedDiagonal (hessianDefectWeights ℂ) := by
  apply hessianComplexBasis.ext_on_hilbertBasis
  intro i
  rw [sub_apply,ContinuousLinearMap.id_apply,
    complexHessianSquareRoot_basis,HilbertBasis.weightedDiagonal_basis]
  change _ = ((1-hessianRootWeight i : ℝ) : ℂ) • hessianComplexBasis i
  rw [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]

theorem hessian_orthonormalTrace :
    hessianPositiveTrace hessian = ENNReal.ofReal (3+∑' n,internalHessianEigenvalue n) := by
  change hessian.orthonormalTrace = _
  rw [hessian_diagonal_operator,
    hessianRealBasis.weightedDiagonal_orthonormalTrace (hessianEigenvalueWeights ℝ)
      hessianEigenvalueWeight (fun _ => rfl) eigenWeight_nonneg
      hessianEigenvalueWeight_hasSum.summable,hessianEigenvalueWeight_hasSum.tsum_eq]

theorem complexHessian_orthonormalTrace :
    complexHessian.orthonormalTrace = ENNReal.ofReal (3+∑' n,internalHessianEigenvalue n) := by
  rw [complexHessian_diagonal,
    hessianComplexBasis.weightedDiagonal_orthonormalTrace (hessianEigenvalueWeights ℂ)
      hessianEigenvalueWeight (fun _ => rfl) eigenWeight_nonneg
      hessianEigenvalueWeight_hasSum.summable,hessianEigenvalueWeight_hasSum.tsum_eq]

lemma realHessianDefect_positive : (ContinuousLinearMap.id ℝ _-realHessianSquareRoot).IsPositive := by
  rw [realHessianDefect_diagonal]
  exact hessianRealBasis.weightedDiagonal_positive (hessianDefectWeights ℝ)
    hessianDefectWeight (fun _ => rfl) defectWeight_nonneg

lemma complexHessianDefect_positive : (ContinuousLinearMap.id ℂ _-complexHessianSquareRoot).IsPositive := by
  rw [complexHessianDefect_diagonal]
  exact hessianComplexBasis.weightedDiagonal_positive (hessianDefectWeights ℂ)
    hessianDefectWeight (fun _ => rfl) defectWeight_nonneg

theorem realHessianDefect_orthonormalTrace :
    (ContinuousLinearMap.id ℝ _-realHessianSquareRoot).orthonormalTrace =
      ENNReal.ofReal (3+∑' n,(1-internalModeFrequency n)) := by
  rw [realHessianDefect_diagonal,
    hessianRealBasis.weightedDiagonal_orthonormalTrace (hessianDefectWeights ℝ)
      hessianDefectWeight (fun _ => rfl) defectWeight_nonneg
      hessianDefectWeight_hasSum.summable,hessianDefectWeight_hasSum.tsum_eq]

theorem complexHessianDefect_orthonormalTrace :
    (ContinuousLinearMap.id ℂ _-complexHessianSquareRoot).orthonormalTrace =
      ENNReal.ofReal (3+∑' n,(1-internalModeFrequency n)) := by
  rw [complexHessianDefect_diagonal,
    hessianComplexBasis.weightedDiagonal_orthonormalTrace (hessianDefectWeights ℂ)
      hessianDefectWeight (fun _ => rfl) defectWeight_nonneg
      hessianDefectWeight_hasSum.summable,hessianDefectWeight_hasSum.tsum_eq]

lemma hessianDefect_series_le :
    (∑' n,(1-internalModeFrequency n)) ≤ ∑' n,internalHessianEigenvalue n :=
  Summable.tsum_le_tsum (fun n => (internalModeFrequency_defect_bound n).2)
    internalModeFrequency_defect_summable internalHessianEigenvalue_summable

lemma realHessianDefect_trace_le :
    (ContinuousLinearMap.id ℝ _-realHessianSquareRoot).orthonormalTrace ≤ hessianPositiveTrace hessian := by
  rw [realHessianDefect_orthonormalTrace,hessian_orthonormalTrace]
  exact ENNReal.ofReal_le_ofReal (add_le_add_right hessianDefect_series_le 3)

lemma complexHessianDefect_trace_le :
    (ContinuousLinearMap.id ℂ _-complexHessianSquareRoot).orthonormalTrace ≤ complexHessian.orthonormalTrace := by
  rw [complexHessianDefect_orthonormalTrace,complexHessian_orthonormalTrace]
  exact ENNReal.ofReal_le_ofReal (add_le_add_right hessianDefect_series_le 3)

lemma hessian_positive_traces_finite :
    hessianPositiveTrace hessian ≠ ⊤ ∧ complexHessian.orthonormalTrace ≠ ⊤ ∧
    (ContinuousLinearMap.id ℝ _-realHessianSquareRoot).orthonormalTrace ≠ ⊤ ∧
    (ContinuousLinearMap.id ℂ _-complexHessianSquareRoot).orthonormalTrace ≠ ⊤ := by
  simp only [hessian_orthonormalTrace,complexHessian_orthonormalTrace,
    realHessianDefect_orthonormalTrace,complexHessianDefect_orthonormalTrace]
  exact ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩

lemma internalModeFrequency_shift_summable : Summable (fun n => internalModeFrequency n-1) := by
  simpa only [neg_sub] using internalModeFrequency_defect_summable.neg

/-- The Bogoliubov correction, defined by the trace of the field defect. -/
def bogoliubovCorrection : ℝ :=
  -(1/2 : ℝ) * ((ContinuousLinearMap.id ℂ _-complexHessianSquareRoot).orthonormalTrace).toReal

/-- Source c_Bog=−3/2+(1/2)Σ(ν_j−1), with the same three translation modes. -/
theorem bogoliubovCorrection_eq_series :
    bogoliubovCorrection = -3/2+(1/2 : ℝ)*∑' n,(internalModeFrequency n-1) := by
  have hn : 0 ≤ 3+∑' n,(1-internalModeFrequency n) :=
    add_nonneg (by norm_num) (tsum_nonneg (fun n => (internalModeFrequency_defect_bound n).1))
  have hf : (fun n => internalModeFrequency n-1) = (fun n => -(1-internalModeFrequency n)) := by
    funext n
    ring
  rw [bogoliubovCorrection,complexHessianDefect_orthonormalTrace,ENNReal.toReal_ofReal hn,hf,tsum_neg]
  ring

lemma bogoliubovCorrection_realTrace :
    bogoliubovCorrection =
      -(1/2 : ℝ) * ((ContinuousLinearMap.id ℝ _-realHessianSquareRoot).orthonormalTrace).toReal := by
  rw [bogoliubovCorrection,complexHessianDefect_orthonormalTrace,realHessianDefect_orthonormalTrace]

lemma internalModeFrequency_zero :
    internalModeFrequency 0 = internalHessianFrequency := rfl

lemma internalModeFrequency_ge_gap (n : ℕ) :
    internalHessianFrequency ≤ internalModeFrequency n :=
  internalModeFrequency_monotone (Nat.zero_le n)

lemma realHessianSquareRoot_translation (j : Fin 3) :
    realHessianSquareRoot (fieldTranslationMode j) = 0 := by
  simpa only [hessianRealBasis_apply, hessianRealFamily,
    hessianRootWeight, Sum.elim_inl, zero_smul] using
    realHessianSquareRoot_basis (Sum.inl j)

lemma realHessianSquareRoot_internal (n : ℕ) :
    realHessianSquareRoot (internalHessianBasis n).val =
      internalModeFrequency n • (internalHessianBasis n).val := by
  simpa only [hessianRealBasis_apply, hessianRealFamily,
    hessianRootWeight, Sum.elim_inr] using
    realHessianSquareRoot_basis (Sum.inr n)

end StrongCoupling.Pekar

end
