module

public import StrongCoupling.Analysis.Spectral.DiagonalTrace

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.Analysis.Normed.Lp.lpHolder
public import Mathlib.Analysis.Normed.Operator.Mul
public import StrongCoupling.Analysis.Riesz
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Spectral.Complexification
public import StrongCoupling.Analysis.Spectral.DiagonalTrace
public import StrongCoupling.Classical.Functional.Polarization
public import StrongCoupling.Classical.Hessian.Columns
public import StrongCoupling.Classical.Hessian.Covariance
public import StrongCoupling.Classical.Hessian.Eigenbasis
public import StrongCoupling.Classical.Hessian.Operator.Definition
public import StrongCoupling.Classical.Hessian.Operator.RealFields
public import StrongCoupling.Classical.Hessian.Operator.Trace

/-!
# Mode frequencies and the square root of the field Hessian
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
open scoped InnerProductSpace ENNReal NNReal

namespace StrongCoupling.Pekar
local notation "F" => Lp ℝ 2 (volume : Measure ℝ³)

/-- The complexification of the real response operator K. -/
def complexResponseOperator : L²₃ →L[ℂ] L²₃ :=
  complexify responseOperator

lemma complexResponseOperator_positive : complexResponseOperator.IsPositive :=
  isPositive_complexify _ responseOperator_traceEstimate.2.1

/-- The Pekar field Hessian on complex L². -/
def complexHessian : L²₃ →L[ℂ] L²₃ :=
  ContinuousLinearMap.id ℂ L²₃ - complexResponseOperator

/-- The internal eigenfrequencies ν_j of the source, indexed from zero. -/
def internalModeFrequency (n : ℕ) : ℝ := Real.sqrt (1-internalResponseEigenvalue n)

lemma internalModeFrequency_pos (n : ℕ) : 0 < internalModeFrequency n :=
  Real.sqrt_pos.mpr (sub_pos.mpr (internalResponseEigenvalue_lt_one n))

lemma internalModeFrequency_sq (n : ℕ) :
    internalModeFrequency n ^ 2 = 1-internalResponseEigenvalue n :=
  Real.sq_sqrt (sub_nonneg.mpr (internalResponseEigenvalue_lt_one n).le)

lemma internalModeFrequency_lt_one (n : ℕ) : internalModeFrequency n < 1 := by
  have hp := internalModeFrequency_pos n
  have hs := internalModeFrequency_sq n
  have hk := internalResponseEigenvalue_pos n
  nlinarith

lemma internalModeFrequency_monotone : Monotone internalModeFrequency := by
  intro i j hij
  exact Real.sqrt_le_sqrt (sub_le_sub_left (internalResponseEigenvalue_antitone hij) 1)

lemma internalModeFrequency_tendsto_one : Tendsto internalModeFrequency atTop (nhds 1) := by
  have hk : Tendsto (fun n => (1 : ℝ)-internalResponseEigenvalue n) atTop (nhds 1) := by
    simpa only [sub_zero] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1)).sub
        internalResponseEigenvalue_tendsto_zero)
  have ht := (Real.continuous_sqrt.tendsto 1).comp hk
  change Tendsto (fun n => Real.sqrt (1-internalResponseEigenvalue n)) atTop (nhds 1)
  simpa only [Function.comp_def,Real.sqrt_one] using ht

lemma internalModeFrequency_defect_bound (n : ℕ) :
    0 ≤ 1-internalModeFrequency n ∧
      1-internalModeFrequency n ≤ internalResponseEigenvalue n := by
  have hp := internalModeFrequency_pos n
  have hu := internalModeFrequency_lt_one n
  have hs := internalModeFrequency_sq n
  constructor <;> nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hu.le)]

lemma internalModeFrequency_defect_summable : Summable (fun n => 1-internalModeFrequency n) :=
  Summable.of_nonneg_of_le (fun n => (internalModeFrequency_defect_bound n).1)
    (fun n => (internalModeFrequency_defect_bound n).2) internalResponseEigenvalue_summable

/-- The single real family consisting of the literal τ modes and internal basis. -/
def hessianRealFamily : Fin 3 ⊕ ℕ → F :=
  Sum.elim fieldTranslationMode (fun n => (internalHessianBasis n).val)

lemma hessianRealFamily_orthonormal : Orthonormal ℝ hessianRealFamily :=
  hessian_translation_internal_orthonormal

lemma hessianRealFamily_total (x : F) (hx : ∀ i, ⟪hessianRealFamily i,x⟫_ℝ = 0) : x = 0 :=
  hessian_translation_internal_total x (fun j => hx (Sum.inl j)) (fun n => hx (Sum.inr n))

/-- Exact combined real Hilbert basis, with source translations first. -/
def hessianRealBasis : HilbertBasis (Fin 3 ⊕ ℕ) ℝ F :=
  HilbertBasis.mkOfOrthogonalEqBot hessianRealFamily_orthonormal (by
    apply le_antisymm ?_ bot_le
    intro x hx
    change x = 0
    apply hessianRealFamily_total x
    intro i
    exact (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span ⟨i,rfl⟩))

@[simp] lemma hessianRealBasis_apply (i : Fin 3 ⊕ ℕ) :
    hessianRealBasis i = hessianRealFamily i :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) i

/-- Its canonical complex inclusion on the OnePhonon carrier. -/
def hessianComplexFamily (i : Fin 3 ⊕ ℕ) : L²₃ :=
  hessianRealFieldInclusion (hessianRealFamily i)

lemma hessianComplexFamily_orthonormal : Orthonormal ℂ hessianComplexFamily :=
  orthonormal_hessianRealFieldInclusion _ hessianRealFamily_orthonormal

lemma hessianComplexFamily_total (x : L²₃)
    (hx : ∀ i, ⟪hessianComplexFamily i,x⟫_ℂ = 0) : x = 0 :=
  total_realInclusion _ hessianRealFamily_total x hx

/-- The same combined source basis on complex L². -/
def hessianComplexBasis : HilbertBasis (Fin 3 ⊕ ℕ) ℂ L²₃ :=
  HilbertBasis.mkOfOrthogonalEqBot hessianComplexFamily_orthonormal (by
    apply le_antisymm ?_ bot_le
    intro x hx
    change x = 0
    apply hessianComplexFamily_total x
    intro i
    exact (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span ⟨i,rfl⟩))

@[simp] lemma hessianComplexBasis_apply (i : Fin 3 ⊕ ℕ) :
    hessianComplexBasis i = hessianComplexFamily i :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) i

/-- Zero on translations and ν_j on the internal modes, precisely as in the source. -/
def hessianRootWeight : Fin 3 ⊕ ℕ → ℝ := Sum.elim (fun _ => 0) internalModeFrequency

lemma hessianRootWeight_nonneg (i : Fin 3 ⊕ ℕ) : 0 ≤ hessianRootWeight i := by
  rcases i with j|n
  · exact le_rfl
  · exact (internalModeFrequency_pos n).le

lemma hessianRootWeight_le_one (i : Fin 3 ⊕ ℕ) : hessianRootWeight i ≤ 1 := by
  rcases i with j|n
  · exact zero_le_one
  · exact (internalModeFrequency_lt_one n).le

/-- The bounded sequence is the mathlib ℓ∞ object, in either scalar field. -/
def hessianRootWeights (𝕜 : Type*) [RCLike 𝕜] : lp (fun _ : Fin 3 ⊕ ℕ => 𝕜) ∞ :=
  ⟨fun i => (hessianRootWeight i : 𝕜),memℓp_infty ⟨1,by
    rintro _ ⟨i,rfl⟩
    change ‖(hessianRootWeight i : 𝕜)‖ ≤ 1
    rw [RCLike.norm_ofReal,abs_of_nonneg (hessianRootWeight_nonneg i)]
    exact hessianRootWeight_le_one i⟩⟩

/-- The source real diagonal square root, on the field space. -/
def realHessianSquareRoot : F →L[ℝ] F :=
  hessianRealBasis.weightedDiagonal (hessianRootWeights ℝ)

/-- The identical diagonal square root on the complex field space. -/
def complexHessianSquareRoot : L²₃ →L[ℂ] L²₃ :=
  hessianComplexBasis.weightedDiagonal (hessianRootWeights ℂ)

lemma hessianRootWeights_norm_le (𝕜 : Type*) [RCLike 𝕜] : ‖hessianRootWeights 𝕜‖ ≤ 1 := by
  apply lp.norm_le_of_forall_le (by norm_num)
  intro i
  change ‖(hessianRootWeight i : 𝕜)‖ ≤ 1
  rw [RCLike.norm_ofReal,abs_of_nonneg (hessianRootWeight_nonneg i)]
  exact hessianRootWeight_le_one i

lemma realHessianSquareRoot_basis (i : Fin 3 ⊕ ℕ) :
    realHessianSquareRoot (hessianRealBasis i) =
      hessianRootWeight i • hessianRealBasis i :=
  hessianRealBasis.weightedDiagonal_basis (hessianRootWeights ℝ) i

lemma complexHessianSquareRoot_basis (i : Fin 3 ⊕ ℕ) :
    complexHessianSquareRoot (hessianComplexBasis i) =
      (hessianRootWeight i : ℂ) • hessianComplexBasis i :=
  hessianComplexBasis.weightedDiagonal_basis (hessianRootWeights ℂ) i

lemma realHessianSquareRoot_norm_le_one : ‖realHessianSquareRoot‖ ≤ 1 :=
  (hessianRealBasis.weightedDiagonal_norm_le _).trans (hessianRootWeights_norm_le ℝ)

lemma complexHessianSquareRoot_norm_le_one : ‖complexHessianSquareRoot‖ ≤ 1 :=
  (hessianComplexBasis.weightedDiagonal_norm_le _).trans (hessianRootWeights_norm_le ℂ)

/-- All original K eigenvalues, translations included. -/
def responseEigenvalueWeight : Fin 3 ⊕ ℕ → ℝ := Sum.elim (fun _ => 1) internalResponseEigenvalue

lemma responseOperator_realBasis (i : Fin 3 ⊕ ℕ) :
    responseOperator (hessianRealBasis i) = responseEigenvalueWeight i • hessianRealBasis i := by
  rcases i with j|n
  · simpa only [hessianRealBasis_apply,hessianRealFamily,responseEigenvalueWeight,
      Sum.elim_inl,one_smul] using fieldTranslationMode_eigenvector j
  · simpa only [hessianRealBasis_apply,hessianRealFamily,responseEigenvalueWeight,
      Sum.elim_inr] using internalResponseOperator_basis n

lemma complexResponseOperator_basis (i : Fin 3 ⊕ ℕ) :
    complexResponseOperator (hessianComplexBasis i) =
      (responseEigenvalueWeight i : ℂ) • hessianComplexBasis i := by
  simp only [hessianComplexBasis_apply,hessianComplexFamily,complexResponseOperator,
    complexify_inclusion]
  have he := responseOperator_realBasis i
  simp only [hessianRealBasis_apply] at he
  rw [he]
  exact hessianRealFieldInclusion.map_smul _ _

lemma hessianRootWeight_sq (i : Fin 3 ⊕ ℕ) :
    hessianRootWeight i ^ 2 = 1-responseEigenvalueWeight i := by
  rcases i with j|n
  · norm_num [hessianRootWeight,responseEigenvalueWeight]
  · exact internalModeFrequency_sq n

/-- The real diagonal construction squares to the field Hessian. -/
theorem realHessianSquareRoot_sq :
    realHessianSquareRoot.comp realHessianSquareRoot = hessian := by
  unfold hessian
  apply hessianRealBasis.ext_on_hilbertBasis
  intro i
  simp only [ContinuousLinearMap.comp_apply,realHessianSquareRoot_basis,map_smul,smul_smul,
    sub_apply,ContinuousLinearMap.id_apply,responseOperator_realBasis]
  rw [← pow_two,hessianRootWeight_sq,sub_smul,one_smul]

/-- The same operator identity on the complex field. -/
theorem complexHessianSquareRoot_sq :
    complexHessianSquareRoot.comp complexHessianSquareRoot = complexHessian := by
  unfold complexHessian
  apply hessianComplexBasis.ext_on_hilbertBasis
  intro i
  simp only [ContinuousLinearMap.comp_apply,complexHessianSquareRoot_basis,map_smul,smul_smul,
    sub_apply,ContinuousLinearMap.id_apply,complexResponseOperator_basis]
  have he : (hessianRootWeight i : ℂ) ^ 2 = 1-(responseEigenvalueWeight i : ℂ) := by
    exact_mod_cast hessianRootWeight_sq i
  rw [← pow_two,he,sub_smul,one_smul]

lemma realHessianSquareRoot_positive : realHessianSquareRoot.IsPositive :=
  hessianRealBasis.weightedDiagonal_positive (hessianRootWeights ℝ)
    hessianRootWeight (fun _ => rfl) hessianRootWeight_nonneg

lemma complexHessianSquareRoot_positive : complexHessianSquareRoot.IsPositive :=
  hessianComplexBasis.weightedDiagonal_positive (hessianRootWeights ℂ)
    hessianRootWeight (fun _ => rfl) hessianRootWeight_nonneg

/-- Uniqueness of the positive square root on a basis vector. -/
private lemma positive_squareRoot_eigenvector {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] (T : H →L[𝕜] H) (hT : T.IsPositive)
    (a : ℝ) (ha : 0 ≤ a) (u : H) (hsq : T (T u) = ((a ^ 2 : ℝ) : 𝕜) • u) :
    T u = (a : 𝕜) • u := by
  by_cases hz : a = 0
  · have hi : ⟪T u,T u⟫_𝕜 = ⟪u,T (T u)⟫_𝕜 := hT.isSymmetric u (T u)
    rw [hsq,hz,zero_pow (by decide : 2 ≠ 0),RCLike.ofReal_zero,zero_smul,inner_zero_right] at hi
    have ht : T u = 0 := inner_self_eq_zero.mp hi
    simpa only [hz,RCLike.ofReal_zero,zero_smul] using ht
  · have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
    let y := T u-(a : 𝕜) • u
    have hy : T y+(a : 𝕜) • y = 0 := by
      simp only [y,map_sub,map_smul,smul_sub,smul_smul]
      rw [hsq,← pow_two,← RCLike.ofReal_pow]
      abel
    have hp := congrArg (fun z : H => RCLike.re ⟪y,z⟫_𝕜) hy
    have hp' : RCLike.re ⟪y,T y⟫_𝕜 + a*‖y‖ ^ 2 = 0 := by
      simpa only [inner_add_right,inner_smul_right,inner_self_eq_norm_sq_to_K,
        map_add,RCLike.re_ofReal_mul,← RCLike.ofReal_pow,RCLike.ofReal_re,inner_zero_right,RCLike.zero_re] using hp
    have hn := hT.re_inner_nonneg_right y
    have hy0 : y = 0 := by
      by_contra hne
      have hpos := mul_pos ha' (sq_pos_of_pos (norm_pos_iff.mpr hne))
      linarith
    exact sub_eq_zero.mp hy0

/-- Unique positive square root on the complex field. -/
theorem complexHessianSquareRoot_unique
    (T : L²₃ →L[ℂ] L²₃) (hT : T.IsPositive)
    (hTsq : T.comp T = complexHessian) :
    T = complexHessianSquareRoot := by
  apply hessianComplexBasis.ext_on_hilbertBasis
  intro i
  rw [complexHessianSquareRoot_basis]
  have hsq : T (T (hessianComplexBasis i)) =
      ((hessianRootWeight i ^ 2 : ℝ) : ℂ) • hessianComplexBasis i := by
    have he := congrArg (fun B : L²₃ →L[ℂ] L²₃ => B (hessianComplexBasis i)) hTsq
    change T (T (hessianComplexBasis i)) =
      hessianComplexBasis i-complexResponseOperator (hessianComplexBasis i) at he
    rw [complexResponseOperator_basis] at he
    rw [hessianRootWeight_sq]
    calc
      _ = hessianComplexBasis i - (responseEigenvalueWeight i : ℂ) • hessianComplexBasis i := he
      _ = _ := by rw [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul]
  exact positive_squareRoot_eigenvector (𝕜 := ℂ) T hT _
    (hessianRootWeight_nonneg i) _ hsq

private lemma complexification_comp (A B : F →L[ℝ] F) :
    complexify (A.comp B) =
      (complexify A).comp (complexify B) := by
  apply ContinuousLinearMap.ext
  intro f
  rw [ContinuousLinearMap.comp_apply,complexify_apply,
    complexify_apply,realPart_complexify,
    imaginaryPart_complexify]
  rfl

private lemma complexification_sub (A B : F →L[ℝ] F) :
    complexify (A-B) =
      complexify A - complexify B := by
  apply ContinuousLinearMap.ext
  intro f
  simp only [complexify_apply,sub_apply,map_sub,smul_sub]
  abel

private lemma complexification_id :
    complexify (ContinuousLinearMap.id ℝ F) = ContinuousLinearMap.id ℂ L²₃ := by
  apply ContinuousLinearMap.ext
  intro f
  rw [complexify_apply]
  exact (eq_realPart_add_I_smul_imaginaryPart f).symm

lemma hessian_complexification : complexify hessian = complexHessian := by
  unfold hessian complexHessian complexResponseOperator
  rw [complexification_sub, complexification_id]

lemma complexHessian_positive : complexHessian.IsPositive := by
  rw [← hessian_complexification]
  exact isPositive_complexify _ hessian_positive

lemma realHessianSquareRoot_complexification :
    complexify realHessianSquareRoot = complexHessianSquareRoot := by
  apply hessianComplexBasis.ext_on_hilbertBasis
  intro i
  have hr := realHessianSquareRoot_basis i
  rw [hessianRealBasis_apply] at hr
  have hc := complexHessianSquareRoot_basis i
  simp only [hessianComplexBasis_apply,hessianComplexFamily] at hc ⊢
  rw [complexify_inclusion,hr]
  exact (hessianRealFieldInclusion.map_smul _ _).trans hc.symm

/-- Real uniqueness follows by the proved complexification, without assuming
a real CFC instance or an additional domain/spectral input. -/
theorem realHessianSquareRoot_unique (T : F →L[ℝ] F) (hT : T.IsPositive)
    (hTsq : T.comp T = hessian) :
    T = realHessianSquareRoot := by
  have hsq : (complexify T).comp (complexify T) = complexHessian := by
    rw [← complexification_comp, hTsq, hessian_complexification]
  have he := complexHessianSquareRoot_unique (complexify T)
    (isPositive_complexify T hT) hsq
  rw [← realHessianSquareRoot_complexification] at he
  apply ContinuousLinearMap.ext
  intro u
  have h := congrArg (fun B : L²₃ →L[ℂ] L²₃ =>
    realPart (B (hessianRealFieldInclusion u))) he
  simpa only [complexify_inclusion,realPart_inclusion] using h

end StrongCoupling.Pekar

end
