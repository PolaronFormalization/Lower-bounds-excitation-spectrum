module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Embedding
public import StrongCoupling.Analysis.Sobolev.Identities
public import StrongCoupling.Analysis.Sobolev.Test
public import StrongCoupling.Analysis.Sobolev.WeakGraph
public import StrongCoupling.Classical.Electron.EnergySpace
public import StrongCoupling.Classical.Electron.Gap
public import StrongCoupling.Classical.Electron.GroundState
public import StrongCoupling.Classical.Functional.Polarization
public import StrongCoupling.Classical.Hessian.Covariance
public import StrongCoupling.Classical.Hessian.Eigenbasis
public import StrongCoupling.Classical.Hessian.ExplicitBound
public import StrongCoupling.Classical.Hessian.Operator.Convolution
public import StrongCoupling.Classical.Hessian.Operator.Definition
public import StrongCoupling.Classical.Hessian.Operator.Generators
public import StrongCoupling.Classical.Hessian.Operator.RealFields
public import StrongCoupling.Classical.Hessian.Operator.Summability
public import StrongCoupling.Classical.Hessian.Operator.Trace
public import StrongCoupling.Classical.Hessian.Operator.Variations
public import StrongCoupling.Classical.Hessian.Operator.ZeroModes
public import StrongCoupling.Classical.Minimizers.Centered

/-!
# Field derivatives and the quantitative column estimate
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

private lemma field_translation_pairing (a : ℝ³)
    (u v : L²₃) :
    ⟪u,lpTranslation 2 a v⟫_ℂ = ⟪lpTranslation 2 (-a) u,v⟫_ℂ := by
  have h := (lpTranslation 2 a).inner_map_map (lpTranslation 2 (-a) u) v
  rw [lpTranslation_add,add_neg_cancel,lpTranslation_zero] at h
  exact h

/-- Exact first weak derivative equation, with its translation sign fixed. -/
theorem centeredField_weakDerivative (j : Fin 3) (φ : Test) :
    ⟪Test.toLp 2 φ,-centeredFieldTranslationDerivative j⟫_ℂ =
      -⟪Test.toLp 2 (Test.coordinateDerivative j φ),centeredField⟫_ℂ := by
  let tφ := Test.toLp 2 φ
  let dφ := Test.toLp 2 (Test.coordinateDerivative j φ)
  have ht := lpTranslation_sobolev_axis_hasDerivAt (ofTest 1 φ) j 0
  have hz : (ofTest 1 φ).val (MultiIndex.zero 1) = tφ := by
    change Test.toLp 2 (testDerivative (MultiIndex.zero 1) φ) = tφ
    rw [testDerivative_zero]
  have hj : (ofTest 1 φ).val (firstIndex j) = dφ := by
    change Test.toLp 2 (testDerivative (firstIndex j) φ) = dφ
    rw [testDerivative_firstIndex]
  rw [hz,hj] at ht
  simp only [zero_add,lpTranslation_zero] at ht
  have hneg := ht.scomp_of_eq 0 (hasDerivAt_id (0 : ℝ)).neg (by simp)
  have htneg : HasDerivAt (fun t : ℝ => lpTranslation 2 (-(t • axis j)) tφ) dφ 0 := by
    with_unfolding_all simpa only [Function.comp_def,Pi.neg_apply,id_eq,neg_smul,neg_one_smul,one_smul,neg_neg] using hneg
  let L := (innerSL ℂ tφ).restrictScalars ℝ
  have hf := L.hasFDerivAt.comp_hasDerivAt 0 (centeredField_translation_axis_hasDerivAt_zero j)
  let J : L²₃ →L[ℝ] ℂ :=
    Complex.conjCLE.toContinuousLinearMap.comp ((innerSL ℂ centeredField).restrictScalars ℝ)
  have hg := J.hasFDerivAt.comp_hasDerivAt 0 htneg
  have hfun : (fun t : ℝ => L (lpTranslation 2 (t • axis j) centeredField)) =
      (fun t : ℝ => J (lpTranslation 2 (-(t • axis j)) tφ)) := by
    funext t
    change ⟪tφ,lpTranslation 2 (t • axis j) centeredField⟫_ℂ =
      starRingEnd ℂ ⟪centeredField,lpTranslation 2 (-(t • axis j)) tφ⟫_ℂ
    rw [field_translation_pairing,inner_conj_symm]
  simp only [Function.comp_def] at hf hg
  rw [hfun] at hf
  have he := hf.unique hg
  have he' : ⟪tφ,centeredFieldTranslationDerivative j⟫_ℂ = ⟪dφ,centeredField⟫_ℂ := by
    change ⟪tφ,centeredFieldTranslationDerivative j⟫_ℂ = starRingEnd ℂ ⟪centeredField,dφ⟫_ℂ at he
    simpa only [inner_conj_symm] using he
  rw [inner_neg_right,he']

/-- The normalized real mode is precisely G^(-1/2) times the weak
field derivative, with no phase or arbitrary translation-basis replacement. -/
theorem fieldTranslationMode_weakDerivative (j : Fin 3) :
    hessianRealFieldInclusion (fieldTranslationMode j) =
      (Real.sqrt fieldTranslationGramConstant)⁻¹ • (-centeredFieldTranslationDerivative j) := by
  rw [fieldTranslationMode,map_smul,centeredFieldRealTranslationDerivative_inclusion]
  simp only [neg_smul,smul_neg]

/-- The literal three normalized derivative modes and all internal modes are
jointly orthonormal on the real L² field. -/
theorem hessian_translation_internal_orthonormal :
    Orthonormal ℝ (Sum.elim fieldTranslationMode
      (fun n => (internalHessianBasis n).val)) := by
  constructor
  · rintro (j|n)
    · exact fieldTranslationMode_orthonormal.norm_eq_one j
    · exact internalHessianBasis_orthonormal.norm_eq_one n
  · rintro (i|i) (j|j) hne
    · exact fieldTranslationMode_orthonormal.inner_eq_zero
        (fun h => hne (congrArg Sum.inl h))
    · exact internalHessianBasis_translation_orthogonal i j
    · have hc : ⟪(internalHessianBasis i).val,fieldTranslationMode j⟫_ℝ =
          ⟪fieldTranslationMode j,(internalHessianBasis i).val⟫_ℝ := real_inner_comm _ _
      exact hc.trans (internalHessianBasis_translation_orthogonal j i)
    · exact internalHessianBasis_orthonormal.inner_eq_zero
        (fun h => hne (congrArg Sum.inr h))

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped InnerProductSpace
namespace StrongCoupling.Pekar
local notation "F" => Lp ℝ 2 (volume : Measure ℝ³)

/-- A fixed electron coercivity constant from the verified gap. -/
def hessianColumnCoercivity : ℝ :=
  Classical.choose (exists_electronForm_h1_equivalence
    centeredMinimizer centeredMinimizer_mass centeredMinimizer_energy
    hessianRealProfile hessianRealProfile_contDiff
    hessianRealProfile_pos hessianRealProfile_ae)

private lemma columnCoercivity_spec :
    ∃ C : ℝ, 0 < hessianColumnCoercivity ∧ 0 < C ∧
      ∀ h : WeakSpace 1,
        ⟪h.val (MultiIndex.zero 1),centeredMinimizer.val (MultiIndex.zero 1)⟫_ℂ = 0 →
        hessianColumnCoercivity * ‖h‖ ^ 2 ≤ electronForm centeredMinimizer h ∧
        electronForm centeredMinimizer h ≤ C * ‖h‖ ^ 2 :=
  Classical.choose_spec (exists_electronForm_h1_equivalence
    centeredMinimizer centeredMinimizer_mass centeredMinimizer_energy
    hessianRealProfile hessianRealProfile_contDiff
    hessianRealProfile_pos hessianRealProfile_ae)

lemma hessianColumnCoercivity_pos : 0 < hessianColumnCoercivity := by
  obtain ⟨C,hc,_⟩ := columnCoercivity_spec
  exact hc

/-- Exactly C_col=(4/c_a)(2π)^(-3)(4π+2π^(3/2))||ψ||². -/
def hessianColumnConstant : ℝ :=
  (4/hessianColumnCoercivity) * ((2*Real.pi)^3)⁻¹ *
    (4*Real.pi+2*Real.pi^(3/2 : ℝ)) *
    ‖centeredMinimizer.val (MultiIndex.zero 1)‖ ^ 2

lemma hessianColumnConstant_nonneg : 0 ≤ hessianColumnConstant := by
  have hc := hessianColumnCoercivity_pos
  unfold hessianColumnConstant
  positivity

/-- The same numerical constant bounds the positive trace supremum. -/
theorem responseOperator_trace_explicit_bound :
    hessianPositiveTrace responseOperator ≤ ENNReal.ofReal hessianColumnConstant := by
  obtain ⟨C,hc,hC,hco⟩ := columnCoercivity_spec
  have hco' (h : WeakSpace 1) (hh : h ∈ electronOrthogonal centeredMinimizer) :
      hessianColumnCoercivity * ‖h‖ ^ 2 ≤ electronForm centeredMinimizer h :=
    (hco h ((mem_electronOrthogonal centeredMinimizer h).mp hh)).1
  have hψ : centeredRepresentative_memLp_two.toLp centeredRepresentative =
      centeredMinimizer.val (MultiIndex.zero 1) := by
    apply Lp.ext
    exact centeredRepresentative_memLp_two.coeFn_toLp.trans centeredRepresentative_ae.symm
  have hA : dilationAmplitude ℝ³ (2*Real.pi) ^ 2 = ((2*Real.pi)^3)⁻¹ := by
    have hh := dilationAmplitude_sq (V := ℝ³) (2*Real.pi) (by positivity)
    simp only [finrank_euclideanSpace_fin] at hh
    have hn : (2*Real.pi)^3 ≠ 0 := by positivity
    apply mul_right_cancel₀ hn
    rw [hh,inv_mul_cancel₀ hn]
  have hk := hessianMomentumKernelClass_norm_explicit
    (centeredRepresentative_memLp_two.toLp centeredRepresentative)
  rw [hψ,hA] at hk
  change (⨆ n : ℕ, ⨆ e : Fin n → F, ⨆ _he : Orthonormal ℝ e,
    ENNReal.ofReal (∑ j, ⟪e j,responseOperator (e j)⟫_ℝ)) ≤ _
  refine iSup_le fun n => iSup_le fun e => iSup_le fun he => ?_
  apply ENNReal.ofReal_le_ofReal
  have hb := hessianElectronResponse_real_finiteFamily_bound
    centeredMinimizer centeredMinimizer_mass centeredMinimizer_energy
    hessianRealProfile hessianRealProfile_contDiff
    hessianRealProfile_pos hessianRealProfile_ae centeredRepresentative
    centeredRepresentative_integrable centeredRepresentative_memLp_two
    centeredRepresentative_memLp_three hessianColumnCoercivity hc hco' e he
  simp_rw [responseOperator_diagonal,electronResponse_apply]
  calc
    _ ≤ (4/hessianColumnCoercivity) *
        ‖hessianMomentumKernelClass (centeredRepresentative_memLp_two.toLp centeredRepresentative)‖ ^ 2 := hb
    _ ≤ (4/hessianColumnCoercivity) *
        (((2*Real.pi)^3)⁻¹ * hessianColumnIntegralConstant *
          ‖centeredMinimizer.val (MultiIndex.zero 1)‖ ^ 2) := by
      rw [hψ]
      exact mul_le_mul_of_nonneg_left hk (by positivity)
    _ = hessianColumnConstant := by
      unfold hessianColumnConstant hessianColumnIntegralConstant
      ring

/-- The original source bound includes all three literal translation modes. -/
theorem internalResponseOperator_column_bound :
    3+∑' j,internalResponseEigenvalue j ≤ hessianColumnConstant := by
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top responseOperator_trace_explicit_bound
  rw [ENNReal.toReal_ofReal hessianColumnConstant_nonneg] at ht
  exact internalResponseOperator_trace_with_translation_modes.trans ht

lemma hessianColumnCoercivity_lower (h : WeakSpace 1)
    (hh : h ∈ electronOrthogonal centeredMinimizer) :
    hessianColumnCoercivity * ‖h‖ ^ 2 ≤ electronForm centeredMinimizer h := by
  obtain ⟨C,hc,hC,hco⟩ := columnCoercivity_spec
  exact (hco h ((mem_electronOrthogonal centeredMinimizer h).mp hh)).1

/-- The complete internal sequence, literal modes, source column
constant and positive frequency gap, with no additional analytic premise. -/
theorem internalResponseEigenvalues_characterization :
    Orthonormal ℝ (Sum.elim fieldTranslationMode
      (fun n => (internalHessianBasis n).val)) ∧
    fieldTranslationProjection.ker = internalFieldSpace ∧
    fieldTranslationProjection.range = hessianTranslationSpace ∧
    Antitone internalResponseEigenvalue ∧
    (∀ n, 0 < internalResponseEigenvalue n ∧ internalResponseEigenvalue n < 1) ∧
    Tendsto internalResponseEigenvalue atTop (nhds 0) ∧
    (∀ n, responseOperator (internalHessianBasis n).val =
      internalResponseEigenvalue n • (internalHessianBasis n).val) ∧
    3 + ∑' n,internalResponseEigenvalue n ≤ hessianColumnConstant ∧
    0 < internalHessianFrequency ∧
    (∀ x : internalFieldSpace, internalHessianFrequency ^ 2 * ‖x‖ ^ 2 ≤
      ‖x‖ ^ 2 - ⟪x.val,responseOperator x.val⟫_ℝ) ∧
    (∀ x : F, (∀ j, ⟪fieldTranslationMode j,x⟫_ℝ = 0) →
      (∀ n, ⟪(internalHessianBasis n).val,x⟫_ℝ = 0) → x = 0) := by
  exact ⟨hessian_translation_internal_orthonormal,
    fieldTranslationProjection_kernel,fieldTranslationProjection_range,
    internalResponseEigenvalue_antitone,
    fun n => ⟨internalResponseEigenvalue_pos n,internalResponseEigenvalue_lt_one n⟩,
    internalResponseEigenvalue_tendsto_zero,internalResponseOperator_basis,
    internalResponseOperator_column_bound,internalHessianFrequency_pos,
    internalHessian_frequency_gap,hessian_translation_internal_total⟩

end StrongCoupling.Pekar

end
