module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz
public import StrongCoupling.Analysis.Riesz.Duality
public import StrongCoupling.Analysis.Riesz.Kernels
public import StrongCoupling.Analysis.Riesz.Tests
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Analysis.Sobolev.Orthogonal
public import StrongCoupling.Analysis.Sobolev.Reflection
public import StrongCoupling.Analysis.Sobolev.Rotation
public import StrongCoupling.Analysis.Sobolev.Test
public import StrongCoupling.Analysis.Sobolev.WeakGraph
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Functional.Coercivity
public import StrongCoupling.Classical.Functional.Polarization
public import StrongCoupling.Classical.Hessian.Operator.Orthogonality
public import StrongCoupling.Classical.Hessian.Operator.Potential
public import StrongCoupling.Classical.Hessian.Operator.RealFields
public import StrongCoupling.Classical.Hessian.Operator.Variations
public import StrongCoupling.Classical.Hessian.Operator.ZeroModes
public import StrongCoupling.Classical.Minimizers.Centered
public import StrongCoupling.Classical.Minimizers.Translation

/-!
# Covariance under spatial rotations and reflections
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter
open scoped ENNReal NNReal InnerProductSpace
namespace StrongCoupling.Pekar
private lemma orthogonal_sixFifths_coe :
    ((6/5 : ℝ≥0) : ℝ≥0∞) = (6/5 : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0)]
  norm_num
local instance pekarFieldOrthogonalCovarianceFact : Fact (1 ≤ (6/5 : ℝ≥0∞)) := ⟨by
  rw [← orthogonal_sixFifths_coe]
  exact_mod_cast (show (1 : ℝ≥0) ≤ 6/5 by
    exact_mod_cast (show (1 : ℝ) ≤ 6/5 by norm_num))⟩

/-- Pullback of the Coulomb density class at its required exponent. -/
def densityOrthogonalPullback
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³) :
    Lp ℂ (6/5) (volume : Measure ℝ³) →ₗᵢ[ℂ]
      Lp ℂ (6/5) (volume : Measure ℝ³) :=
  Lp.compMeasurePreservingₗᵢ ℂ U (measurePreserving_spatialOrthogonal U)

lemma densityOrthogonalPullback_ae
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (f : Lp ℂ (6/5) (volume : Measure ℝ³)) :
    densityOrthogonalPullback U f =ᵐ[volume] (fun x => f (U x)) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_spatialOrthogonal U)

lemma testConvolution_orthogonal
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (φ : Test) (x : ℝ³) :
    testConvolution (Test.compOrthogonal φ U) x =
      testConvolution φ (U x) := by
  rw [testConvolution_apply,testConvolution_apply]
  have he := (measurePreserving_spatialOrthogonal U).integral_comp
    U.toHomeomorph.measurableEmbedding
    (fun y : ℝ³ => rieszKernel y • φ.val (U x-y))
  calc
    _ = ∫ y : ℝ³, rieszKernel (U y) • φ.val (U x-U y) := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun y => by
        simp only [Test.compOrthogonal_apply,map_sub,rieszKernel,U.norm_map])
    _ = _ := he

private lemma densityOrthogonalPullback_test
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (φ : Test) :
    densityOrthogonalPullback U (Test.toLp (6/5) φ) =
      Test.toLp (6/5) (Test.compOrthogonal φ U) := by
  apply Lp.ext
  have hp := (measurePreserving_spatialOrthogonal U).quasiMeasurePreserving.ae
    (Test.toLp_ae (6/5) φ)
  filter_upwards [densityOrthogonalPullback_ae U (Test.toLp (6/5) φ),hp,
    Test.toLp_ae (6/5) (Test.compOrthogonal φ U)] with x ha hb hc
  exact ha.trans (hb.trans hc.symm)

private lemma dual_orthogonal_test
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (φ : Test) :
    dualSobolevOperator (densityOrthogonalPullback U (Test.toLp (6/5) φ)) =
      orthogonalPullback U (dualSobolevOperator (Test.toLp (6/5) φ)) := by
  rw [densityOrthogonalPullback_test]
  apply Lp.ext
  have hp := (measurePreserving_spatialOrthogonal U).quasiMeasurePreserving.ae
    (dualSobolevOperator_test_ae φ)
  filter_upwards [dualSobolevOperator_test_ae (Test.compOrthogonal φ U),
    orthogonalPullback_ae U (dualSobolevOperator (Test.toLp (6/5) φ)),hp]
    with x ha hb hc
  rw [ha,hb,hc,testConvolution_orthogonal]

/-- The original dual Riesz extension commutes with genuine orthogonal pullback. -/
theorem dualSobolevOperator_orthogonal
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (f : Lp ℂ (6/5) (volume : Measure ℝ³)) :
    dualSobolevOperator (densityOrthogonalPullback U f) =
      orthogonalPullback U (dualSobolevOperator f) := by
  have hp : (6/5 : ℝ≥0∞) ≠ ⊤ := by
    rw [← orthogonal_sixFifths_coe]
    exact ENNReal.coe_ne_top
  have he : (fun f : Lp ℂ (6/5) (volume : Measure ℝ³) =>
      dualSobolevOperator (densityOrthogonalPullback U f)) =
      (fun f : Lp ℂ (6/5) (volume : Measure ℝ³) =>
        orthogonalPullback U (dualSobolevOperator f)) := by
    apply Continuous.ext_on (Test.denseRange_toLp (6/5) hp)
      (dualSobolevOperator.continuous.comp (densityOrthogonalPullback U).continuous)
      ((orthogonalPullback U).continuous.comp dualSobolevOperator.continuous)
    rintro f ⟨φ,rfl⟩
    exact dual_orthogonal_test U φ
  exact congrFun he f

lemma electronDensity_orthogonal_ae
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (u : WeakSpace 1) :
    electronDensity (orthogonalPullbackH1 U u) =ᵐ[volume]
      (fun x => electronDensity u (U x)) := by
  filter_upwards [orthogonalPullback_ae U (u.val (MultiIndex.zero 1))] with x hx
  change ‖(orthogonalPullbackH1 U u).val (MultiIndex.zero 1) x‖ ^ 2 =
    ‖u.val (MultiIndex.zero 1) (U x)‖ ^ 2
  rw [orthogonalPullbackH1_zero,hx]

/-- The exact density field is covariant on the electron H¹ graph. -/
theorem densityField_orthogonal
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (u : WeakSpace 1) :
    optimalField (orthogonalPullbackH1 U u) = orthogonalPullback U (optimalField u) := by
  let A := ((memLp_electronDensity_sixFifths (orthogonalPullbackH1 U u)).ofReal (K := ℂ)).toLp
    (fun x => (electronDensity (orthogonalPullbackH1 U u) x : ℂ))
  let B := ((memLp_electronDensity_sixFifths u).ofReal (K := ℂ)).toLp
    (fun x => (electronDensity u x : ℂ))
  have hA : A =ᵐ[volume] (fun x => (electronDensity (orthogonalPullbackH1 U u) x : ℂ)) :=
    MemLp.coeFn_toLp _
  have hB : B =ᵐ[volume] (fun x => (electronDensity u x : ℂ)) := MemLp.coeFn_toLp _
  have hclass : A = densityOrthogonalPullback U B := by
    apply Lp.ext
    have hp := (measurePreserving_spatialOrthogonal U).quasiMeasurePreserving.ae hB
    filter_upwards [hA,densityOrthogonalPullback_ae U B,hp,
      electronDensity_orthogonal_ae U u] with x ha ht hb hρ
    change A x = (electronDensity (orthogonalPullbackH1 U u) x : ℂ) at ha
    change densityOrthogonalPullback U B x = B (U x) at ht
    change B (U x) = (electronDensity u (U x) : ℂ) at hb
    rw [ha,ht,hb]
    exact congrArg (fun r : ℝ => (r : ℂ)) hρ
  rw [optimalField_eq_dualSobolevOperator, optimalField_eq_dualSobolevOperator]
  change dualSobolevOperator A = orthogonalPullback U (dualSobolevOperator B)
  rw [hclass,dualSobolevOperator_orthogonal]

/-- The single centered Pekar field is invariant under every orthogonal map. -/
theorem centeredField_orthogonal
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³) :
    orthogonalPullback U centeredField = centeredField := by
  have h := densityField_orthogonal U centeredMinimizer
  rw [centeredMinimizer_orthogonal] at h
  exact h.symm

/-- The exact x−a translation convention under orthogonal pullback. -/
lemma orthogonalPullback_translation
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (a : ℝ³) (f : L²₃) :
    orthogonalPullback U (lpTranslation 2 (U a) f) =
      lpTranslation 2 a (orthogonalPullback U f) := by
  apply Lp.ext
  have hU := (measurePreserving_spatialOrthogonal U).quasiMeasurePreserving.ae
    (lpTranslation_ae 2 (U a) f)
  have hT := (measurePreserving_sub_right (volume : Measure ℝ³) a).quasiMeasurePreserving.ae (orthogonalPullback_ae U f)
  filter_upwards [orthogonalPullback_ae U (lpTranslation 2 (U a) f),hU,
    lpTranslation_ae 2 a (orthogonalPullback U f),hT] with x ha hb hc hd
  rw [ha,hb,hc,hd,map_sub]

/-- Differentiating the field orbit gives axis covariance, including
reflection signs. No pointwise field regularity is assumed. -/
theorem centeredFieldSpatialGenerator_axis_covariance
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (j k : Fin 3) (c : ℝ) (haxis : U (axis j) = c • axis k) :
    orthogonalPullback U (c • centeredFieldTranslationDerivative k) =
      centeredFieldTranslationDerivative j := by
  have hk := centeredField_translation_axis_hasDerivAt_zero k
  have hs := hk.scomp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).const_mul c) (by simp)
  have hscale : HasDerivAt
      (fun t : ℝ => lpTranslation 2 ((c*t) • axis k) centeredField)
      (c • centeredFieldTranslationDerivative k) 0 := by
    with_unfolding_all simpa only [Function.comp_def,mul_one,id_eq] using hs
  have hd := ((orthogonalPullback U).toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hscale
  have hfun : (fun t : ℝ => orthogonalPullback U
      (lpTranslation 2 ((c*t) • axis k) centeredField)) =
      (fun t : ℝ => lpTranslation 2 (t • axis j) centeredField) := by
    funext t
    have he := orthogonalPullback_translation U (t • axis j) centeredField
    rw [map_smul,haxis,smul_smul,centeredField_orthogonal] at he
    simpa only [mul_comm] using he
  change HasDerivAt (fun t : ℝ => orthogonalPullback U
    (lpTranslation 2 ((c*t) • axis k) centeredField))
    (orthogonalPullback U (c • centeredFieldTranslationDerivative k)) 0 at hd
  rw [hfun] at hd
  exact hd.unique (centeredField_translation_axis_hasDerivAt_zero j)

private lemma field_axis_reflection (i l : Fin 3) :
    normalReflection (axis i) (axis l) =
      if l = i then -axis l else axis l := by
  rw [normalReflection_apply _ (axis_norm i)]
  have hi : ⟪axis i,axis l⟫_ℝ = if l = i then 1 else 0 := by
    simp [axis,EuclideanSpace.inner_single_left,
      EuclideanSpace.single,PiLp.single_apply,eq_comm]
  rw [hi]
  by_cases h : l = i
  · subst l
    simp only [ite_true]
    module
  · simp [h]

lemma centeredFieldSpatialGenerator_norm_eq (j k : Fin 3) :
    ‖centeredFieldTranslationDerivative j‖ = ‖centeredFieldTranslationDerivative k‖ := by
  let U : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap j k)
  have haxis : U (axis j) = (1 : ℝ) • axis k := by
    simpa only [U,axis,Equiv.swap_apply_left,one_smul] using
      EuclideanSpace.piLpCongrLeft_single (Equiv.swap j k) j (1 : ℝ)
  have h := centeredFieldSpatialGenerator_axis_covariance U j k 1 haxis
  rw [one_smul] at h
  have hn := congrArg norm h
  rw [(orthogonalPullback U).norm_map] at hn
  exact hn.symm

lemma centeredFieldSpatialGenerator_inner_eq_zero {j k : Fin 3} (hjk : j ≠ k) :
    ⟪centeredFieldTranslationDerivative j,centeredFieldTranslationDerivative k⟫_ℂ = 0 := by
  let U := normalReflection (axis j)
  have hj := centeredFieldSpatialGenerator_axis_covariance U j j (-1) (by
    simp only [U,field_axis_reflection,ite_true,neg_one_smul])
  have hk := centeredFieldSpatialGenerator_axis_covariance U k k 1 (by
    simp only [U,field_axis_reflection,Ne.symm hjk,ite_false,one_smul])
  have hj' : orthogonalPullback U (centeredFieldTranslationDerivative j) =
      -centeredFieldTranslationDerivative j := by
    apply neg_eq_iff_eq_neg.mp
    simpa only [neg_one_smul,map_neg] using hj
  rw [one_smul] at hk
  have he := (orthogonalPullback U).inner_map_map
    (centeredFieldTranslationDerivative j) (centeredFieldTranslationDerivative k)
  rw [hj',hk,inner_neg_left] at he
  linear_combination (-1/2 : ℂ) * he

lemma centeredFieldRealSpatialGenerator_norm_eq (j k : Fin 3) :
    ‖centeredFieldRealTranslationDerivative j‖ = ‖centeredFieldRealTranslationDerivative k‖ := by
  rw [← norm_hessianRealFieldInclusion (centeredFieldRealTranslationDerivative j),
    ← norm_hessianRealFieldInclusion (centeredFieldRealTranslationDerivative k),
    centeredFieldRealTranslationDerivative_inclusion,centeredFieldRealTranslationDerivative_inclusion]
  exact centeredFieldSpatialGenerator_norm_eq j k

/-- The literal derivative Gram constant; generators use −∂φ, which leaves G unchanged. -/
def fieldTranslationGramConstant : ℝ := ‖centeredFieldRealTranslationDerivative 0‖ ^ 2

lemma fieldTranslationGramConstant_pos : 0 < fieldTranslationGramConstant :=
  sq_pos_of_pos (norm_pos_iff.mpr (centeredFieldTranslationDerivatives_linearIndependent.ne_zero 0))

/-- Exact diagonal Gram identity for the real L² field derivatives. -/
theorem centeredFieldRealSpatialGenerator_gram (j k : Fin 3) :
    ⟪centeredFieldRealTranslationDerivative j,centeredFieldRealTranslationDerivative k⟫_ℝ =
      if j = k then fieldTranslationGramConstant else 0 := by
  by_cases hjk : j = k
  · subst k
    rw [ite_eq_left rfl,real_inner_self_eq_norm_sq,centeredFieldRealSpatialGenerator_norm_eq j 0]
    rfl
  · rw [ite_eq_right hjk]
    have h := hessianRealFieldInclusion_inner (centeredFieldRealTranslationDerivative j)
      (centeredFieldRealTranslationDerivative k)
    rw [centeredFieldRealTranslationDerivative_inclusion,centeredFieldRealTranslationDerivative_inclusion,
      centeredFieldSpatialGenerator_inner_eq_zero hjk] at h
    have hr := congrArg Complex.re h
    simpa only [Complex.zero_re,Complex.ofReal_re] using hr.symm

/-- The source τ=G^(-1/2)∂φ: the established x−a generator is −∂φ,
so the minus sign is essential. These are the real L² classes. -/
def fieldTranslationMode (j : Fin 3) :
    Lp ℝ 2 (volume : Measure ℝ³) :=
  (-(Real.sqrt fieldTranslationGramConstant)⁻¹) • centeredFieldRealTranslationDerivative j

lemma fieldTranslationMode_orthonormal : Orthonormal ℝ fieldTranslationMode := by
  classical
  apply orthonormal_iff_ite.mpr
  intro j k
  have hG := fieldTranslationGramConstant_pos
  have hs := Real.sq_sqrt hG.le
  have hr : Real.sqrt fieldTranslationGramConstant ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hG)
  simp only [fieldTranslationMode,real_inner_smul_left,real_inner_smul_right,
    centeredFieldRealSpatialGenerator_gram]
  by_cases hjk : j = k
  · simp only [ite_eq_left hjk]
    field_simp [hr]
    nlinarith [hs]
  · simp only [ite_eq_right hjk]
    ring

/-- Normalization preserves exactly the translation subspace. -/
lemma span_fieldTranslationMode :
    Submodule.span ℝ (Set.range fieldTranslationMode) = hessianTranslationSpace := by
  have hc : (-(Real.sqrt fieldTranslationGramConstant)⁻¹) ≠ 0 :=
    neg_ne_zero.mpr (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr fieldTranslationGramConstant_pos)))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨j,rfl⟩
    exact hessianTranslationSpace.smul_mem _ (Submodule.subset_span ⟨j,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro x ⟨j,rfl⟩
    have he : centeredFieldRealTranslationDerivative j =
        (-(Real.sqrt fieldTranslationGramConstant)⁻¹)⁻¹ • fieldTranslationMode j := by
      rw [fieldTranslationMode,smul_smul,inv_mul_cancel₀ hc,one_smul]
    rw [he]
    exact (Submodule.span ℝ (Set.range fieldTranslationMode)).smul_mem _
      (Submodule.subset_span ⟨j,rfl⟩)

end StrongCoupling.Pekar

end
