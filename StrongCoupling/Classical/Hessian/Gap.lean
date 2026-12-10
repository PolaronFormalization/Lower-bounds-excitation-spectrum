module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import StrongCoupling.Analysis.Riesz
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Modulus
public import StrongCoupling.Analysis.Sobolev.Mollification
public import StrongCoupling.Analysis.Sobolev.WeakGraph
public import StrongCoupling.Classical.Electron.EnergySpace
public import StrongCoupling.Classical.Electron.Gap
public import StrongCoupling.Classical.Electron.GroundState
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Functional.CrossDensity
public import StrongCoupling.Classical.Functional.Polarization
public import StrongCoupling.Classical.Functional.SecondVariation
public import StrongCoupling.Classical.Hessian.Constraints
public import StrongCoupling.Classical.Hessian.Operator.Definition
public import StrongCoupling.Classical.Hessian.Operator.RealFields
public import StrongCoupling.Classical.Hessian.Operator.Trace
public import StrongCoupling.Classical.Hessian.Operator.ZeroModes
public import StrongCoupling.Classical.Hessian.Radial.Composition
public import StrongCoupling.Classical.Hessian.RealForms
public import StrongCoupling.Classical.Hessian.Scaling
public import StrongCoupling.Classical.Minimizers.Centered
public import StrongCoupling.Classical.Hessian.Variations.Quadratic
public import StrongCoupling.Classical.Hessian.Variations.Remainder

/-!
# The three translation modes and the spectral gap
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Set
open scoped InnerProductSpace BigOperators
namespace StrongCoupling.Pekar
local notation "F" => Lp ℝ 2 (volume : Measure ℝ³)

private lemma real_inner_eq_re (x y : L²₃) :
    ⟪x,y⟫_ℝ = (⟪x,y⟫_ℂ).re := by
  have hr := norm_add_sq_real x y
  have hc := norm_add_sq (𝕜 := ℂ) x y
  change ‖x+y‖^2 = ‖x‖^2 + 2 * (⟪x,y⟫_ℂ).re + ‖y‖^2 at hc
  linarith

private def realInclusion : RealWeakSpace 1 →ₗ[ℝ] WeakSpace 1 where
  toFun := RealWeakSpace.toComplex
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

private def electronTranslationSpace : Submodule ℝ (WeakSpace 1) :=
  Submodule.span ℝ (Set.range (fun j : Fin 3 =>
    RealWeakSpace.toComplex (centeredRealDerivativeMode j)))

private instance : FiniteDimensional ℝ electronTranslationSpace :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

private lemma electronTranslationSpace_finrank :
    Module.finrank ℝ electronTranslationSpace ≤ 3 := by
  exact finrank_range_le_card (R := ℝ) (fun j : Fin 3 =>
    RealWeakSpace.toComplex (centeredRealDerivativeMode j))

private lemma complex_tangent_parts (z : WeakSpace 1)
    (ho : ⟪z.val (MultiIndex.zero 1),
      centeredMinimizer.val (MultiIndex.zero 1)⟫_ℂ = 0)
    (h k : RealWeakSpace 1)
    (hz : z = RealWeakSpace.toComplex h + Complex.I • RealWeakSpace.toComplex k) :
    ⟪centeredMinimizer.val (MultiIndex.zero 1),
      (RealWeakSpace.toComplex h).val (MultiIndex.zero 1)⟫_ℝ = 0 ∧
    ⟪(RealWeakSpace.toComplex k).val (MultiIndex.zero 1),
      centeredMinimizer.val (MultiIndex.zero 1)⟫_ℂ = 0 := by
  let u := RealWeakSpace.toComplex h
  let v := RealWeakSpace.toComplex k
  let q := centeredMinimizer.val (MultiIndex.zero 1)
  have hu := L2.inner_im_eq_zero_of_real_ae (u.val (MultiIndex.zero 1)) q
    (RealWeakSpace.coordinate_ae_real h (MultiIndex.zero 1))
    (RealWeakSpace.coordinate_ae_real centeredRealMinimizer (MultiIndex.zero 1))
  have hv := L2.inner_im_eq_zero_of_real_ae (v.val (MultiIndex.zero 1)) q
    (RealWeakSpace.coordinate_ae_real k (MultiIndex.zero 1))
    (RealWeakSpace.coordinate_ae_real centeredRealMinimizer (MultiIndex.zero 1))
  have hc : (u + Complex.I • v).val (MultiIndex.zero 1) =
      u.val (MultiIndex.zero 1) + Complex.I • v.val (MultiIndex.zero 1) := by
    have ha := (coordinate 1 (MultiIndex.zero 1)).map_add u (Complex.I • v)
    have hs := (coordinate 1 (MultiIndex.zero 1)).map_smul Complex.I v
    exact ha.trans (congrArg (fun w : L²₃ => u.val (MultiIndex.zero 1) + w) hs)
  change ⟪z.val (MultiIndex.zero 1), q⟫_ℂ = 0 at ho
  rw [hz, hc, inner_add_left, inner_smul_left] at ho
  have hr := congrArg Complex.re ho
  have hi := congrArg Complex.im ho
  simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
    Complex.conj_I, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, hu, hv, neg_zero, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, Complex.zero_re, Complex.zero_im] at hr hi
  refine ⟨?_, ?_⟩
  · rw [real_inner_comm, real_inner_eq_re]
    exact hr
  · apply Complex.ext
    · have hi0 : (⟪v.val (MultiIndex.zero 1), q⟫_ℂ).re = 0 := by linarith [hi]
      with_unfolding_all exact hi0
    · exact hv

/-- The complex tangent null vector is in the real translation span: the
imaginary component vanishes by the genuine electron gap. -/
private theorem complex_quartic_kernel (z : WeakSpace 1)
    (ho : ⟪z.val (MultiIndex.zero 1),
      centeredMinimizer.val (MultiIndex.zero 1)⟫_ℂ = 0)
    (hzero : quadraticForm z = 0) : z ∈ electronTranslationSpace := by
  obtain ⟨h,k,hz,_,_⟩ := exists_tangentChart_real_imag z
  obtain ⟨hh,hk⟩ := complex_tangent_parts z ho h k hz
  have hn := quadraticForm_nonneg (RealWeakSpace.toComplex h) hh
  rw [← physicalLinearizedRealForm_self] at hn
  have ha := electronForm_nonneg centeredMinimizer centeredMinimizer_mass
    centeredMinimizer_energy (RealWeakSpace.toComplex k)
  have hs := quarticQ_real_imag_split h k
  rw [← hz, hzero] at hs
  have hkzero : electronForm centeredMinimizer (RealWeakSpace.toComplex k) = 0 := by
    linarith
  have hhzero : physicalLinearizedRealForm h h = 0 := by linarith
  obtain ⟨γ,hγ,hgap⟩ := exists_electronForm_l2_gap centeredMinimizer
    centeredMinimizer_mass centeredMinimizer_energy hessianRealProfile
    hessianRealProfile_contDiff hessianRealProfile_pos hessianRealProfile_ae
  have hg := hgap (RealWeakSpace.toComplex k) hk
  rw [hkzero] at hg
  have hnorm : ‖(RealWeakSpace.toComplex k).val (MultiIndex.zero 1)‖ = 0 := by
    have hsq := nonpos_of_mul_nonpos_right hg hγ
    exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  have hk0 : RealWeakSpace.toComplex k = 0 := by
    apply weakSpace_zeroth_injective 1
    change (RealWeakSpace.toComplex k).val (MultiIndex.zero 1) = 0
    exact norm_eq_zero.mp hnorm
  rw [hk0, smul_zero, add_zero] at hz
  obtain ⟨c,hc⟩ := (constrainedHessian_kernel_iff h).mp ⟨hh,hhzero⟩
  rw [hz, hc]
  change realInclusion (∑ j : Fin 3, c j • centeredRealDerivativeMode j) ∈ _
  rw [map_sum]
  apply Submodule.sum_mem
  intro j hj
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)

private def fixedSpace : Submodule ℝ F :=
  (ContinuousLinearMap.id ℝ F - hessian).ker

private lemma fixed_eq (η : fixedSpace) : hessian η.val = η.val := by
  have h := η.property
  change η.val - hessian η.val = 0 at h
  exact (sub_eq_zero.mp h).symm

private lemma response_mem_translation (η : fixedSpace) :
    electronResponse η.val ∈ electronTranslationSpace := by
  let w := -electronResponse η.val
  have hw : w ∈ electronOrthogonal centeredMinimizer :=
    (electronOrthogonal centeredMinimizer).neg_mem (electronResponse_mem η.val)
  have ho := (mem_electronOrthogonal centeredMinimizer w).mp hw
  have hor : ⟪centeredMinimizer.val (MultiIndex.zero 1),
      w.val (MultiIndex.zero 1)⟫_ℝ = 0 := by
    rw [real_inner_comm, real_inner_eq_re, ho, Complex.zero_re]
  have hn := quadraticForm_nonneg w hor
  have hs := hessian_electron_square w hw η.val
  rw [← quadraticForm_eq_constrained] at hs
  simp only [w, neg_add_cancel, electronForm_zero, zero_add,
    fixed_eq η, real_inner_self_eq_norm_sq, sub_self] at hs
  have hz : quadraticForm w = 0 := by
    nlinarith [sq_nonneg ‖hessianRealFieldInclusion η.val -
      (2 : ℝ) • crossDensityField centeredMinimizer w‖]
  have hm := complex_quartic_kernel w ho hz
  have hh := electronTranslationSpace.neg_mem hm
  simpa only [w, neg_neg] using hh

private def kernelResponse : fixedSpace →ₗ[ℝ] electronTranslationSpace where
  toFun η := ⟨electronResponse η.val, response_mem_translation η⟩
  map_add' η ζ := Subtype.ext (electronResponse.map_add η.val ζ.val)
  map_smul' c η := Subtype.ext (electronResponse.map_smul c η.val)

private lemma kernelResponse_injective : Function.Injective kernelResponse := by
  intro η ζ he
  have hr := congrArg (fun z : electronTranslationSpace => z.val) he
  have hz : electronResponse (η.val - ζ.val) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr hr
  have hk : hessian (η.val - ζ.val) = η.val - ζ.val := by
    rw [map_sub, fixed_eq η, fixed_eq ζ]
  have hd := hessian_diagonal (η.val - ζ.val)
  rw [hk, hz, electronForm_zero, real_inner_self_eq_norm_sq] at hd
  have hv : η.val - ζ.val = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hd)
  exact Subtype.ext (sub_eq_zero.mp hv)

/-- The kernel of I − K on real fields is exactly the translation space. -/
theorem hessian_kernel_eq_translationSpace :
    (ContinuousLinearMap.id ℝ F - hessian).ker = hessianTranslationSpace := by
  have : FiniteDimensional ℝ fixedSpace := FiniteDimensional.of_injective
    kernelResponse kernelResponse_injective
  have hdim : Module.finrank ℝ fixedSpace ≤ 3 :=
    (LinearMap.finrank_le_finrank_of_injective kernelResponse_injective).trans electronTranslationSpace_finrank
  symm
  apply Submodule.eq_of_le_of_finrank_le (S₁ := hessianTranslationSpace)
    (S₂ := fixedSpace) hessianTranslationSpace_le_kernel
  change Module.finrank ℝ fixedSpace ≤ Module.finrank ℝ hessianTranslationSpace
  rw [finrank_hessianTranslationSpace]
  exact hdim

end StrongCoupling.Pekar

end

section

open MeasureTheory Set
open scoped InnerProductSpace NNReal
namespace StrongCoupling.Pekar
local notation "F" => Lp ℝ 2 (volume : Measure ℝ³)

/-- The concrete positive complement satisfies its precise norm/form bound. -/
theorem hessian_complement_norm_sq_le (x : F) :
    ‖x - hessian x‖ ^ 2 ≤
      ‖ContinuousLinearMap.id ℝ F - hessian‖ *
        ⟪x - hessian x, x⟫_ℝ := by
  let A := ContinuousLinearMap.id ℝ F - hessian
  have hA : A.IsPositive := hessian_complement_positive
  let B : LinearMap.BilinForm ℝ F :=
    { toFun := fun x =>
        { toFun := fun y => ⟪A x,y⟫_ℝ
          map_add' := fun y z => inner_add_right _ _ _
          map_smul' := fun c y => real_inner_smul_right _ _ _ }
      map_add' := by
        intro x y
        ext z
        change ⟪A (x+y),z⟫_ℝ = ⟪A x,z⟫_ℝ + ⟪A y,z⟫_ℝ
        rw [map_add,inner_add_left]
      map_smul' := by
        intro c x
        ext y
        change ⟪A (c • x),y⟫_ℝ = c * ⟪A x,y⟫_ℝ
        rw [map_smul,real_inner_smul_left] }
  have hq : 0 ≤ B x x := hA.inner_nonneg_left x
  have hc := LinearMap.BilinForm.apply_mul_apply_le_of_forall_zero_le B
    (fun y => hA.inner_nonneg_left y) x (A x)
  have hxy : B x (A x) = ‖A x‖ ^ 2 := by
    change ⟪A x,A x⟫_ℝ = ‖A x‖ ^ 2
    exact real_inner_self_eq_norm_sq (A x)
  have hyx : B (A x) x = ‖A x‖ ^ 2 := by
    have hs := hA.isSymmetric (A x) x
    change ⟪A (A x),x⟫_ℝ = ⟪A x,A x⟫_ℝ at hs
    exact hs.trans (real_inner_self_eq_norm_sq _)
  rw [hxy,hyx] at hc
  have hu : B (A x) (A x) ≤ ‖A‖ * ‖A x‖ ^ 2 := by
    calc
      _ ≤ ‖A (A x)‖ * ‖A x‖ := by
        change ⟪A (A x),A x⟫_ℝ ≤ ‖A (A x)‖ * ‖A x‖
        exact (le_abs_self _).trans (norm_inner_le_norm (𝕜 := ℝ) (A (A x)) (A x))
      _ ≤ (‖A‖ * ‖A x‖) * ‖A x‖ := mul_le_mul_of_nonneg_right (A.le_opNorm (A x)) (norm_nonneg _)
      _ = _ := by ring
  have ht := hc.trans (mul_le_mul_of_nonneg_left hu hq)
  change ‖A x‖ ^ 2 ≤ ‖A‖ * B x x
  by_cases hx : A x = 0
  · rw [hx,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (norm_nonneg _) hq
  · have hn : 0 < ‖A x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    by_contra hh
    have hp := mul_pos (sub_pos.mpr (lt_of_not_ge hh)) hn
    nlinarith

private abbrev complementSpace := hessianTranslationSpaceᗮ

private lemma complement_preserved (x : F) (hx : x ∈ complementSpace) :
    hessian x ∈ complementSpace := by
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro w hw
  have hs := hessian_traceEstimate.2.1.isSymmetric w x
  change ⟪hessian w,x⟫_ℝ = ⟪w,hessian x⟫_ℝ at hs
  rw [← hs, hessian_eq_self_on_translationSpace w hw]
  exact hx w hw

private def complementRestriction : complementSpace →L[ℝ] complementSpace :=
  hessian.restrict complement_preserved

private lemma complementRestriction_compact : IsCompactOperator complementRestriction := by
  change IsCompactOperator (hessian.toLinearMap.restrict complement_preserved)
  exact IsCompactOperator.restrict (f := hessian.toLinearMap)
    hessian_traceEstimate.1 complement_preserved
      hessianTranslationSpace.isClosed_orthogonal

private lemma complementRestriction_no_one :
    ¬ Module.End.HasEigenvalue complementRestriction.toLinearMap (1 : ℝ) := by
  intro he
  obtain ⟨x,hx⟩ := he.exists_hasEigenvector
  have hf := congrArg (fun y : complementSpace => y.val) hx.apply_eq_smul
  change hessian x.val = (1 : ℝ) • x.val at hf
  rw [one_smul] at hf
  have hk : x.val ∈ (ContinuousLinearMap.id ℝ F - hessian).ker := by
    change x.val - hessian x.val = 0
    rw [hf,sub_self]
  rw [hessian_kernel_eq_translationSpace] at hk
  have hh := (hessianTranslationSpace.mem_orthogonal x.val).mp x.property x.val hk
  rw [real_inner_self_eq_norm_sq] at hh
  have hz : x.val = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hh)
  exact hx.2 (Subtype.ext hz)

/-- Strict positivity off the translation kernel. The constant is
obtained from the compact restriction, with no supplied spectral gap. -/
theorem hessian_complement_gap :
    ∃ κ : ℝ, 0 < κ ∧ ∀ x : F, x ∈ hessianTranslationSpaceᗮ →
      κ * ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 - ⟪x,hessian x⟫_ℝ := by
  obtain ⟨C,hC⟩ := IsCompactOperator.antilipschitz_of_not_hasEigenvalue
    complementRestriction_compact (by norm_num : (1 : ℝ) ≠ 0) complementRestriction_no_one
  let A := ContinuousLinearMap.id ℝ F - hessian
  let c : ℝ := (C : ℝ) + 1
  let M : ℝ := ‖A‖ + 1
  have hc : 0 < c := by dsimp only [c]; positivity
  have hM : 0 < M := by dsimp only [M]; positivity
  have hden : 0 < c ^ 2 * M := mul_pos (sq_pos_of_pos hc) hM
  refine ⟨(c ^ 2 * M)⁻¹, inv_pos.mpr hden, ?_⟩
  intro y hy
  let x : complementSpace := ⟨y,hy⟩
  have hb : ‖y‖ ≤ (C : ℝ) * ‖A y‖ := by
    have hh := hC.le_mul_dist x 0
    have hh' : ‖x‖ ≤ (C : ℝ) * ‖complementRestriction x - x‖ := by
      simpa using hh
    change ‖y‖ ≤ (C : ℝ) * ‖hessian y - y‖ at hh'
    change ‖y‖ ≤ (C : ℝ) * ‖y-hessian y‖
    simpa only [norm_sub_rev] using hh'
  have hb' : ‖y‖ ≤ c * ‖A y‖ :=
    hb.trans (mul_le_mul_of_nonneg_right (by dsimp only [c]; linarith) (norm_nonneg _))
  have hs := mul_self_le_mul_self (norm_nonneg y) hb'
  have hs' : ‖y‖ ^ 2 ≤ c ^ 2 * ‖A y‖ ^ 2 := by nlinarith only [hs]
  have hq : 0 ≤ ⟪A y,y⟫_ℝ := hessian_complement_positive.inner_nonneg_left y
  have hn := hessian_complement_norm_sq_le y
  change ‖A y‖ ^ 2 ≤ ‖A‖ * ⟪A y,y⟫_ℝ at hn
  have hn' : ‖A y‖ ^ 2 ≤ M * ⟪A y,y⟫_ℝ :=
    hn.trans (mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith) hq)
  have ht : ‖y‖ ^ 2 ≤ (c ^ 2 * M) * ⟪A y,y⟫_ℝ := by
    calc
      _ ≤ c ^ 2 * ‖A y‖ ^ 2 := hs'
      _ ≤ c ^ 2 * (M * ⟪A y,y⟫_ℝ) := mul_le_mul_of_nonneg_left hn' (sq_nonneg c)
      _ = _ := by ring
  have he : ⟪A y,y⟫_ℝ = ‖y‖ ^ 2 - ⟪y,hessian y⟫_ℝ := by
    change ⟪y-hessian y,y⟫_ℝ = _
    rw [inner_sub_left,real_inner_self_eq_norm_sq,real_inner_comm (hessian y) y]
  rw [← he]
  exact (inv_mul_le_iff₀ hden).mpr ht

end StrongCoupling.Pekar

end
