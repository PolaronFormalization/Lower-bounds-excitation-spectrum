module

public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Analysis.Sobolev.Polarization
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Hessian.Modes.Gram
public import StrongCoupling.Classical.Hessian.Radial.Bootstrap
public import StrongCoupling.Classical.Hessian.Radial.Kernel

/-!
# Reconstruction of the translation kernel

Subtract the three coordinate components from a null vector. Its odd parts vanish
in every direction, leaving a radial null vector, which must vanish by radial
nondegeneracy.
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
open scoped InnerProductSpace ContDiff
namespace StrongCoupling.Pekar

private def translation_realInclusionCLM :
    RealWeakSpace 1 →L[ℝ] WeakSpace 1 :=
  LinearMap.mkContinuous
    { toFun := RealWeakSpace.toComplex
      map_add' := fun h k => Subtype.ext rfl
      map_smul' := fun t h => Subtype.ext rfl }
    1
    (fun h => by
      change ‖RealWeakSpace.toComplex h‖ ≤ 1 * ‖h‖
      rw [RealWeakSpace.norm_toComplex, one_mul])

private def translation_realCoordinate (β : MultiIndex 1) :
    RealWeakSpace 1 →L[ℝ] L²₃ :=
  ((coordinate 1 β).restrictScalars ℝ).comp translation_realInclusionCLM

private lemma translation_realCoordinate_apply
    (β : MultiIndex 1) (h : RealWeakSpace 1) :
    translation_realCoordinate β h = h.val β := rfl

private lemma translation_re_complex_smul (r : ℝ) (z : ℂ) :
    (((r : ℂ) • z)).re = r * z.re := by
  simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

private lemma translation_re_ofReal_mul (r : ℝ) (z : ℂ) :
    ((r : ℂ) * z).re = r * z.re := by
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

private lemma translation_linearizedSource_add (g l : WeakSpace 1) :
    unitLinearizedSource (g + l) =
      unitLinearizedSource g + unitLinearizedSource l := by
  apply Lp.ext
  filter_upwards [unitLinearizedSource_ae (g + l),
    unitLinearizedSource_ae g, unitLinearizedSource_ae l,
    Lp.coeFn_add (unitLinearizedSource g) (unitLinearizedSource l),
    Lp.coeFn_add (g.val (MultiIndex.zero 1))
      (l.val (MultiIndex.zero 1))]
      with x hs hg hl hsrc hz
  change (g + l).val (MultiIndex.zero 1) x =
    g.val (MultiIndex.zero 1) x +
      l.val (MultiIndex.zero 1) x at hz
  rw [hs, hsrc]
  simp only [Pi.add_apply]
  rw [hg, hl, hz, unitLinearizedCoulomb_add]
  ring

private lemma translation_testPairing_add_left
    (g l k : WeakSpace 1) :
    unitLinearizedTestPairing (g + l) k =
      unitLinearizedTestPairing g k + unitLinearizedTestPairing l k := by
  have hz : (g + l).val (MultiIndex.zero 1) =
      g.val (MultiIndex.zero 1) +
        l.val (MultiIndex.zero 1) := by
    change coordinate 1 (MultiIndex.zero 1) (g + l) = _
    rw [map_add]
    rfl
  unfold unitLinearizedTestPairing
  rw [map_add, translation_linearizedSource_add, hz,
    inner_add_left, inner_add_left, inner_add_left]
  ring

private lemma translation_toComplex_add (h l : RealWeakSpace 1) :
    RealWeakSpace.toComplex (h + l) =
      RealWeakSpace.toComplex h + RealWeakSpace.toComplex l := by
  apply Subtype.ext
  rfl

private lemma translation_realForm_add_left
    (h l k : RealWeakSpace 1) :
    unitLinearizedRealForm (h + l) k =
      unitLinearizedRealForm h k + unitLinearizedRealForm l k := by
  unfold unitLinearizedRealForm
  rw [translation_toComplex_add, translation_testPairing_add_left,
    Complex.add_re]

private lemma translation_realForm_sum_left
    (c : Fin 3 → ℝ) (k : RealWeakSpace 1) :
    unitLinearizedRealForm
        (∑ j : Fin 3, c j •
          translationMode (axis j)
            (axis_norm j)) k =
      ∑ j : Fin 3, c j *
        unitLinearizedRealForm
          (translationMode (axis j)
            (axis_norm j)) k := by
  classical
  have hz : unitLinearizedRealForm (0 : RealWeakSpace 1) k = 0 := by
    have hs := unitLinearizedRealForm_smul_left 0
      (translationMode (axis 0)
        (axis_norm 0)) k
    simpa only [zero_smul, zero_mul] using hs
  suffices hfin : ∀ s : Finset (Fin 3),
      unitLinearizedRealForm
          (∑ j ∈ s, c j •
            translationMode (axis j)
              (axis_norm j)) k =
        ∑ j ∈ s, c j *
          unitLinearizedRealForm
            (translationMode (axis j)
              (axis_norm j)) k by
    exact hfin Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, hz]
  | @insert j s hjs ih =>
      rw [Finset.sum_insert hjs, Finset.sum_insert hjs,
        translation_realForm_add_left,
        unitLinearizedRealForm_smul_left, ih]

private def translation_axisMode (j : Fin 3) : RealWeakSpace 1 :=
  translationMode (axis j) (axis_norm j)

private def translation_coefficient (h : RealWeakSpace 1) (j : Fin 3) : ℝ :=
  (⟪h.val (MultiIndex.zero 1),
    (translation_axisMode j).val (MultiIndex.zero 1)⟫_ℂ).re /
      translationGramConstant

private def translation_remainder (h : RealWeakSpace 1) :
    RealWeakSpace 1 :=
  h - ∑ j : Fin 3, translation_coefficient h j • translation_axisMode j

private lemma translation_remainder_null (h : RealWeakSpace 1)
    (hnull : ∀ k : RealWeakSpace 1, unitLinearizedRealForm h k = 0) :
    ∀ k : RealWeakSpace 1,
      unitLinearizedRealForm (translation_remainder h) k = 0 := by
  intro k
  let s := ∑ j : Fin 3, translation_coefficient h j • translation_axisMode j
  have hs : unitLinearizedRealForm s k = 0 := by
    dsimp only [s, translation_axisMode]
    rw [translation_realForm_sum_left]
    apply Finset.sum_eq_zero
    intro j _
    have hj := (mem_oddKernel_iff_eq_smul_translationMode
      (axis j) (axis_norm j)
      (translationMode (axis j)
        (axis_norm j))).mpr
        ⟨1, by simp⟩
    rw [hj.2 k, mul_zero]
  have hneg : unitLinearizedRealForm (-s) k =
      -unitLinearizedRealForm s k := by
    have he := unitLinearizedRealForm_smul_left (-1) s k
    simpa only [neg_one_smul, neg_mul, one_mul] using he
  change unitLinearizedRealForm (h - s) k = 0
  rw [sub_eq_add_neg, translation_realForm_add_left, hneg, hnull, hs]
  ring

private lemma translation_remainder_zeroth (h : RealWeakSpace 1) :
    (translation_remainder h).val (MultiIndex.zero 1) =
      h.val (MultiIndex.zero 1) -
        ∑ j : Fin 3, translation_coefficient h j •
          (translation_axisMode j).val (MultiIndex.zero 1) := by
  change translation_realCoordinate (MultiIndex.zero 1)
    (translation_remainder h) = _
  unfold translation_remainder
  rw [map_sub, map_sum]
  simp only [map_smul, translation_realCoordinate_apply]

private lemma translation_remainder_orthogonal_axis
    (h : RealWeakSpace 1) (i : Fin 3) :
    (⟪(translation_remainder h).val (MultiIndex.zero 1),
      (translation_axisMode i).val (MultiIndex.zero 1)⟫_ℂ).re = 0 := by
  let A := translationGramConstant
  let c := translation_coefficient h
  let d := fun j : Fin 3 => (translation_axisMode j).val (MultiIndex.zero 1)
  have hA : A ≠ 0 := translationGramConstant_pos.ne'
  have hpair : (⟪h.val (MultiIndex.zero 1), d i⟫_ℂ).re = c i * A := by
    change (⟪h.val (MultiIndex.zero 1), d i⟫_ℂ).re =
      (⟪h.val (MultiIndex.zero 1), d i⟫_ℂ).re / A * A
    exact (div_mul_cancel₀ _ hA).symm
  have hsum : (⟪∑ j : Fin 3, c j • d j, d i⟫_ℂ).re = c i * A := by
    rw [sum_inner]
    change Complex.reCLM (∑ j : Fin 3, ⟪c j • d j, d i⟫_ℂ) = _
    rw [map_sum]
    simp only [Complex.reCLM_apply]
    have hscalar : (∑ j : Fin 3, (⟪c j • d j, d i⟫_ℂ).re) =
        ∑ j : Fin 3, c j * (⟪d j, d i⟫_ℂ).re := by
      apply Finset.sum_congr rfl
      intro j _
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_left]
      exact translation_re_complex_smul (c j) _
    rw [hscalar]
    have hg (j : Fin 3) : (⟪d j, d i⟫_ℂ).re =
        if j = i then A else 0 := by
      exact translationGram_eq_diagonal j i
    simp_rw [hg]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  rw [translation_remainder_zeroth, inner_sub_left, Complex.sub_re,
    hpair, hsum]
  ring

private lemma translation_remainder_orthogonal_direction
    (h : RealWeakSpace 1)
    (n : ℝ³) (hn : ‖n‖ = 1) :
    (⟪(translation_remainder h).val (MultiIndex.zero 1),
      (translationMode n hn).val
        (MultiIndex.zero 1)⟫_ℂ).re = 0 := by
  have hsum := translationMode_axis_sum n hn
  have hcoord' : (translationMode n hn).val
      (MultiIndex.zero 1) =
      ∑ j : Fin 3, (n j : ℝ) •
        (translation_axisMode j).val (MultiIndex.zero 1) := by
    change translation_realCoordinate (MultiIndex.zero 1)
      (translationMode n hn) = _
    rw [hsum, map_sum]
    simp only [map_smul, translation_realCoordinate_apply, translation_axisMode]
  rw [hcoord', inner_sum]
  change Complex.reCLM (∑ j : Fin 3,
    ⟪(translation_remainder h).val (MultiIndex.zero 1),
      (n j : ℝ) • (translation_axisMode j).val
        (MultiIndex.zero 1)⟫_ℂ) = 0
  rw [map_sum]
  simp only [Complex.reCLM_apply]
  apply Finset.sum_eq_zero
  intro j _
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_right]
  rw [Complex.real_smul]
  have hz : (⟪(translation_remainder h).val (MultiIndex.zero 1),
      (translation_axisMode j).val (MultiIndex.zero 1)⟫_ℂ).re = 0 :=
    translation_remainder_orthogonal_axis h j
  calc
    ((n j : ℂ) * ⟪(translation_remainder h).val (MultiIndex.zero 1),
      (translation_axisMode j).val (MultiIndex.zero 1)⟫_ℂ).re =
        (n j : ℝ) *
          (⟪(translation_remainder h).val (MultiIndex.zero 1),
            (translation_axisMode j).val (MultiIndex.zero 1)⟫_ℂ).re :=
      translation_re_ofReal_mul _ _
    _ = 0 := by rw [hz, mul_zero]

private lemma translation_realForm_sub_left
    (h l k : RealWeakSpace 1) :
    unitLinearizedRealForm (h - l) k =
      unitLinearizedRealForm h k - unitLinearizedRealForm l k := by
  have he := unitLinearizedRealForm_smul_left (-1) l k
  rw [sub_eq_add_neg, translation_realForm_add_left]
  simpa only [neg_one_smul, neg_mul, one_mul, sub_eq_add_neg] using
    congrArg (fun t : ℝ => unitLinearizedRealForm h k + t) he

/-- Orthogonality to the coordinate modes makes the remainder invariant under each
reflection. -/
private theorem translation_remainder_reflection
    (h : RealWeakSpace 1)
    (hnull : ∀ k : RealWeakSpace 1, unitLinearizedRealForm h k = 0)
    (n : ℝ³) (hn : ‖n‖ = 1) :
    realOrthogonalIsometry (normalReflection n) (translation_remainder h) =
      translation_remainder h := by
  let r := translation_remainder h
  let T := realOrthogonalIsometry (normalReflection n)
  let m := translationMode n hn
  let d := r - T r
  have hrnull := translation_remainder_null h hnull
  have hTnull := halfSpaceGround_realNull_orthogonal
    (normalReflection n) r hrnull
  have hdnull : ∀ k : RealWeakSpace 1, unitLinearizedRealForm d k = 0 := by
    intro k
    change unitLinearizedRealForm (r - T r) k = 0
    rw [translation_realForm_sub_left, hrnull, hTnull, sub_self]
  have hdodd : realOrthogonalIsometry (normalReflection n) d = -d :=
    realNormalDifference_odd n r
  obtain ⟨c, hc⟩ := (mem_oddKernel_iff_eq_smul_translationMode
    n hn d).mp ⟨hdodd, hdnull⟩
  change d = c • m at hc
  have hm : T m = -m :=
    ((mem_oddKernel_iff_eq_smul_translationMode n hn m).mpr
      ⟨1, by change m = (1 : ℝ) • m; simp⟩).1
  have horth : (⟪r.val (MultiIndex.zero 1),
      m.val (MultiIndex.zero 1)⟫_ℂ).re = 0 :=
    translation_remainder_orthogonal_direction h n hn
  have he := (orthogonalPullback (normalReflection n)).inner_map_map
    (r.val (MultiIndex.zero 1)) (m.val (MultiIndex.zero 1))
  rw [← realOrthogonalIsometry_zero (normalReflection n) r,
    ← realOrthogonalIsometry_zero (normalReflection n) m] at he
  change ⟪(T r).val (MultiIndex.zero 1),
    (T m).val (MultiIndex.zero 1)⟫_ℂ = _ at he
  rw [hm] at he
  change ⟪(T r).val (MultiIndex.zero 1),
    -m.val (MultiIndex.zero 1)⟫_ℂ = _ at he
  have href := congrArg Complex.re he
  rw [inner_neg_right, Complex.neg_re, horth] at href
  have hTorth : (⟪(T r).val (MultiIndex.zero 1),
      m.val (MultiIndex.zero 1)⟫_ℂ).re = 0 := neg_eq_zero.mp href
  have hdorth : (⟪d.val (MultiIndex.zero 1),
      m.val (MultiIndex.zero 1)⟫_ℂ).re = 0 := by
    have hz : d.val (MultiIndex.zero 1) =
        r.val (MultiIndex.zero 1) - (T r).val (MultiIndex.zero 1) := by
      change translation_realCoordinate (MultiIndex.zero 1) (r - T r) = _
      rw [map_sub]
      rfl
    rw [hz, inner_sub_left, Complex.sub_re, horth, hTorth, sub_self]
  have hcm : (⟪(c • m).val (MultiIndex.zero 1),
      m.val (MultiIndex.zero 1)⟫_ℂ).re =
      c * ‖m.val (MultiIndex.zero 1)‖ ^ 2 := by
    have hz : (c • m).val (MultiIndex.zero 1) =
        c • m.val (MultiIndex.zero 1) := by
      change translation_realCoordinate (MultiIndex.zero 1) (c • m) = _
      rw [map_smul]
      rfl
    rw [hz, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_left]
    rw [Complex.real_smul]
    exact (translation_re_ofReal_mul c _).trans
      (congrArg (fun t : ℝ => c * t)
        (norm_sq_eq_re_inner (𝕜 := ℂ) (m.val (MultiIndex.zero 1))).symm)
  rw [hc, hcm] at hdorth
  have hnorm : ‖m.val (MultiIndex.zero 1)‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr
      (translationMode_zeroth_ne_zero n hn))
  have hc0 : c = 0 := (mul_eq_zero.mp hdorth).resolve_right hnorm
  have hd0 : d = 0 := by rw [hc, hc0, zero_smul]
  exact (sub_eq_zero.mp hd0).symm

private lemma translation_equal_radius_reflection
    (x y : ℝ³) (hne : x ≠ y) (hnorm : ‖x‖ = ‖y‖) :
    ∃ n : ℝ³, ‖n‖ = 1 ∧ normalReflection n x = y := by
  let v := x - y
  have hv : v ≠ 0 := sub_ne_zero.mpr hne
  have hvnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let n := ‖v‖⁻¹ • v
  have hn : ‖n‖ = 1 := by
    change ‖‖v‖⁻¹ • v‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ hvnorm
  have hs : (ℝ ∙ n) = ℝ ∙ v :=
    Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero hvnorm)) v
  refine ⟨n, hn, ?_⟩
  unfold normalReflection
  have he := congrArg (fun S : Submodule ℝ ℝ³ =>
    Sᗮ.reflection x) hs
  exact he.trans (Submodule.reflection_sub hnorm)

/-- The remainder is radial. Continuity upgrades almost-everywhere symmetry to pointwise
symmetry separately for each fixed reflection. -/
private theorem translation_remainder_radial
    (h : RealWeakSpace 1)
    (hnull : ∀ k : RealWeakSpace 1, unitLinearizedRealForm h k = 0) :
    ∀ U : ℝ³ ≃ₗᵢ[ℝ] ℝ³,
      orthogonalPullback U ((translation_remainder h).val (MultiIndex.zero 1)) =
        (translation_remainder h).val (MultiIndex.zero 1) := by
  let r := translation_remainder h
  have hrnull := translation_remainder_null h hnull
  obtain ⟨P, hPsmooth, hPae⟩ := exists_unitLinearized_smooth_real
    (RealWeakSpace.toComplex r)
    (RealWeakSpace.coordinate_ae_real r (MultiIndex.zero 1))
    (weakLaplacianEquation_of_unitLinearizedRealForm_null r hrnull)
  change r.val (MultiIndex.zero 1) =ᵐ[volume]
    (fun x => (P x : ℂ)) at hPae
  have hreflect (n : ℝ³) (hn : ‖n‖ = 1) :
      ∀ x, P (normalReflection n x) = P x := by
    let U := normalReflection n
    have hrfix : orthogonalPullback U (r.val (MultiIndex.zero 1)) =
        r.val (MultiIndex.zero 1) := by
      rw [← realOrthogonalIsometry_zero U r]
      exact congrArg (fun v : RealWeakSpace 1 =>
        v.val (MultiIndex.zero 1)) (translation_remainder_reflection h hnull n hn)
    have hPcomp := (U.measurePreserving).quasiMeasurePreserving.ae hPae
    have hae : (fun x => (P (U x) : ℂ)) =ᵐ[volume] (fun x => (P x : ℂ)) := by
      have hpb := orthogonalPullback_ae U (r.val (MultiIndex.zero 1))
      rw [hrfix] at hpb
      filter_upwards [hPae, hPcomp, hpb] with x hx hUx hp
      exact hUx.symm.trans (hp.symm.trans hx)
    have he := continuous_eq_of_ae_eq_volume
      (Complex.continuous_ofReal.comp (hPsmooth.continuous.comp U.continuous))
      (Complex.continuous_ofReal.comp hPsmooth.continuous) hae
    intro x
    exact Complex.ofReal_injective (congrFun he x)
  have hrad (x y : ℝ³) (hnorm : ‖x‖ = ‖y‖) : P x = P y := by
    by_cases hxy : x = y
    · rw [hxy]
    obtain ⟨n, hn, he⟩ := translation_equal_radius_reflection x y hxy hnorm
    have hp := hreflect n hn x
    rw [he] at hp
    exact hp.symm
  intro U
  change orthogonalPullback U (r.val (MultiIndex.zero 1)) =
    r.val (MultiIndex.zero 1)
  apply Lp.ext
  have hPcomp := (U.measurePreserving).quasiMeasurePreserving.ae hPae
  filter_upwards [orthogonalPullback_ae U (r.val (MultiIndex.zero 1)),
    hPae, hPcomp] with x hp hx hUx
  rw [hp, hUx, hx]
  exact congrArg Complex.ofReal (hrad (U x) x (U.norm_map x))

/-- Every real null vector is a linear combination of the three translation modes in H¹.
-/
theorem exists_translation_sum_of_real_null
    (h : RealWeakSpace 1)
    (hnull : ∀ k : RealWeakSpace 1, unitLinearizedRealForm h k = 0) :
    ∃ c : Fin 3 → ℝ, h = ∑ j : Fin 3, c j •
      translationMode (axis j) (axis_norm j) := by
  have hz := unitLinearized_real_form_radial_kernel_trivial
    (translation_remainder h) (translation_remainder_radial h hnull)
    (translation_remainder_null h hnull)
  refine ⟨translation_coefficient h, ?_⟩
  exact sub_eq_zero.mp hz

/-- Every finite translation combination is null for the full form. -/
theorem real_null_translation_sum
    (c : Fin 3 → ℝ) (k : RealWeakSpace 1) :
    unitLinearizedRealForm (∑ j : Fin 3, c j •
      translationMode (axis j) (axis_norm j)) k = 0 := by
  rw [translation_realForm_sum_left]
  apply Finset.sum_eq_zero
  intro j _
  have hj := ((mem_oddKernel_iff_eq_smul_translationMode
    (axis j) (axis_norm j)
    (translationMode (axis j) (axis_norm j))).mpr
    ⟨1, by simp⟩).2 k
  rw [hj, mul_zero]

end StrongCoupling.Pekar

end
