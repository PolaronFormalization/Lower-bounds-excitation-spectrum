module

public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Hessian.Modes.Covariance
public import StrongCoupling.Classical.Hessian.Operator.Orthogonality

/-!
# Orthogonality of the three translation modes

Reflection makes distinct coordinate modes orthogonal. Rotation covariance gives
equal norms and a strictly positive common diagonal in the Gram matrix.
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

private theorem translation_realDerivativeMode_congr
    {n m : ℝ³} (he : n = m)
    (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) :
    translationMode n hn =
      translationMode m hm := by
  subst m
  rfl

private lemma translation_profile_orthogonal
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (n x : ℝ³) :
    halfSpaceModeProfile n (U x) =
      halfSpaceModeProfile (U.symm n) x := by
  have hi := U.inner_map_map (U.symm n) x
  simp only [U.apply_symm_apply] at hi
  unfold halfSpaceModeProfile
  rw [U.norm_map, ← hi]

theorem halfSpaceGround_mode_orthogonal
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (n : ℝ³) :
    orthogonalIsometry U (halfSpaceModeSobolev n) =
      halfSpaceModeSobolev (U.symm n) := by
  apply weakSpace_zeroth_injective 1
  change (orthogonalIsometry U (halfSpaceModeSobolev n)).val
    (MultiIndex.zero 1) =
    (halfSpaceModeSobolev (U.symm n)).val
      (MultiIndex.zero 1)
  rw [orthogonalIsometry_zero]
  apply Lp.ext
  have ha := (U.measurePreserving).quasiMeasurePreserving.ae
    (halfSpaceModeSobolev_zeroth_ae n)
  have hne : ∀ᵐ x : ℝ³ ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [orthogonalPullback_ae U
      ((halfSpaceModeSobolev n).val (MultiIndex.zero 1)),
    ha, halfSpaceModeSobolev_zeroth_ae (U.symm n), hne]
      with x hp hn hx hx0
  rw [hp, hn, hx]
  have hUx : U x ≠ 0 := by
    intro he
    have hz := congrArg (fun y : ℝ³ => ‖y‖) he
    rw [U.norm_map] at hz
    exact hx0 (norm_eq_zero.mp (by simpa only [norm_zero] using hz))
  rw [← halfSpaceModeProfile_eq_neg_derivative n hUx,
    ← halfSpaceModeProfile_eq_neg_derivative (U.symm n) hx0,
    translation_profile_orthogonal U n x]

theorem translationMode_zeroth_ne_zero
    (n : ℝ³) (hn : ‖n‖ = 1) :
    (translationMode n hn).val
      (MultiIndex.zero 1) ≠ 0 := by
  intro hz
  have hae := translationMode_zeroth_ae n hn
  change (translationMode n hn).val
    (MultiIndex.zero 1) =ᵐ[volume]
      (fun x => fderiv ℝ unitChoquardRepresentative x n) at hae
  rw [hz] at hae
  have hzero : (fun x : ℝ³ =>
      fderiv ℝ unitChoquardRepresentative x n) =ᵐ[volume]
      (fun _ => (0 : ℂ)) := by
    filter_upwards [hae.symm] with x hx
    simpa using hx
  have hcont : Continuous (fun x : ℝ³ =>
      fderiv ℝ unitChoquardRepresentative x n) := by
    have hd : ContDiff ℝ ∞ (fderiv ℝ unitChoquardRepresentative) :=
      (contDiff_infty_iff_fderiv.mp unitChoquardRepresentative_contDiff).2
    exact (hd.clm_apply contDiff_const).continuous
  have he := congrFun (continuous_eq_of_ae_eq_volume hcont continuous_const hzero) n
  have hnH : n ∈ positiveNormalHalfSpace n := by
    change 0 < ⟪n, n⟫_ℝ
    rw [real_inner_self_eq_norm_sq, hn]
    norm_num
  have hp := halfSpaceModeRepresentative_pos n hnH
  change 0 < (-fderiv ℝ unitChoquardRepresentative n n).re at hp
  rw [he] at hp
  norm_num at hp

theorem translationMode_toComplex
    (n : ℝ³) (hn : ‖n‖ = 1) :
    RealWeakSpace.toComplex
      (translationMode n hn) =
        -halfSpaceModeSobolev n := by
  have he : RealWeakSpace.toComplex
      (-halfSpaceGround_realMode n hn) =
        -RealWeakSpace.toComplex
          (halfSpaceGround_realMode n hn) := by
    apply Subtype.ext
    rfl
  change RealWeakSpace.toComplex
    (-halfSpaceGround_realMode n hn) = _
  rw [he, halfSpaceGround_realMode_toComplex]

theorem translationMode_orthogonal
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (n : ℝ³) (hn : ‖n‖ = 1) :
    realOrthogonalIsometry U
        (translationMode n hn) =
      translationMode (U.symm n)
        (by simpa only [U.symm.norm_map] using hn) := by
  apply Subtype.ext
  have hcomm (g : RealWeakSpace 1) :
      RealWeakSpace.toComplex (realOrthogonalIsometry U g) =
        orthogonalIsometry U (RealWeakSpace.toComplex g) := by
    apply Subtype.ext
    rfl
  have he : RealWeakSpace.toComplex
      (realOrthogonalIsometry U
        (translationMode n hn)) =
      RealWeakSpace.toComplex
        (translationMode (U.symm n)
          (by simpa only [U.symm.norm_map] using hn)) := by
    rw [hcomm, translationMode_toComplex,
      map_neg, halfSpaceGround_mode_orthogonal,
      translationMode_toComplex]
  exact congrArg (fun g : WeakSpace 1 => g.val) he

private lemma translation_axis_reflection (i j : Fin 3) :
    normalReflection (axis i) (axis j) =
      if j = i then -axis j else axis j := by
  rw [normalReflection_apply _ (axis_norm i)]
  have hi : ⟪axis i, axis j⟫_ℝ =
      if j = i then 1 else 0 := by
    simp [axis, EuclideanSpace.inner_single_left,
      EuclideanSpace.single, PiLp.single_apply, eq_comm]
  rw [hi]
  by_cases h : j = i
  · subst j
    simp only [ite_true]
    module
  · simp [h]

private lemma translation_axis_reflection_symm (i j : Fin 3) :
    (normalReflection (axis i)).symm (axis j) =
      if j = i then -axis j else axis j := by
  rw [normalReflection, Submodule.reflection_symm]
  exact translation_axis_reflection i j

theorem translationGram_offDiagonal
    {i j : Fin 3} (hij : i ≠ j) :
    ⟪(translationMode (axis i)
        (axis_norm i)).val (MultiIndex.zero 1),
      (translationMode (axis j)
        (axis_norm j)).val (MultiIndex.zero 1)⟫_ℂ = 0 := by
  let U := normalReflection (axis i)
  let gi := translationMode (axis i)
    (axis_norm i)
  let gj := translationMode (axis j)
    (axis_norm j)
  have hUj : U.symm (axis j) = axis j := by
    simp only [U, translation_axis_reflection_symm, Ne.symm hij, ite_false]
  have hi : realOrthogonalIsometry U gi = -gi := by
    have hodd := (mem_oddKernel_iff_eq_smul_translationMode
      (axis i) (axis_norm i) gi).mpr
        ⟨1, by change gi = (1 : ℝ) • gi; simp⟩
    exact hodd.1
  have hj : realOrthogonalIsometry U gj = gj := by
    have he := translationMode_orthogonal U
      (axis j) (axis_norm j)
    exact he.trans (translation_realDerivativeMode_congr hUj _ _)
  have he := (orthogonalPullback U).inner_map_map
    (gi.val (MultiIndex.zero 1))
    (gj.val (MultiIndex.zero 1))
  rw [← realOrthogonalIsometry_zero U gi,
    ← realOrthogonalIsometry_zero U gj, hi, hj,
    Submodule.coe_neg] at he
  change ⟪-gi.val (MultiIndex.zero 1),
    gj.val (MultiIndex.zero 1)⟫_ℂ = _ at he
  rw [inner_neg_left] at he
  change ⟪gi.val (MultiIndex.zero 1),
    gj.val (MultiIndex.zero 1)⟫_ℂ = 0
  linear_combination (-1 / 2 : ℂ) * he

theorem translationGram_norm_eq (i j : Fin 3) :
    ‖(translationMode (axis i)
        (axis_norm i)).val (MultiIndex.zero 1)‖ =
      ‖(translationMode (axis j)
        (axis_norm j)).val (MultiIndex.zero 1)‖ := by
  classical
  let U : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  have haxis : U (axis j) = axis i := by
    simpa only [U, axis, Equiv.swap_apply_right] using
      EuclideanSpace.piLpCongrLeft_single (Equiv.swap i j) j (1 : ℝ)
  have haxis' : U.symm (axis i) = axis j := by
    have he := congrArg U.symm haxis
    simpa only [U.symm_apply_apply] using he.symm
  have he := congrArg
    (fun g : RealWeakSpace 1 => ‖g.val (MultiIndex.zero 1)‖)
    (translationMode_orthogonal U
      (axis i) (axis_norm i))
  have hm : translationMode (U.symm (axis i))
      (by simpa only [U.symm.norm_map] using (axis_norm i)) =
      translationMode (axis j)
        (axis_norm j) :=
    translation_realDerivativeMode_congr haxis' _ _
  rw [hm, realOrthogonalIsometry_zero,
    (orthogonalPullback U).norm_map] at he
  exact he

def translationGramConstant : ℝ :=
  ‖(translationMode (axis 0)
    (axis_norm 0)).val (MultiIndex.zero 1)‖ ^ 2

theorem translationGramConstant_pos :
    0 < translationGramConstant := by
  unfold translationGramConstant
  exact sq_pos_of_pos (norm_pos_iff.mpr
    (translationMode_zeroth_ne_zero
      (axis 0) (axis_norm 0)))

theorem translationGram_eq_diagonal (i j : Fin 3) :
    (⟪(translationMode (axis i)
        (axis_norm i)).val (MultiIndex.zero 1),
      (translationMode (axis j)
        (axis_norm j)).val (MultiIndex.zero 1)⟫_ℂ).re =
      if i = j then translationGramConstant else 0 := by
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    rw [inner_self_eq_norm_sq_to_K]
    change ((‖(translationMode (axis i)
      (axis_norm i)).val (MultiIndex.zero 1)‖ : ℂ) ^ 2).re = _
    rw [← Complex.ofReal_pow, Complex.ofReal_re,
      translationGram_norm_eq i 0]
    rfl
  · simp only [hij, ite_false,
      translationGram_offDiagonal hij, Complex.zero_re]

end StrongCoupling.Pekar

end
