module

public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Analysis.Sobolev.OddGraph
public import StrongCoupling.Analysis.Sobolev.OddRestriction
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Hessian.Radial.Decay
public import StrongCoupling.Classical.Hessian.Radial.DilationDomain

/-!
# The positive translation profile

The negative directional derivative of the radial Choquard profile is positive on
the open half-space. Its odd symmetry gives the zero boundary condition.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open scoped InnerProductSpace
namespace StrongCoupling.Pekar

def halfSpaceModeProfile (n x : ℝ³) : ℝ :=
  -deriv unitChoquardRadialProfile ‖x‖ * ⟪n, x⟫_ℝ / ‖x‖

lemma halfSpaceModeProfile_pos (n : ℝ³)
    {x : ℝ³} (hx : x ∈ positiveNormalHalfSpace n) :
    0 < halfSpaceModeProfile n x := by
  change 0 < ⟪n, x⟫_ℝ at hx
  have hx0 : x ≠ 0 := by
    intro h
    simp only [h, inner_zero_right, lt_self_iff_false] at hx
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  exact div_pos (mul_pos (neg_pos.mpr
    (unitChoquardRadialProfile_deriv_neg hn)) hx) hn

lemma halfSpaceModeProfile_odd (n : ℝ³)
    (hn : ‖n‖ = 1) (x : ℝ³) :
    halfSpaceModeProfile n (normalReflection n x) =
      -halfSpaceModeProfile n x := by
  have hc : ⟪n, normalReflection n x⟫_ℝ = -⟪n, x⟫_ℝ := by
    rw [normalReflection_apply n hn, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hn]
    ring
  unfold halfSpaceModeProfile
  rw [(normalReflection n).norm_map, hc]
  ring

lemma halfSpaceModeProfile_ne_zero (n : ℝ³)
    {x : ℝ³} (hx : x ∈ positiveNormalHalfSpace n) :
    halfSpaceModeProfile n x ≠ 0 := (halfSpaceModeProfile_pos n hx).ne'

end StrongCoupling.Pekar

end

section

open scoped ContDiff InnerProductSpace
namespace StrongCoupling.Pekar

private lemma unit_norm_hasFDerivAt {x : ℝ³} (hx : x ≠ 0) :
    HasFDerivAt (fun y : ℝ³ => ‖y‖)
      (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hh := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  have hfun : (fun y : ℝ³ => Real.sqrt (‖y‖ ^ 2)) =
      (fun y => ‖y‖) := by
    funext y
    exact Real.sqrt_sq (norm_nonneg y)
  rw [hfun] at hh
  convert hh using 1
  ext v
  simp only [smul_apply, innerSL_apply_apply, Real.sqrt_sq (norm_nonneg x),
    smul_eq_mul]
  field_simp [norm_ne_zero_iff.mpr hx]
  simp only [two_smul]
  ring

lemma unitChoquard_directional_radial {x : ℝ³}
    (hx : x ≠ 0) (n : ℝ³) :
    fderiv ℝ unitChoquardRepresentative x n =
      ((deriv unitChoquardRadialProfile ‖x‖ * ⟪n, x⟫_ℝ / ‖x‖ : ℝ) : ℂ) := by
  have hq := ((unitChoquardRadialProfile_contDiff.differentiable (by simp)) ‖x‖).hasDerivAt
  have hd := hq.comp_hasFDerivAt x (unit_norm_hasFDerivAt hx)
  have hc := Complex.ofRealCLM.hasFDerivAt.comp x hd
  have he : (fun y : ℝ³ =>
      Complex.ofRealCLM (unitChoquardRadialProfile ‖y‖)) =
      unitChoquardRepresentative := by
    funext y
    exact (unitChoquardRepresentative_radial_profile y).symm
  change HasFDerivAt (fun y : ℝ³ =>
    Complex.ofRealCLM (unitChoquardRadialProfile ‖y‖)) _ x at hc
  rw [← he, hc.fderiv]
  change ((deriv unitChoquardRadialProfile ‖x‖ *
    (‖x‖⁻¹ * ⟪x, n⟫_ℝ) : ℝ) : ℂ) = _
  rw [real_inner_comm x n]
  congr 1
  ring

lemma halfSpaceModeProfile_eq_neg_derivative (n : ℝ³)
    {x : ℝ³} (hx : x ≠ 0) :
    (halfSpaceModeProfile n x : ℂ) =
      -fderiv ℝ unitChoquardRepresentative x n := by
  rw [unitChoquard_directional_radial hx]
  unfold halfSpaceModeProfile
  push_cast
  ring

lemma unitChoquard_neg_directional_pos (n : ℝ³)
    {x : ℝ³} (hx : x ∈ positiveNormalHalfSpace n) :
    0 < (-fderiv ℝ unitChoquardRepresentative x n).re := by
  have hx0 : x ≠ 0 := by
    intro he
    change 0 < ⟪n, x⟫_ℝ at hx
    simp only [he, inner_zero_right, lt_self_iff_false] at hx
  rw [← halfSpaceModeProfile_eq_neg_derivative n hx0, Complex.ofReal_re]
  exact halfSpaceModeProfile_pos n hx

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped ContDiff InnerProductSpace
namespace StrongCoupling.Pekar

lemma unit_word_memLp (w : List (Fin 3)) :
    MemLp (coordinateWordDerivative w unitChoquardRepresentative) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm
    (unitChoquard_word_contDiff w).continuous.aestronglyMeasurable).mpr
  simpa only [pow_zero, one_mul] using
    integrable_unitChoquard_word_polynomial_moment w 0

lemma unit_word_axis_memLp (j k : Fin 3) :
    MemLp (fun x => fderiv ℝ (coordinateWordDerivative [j] unitChoquardRepresentative)
      x (axis k)) 2 volume := by
  simpa only [coordinateWordDerivative, List.map_cons, List.map_nil,
    ContDiff.orderedDirectionalDerivative] using unit_word_memLp [k, j]

def unit_first_sobolev (j : Fin 3) : WeakSpace 1 :=
  firstOrderOfWeakDerivatives
    ((unit_word_memLp [j]).toLp (coordinateWordDerivative [j] unitChoquardRepresentative))
    (fun k => (unit_word_axis_memLp j k).toLp (fun x =>
      fderiv ℝ (coordinateWordDerivative [j] unitChoquardRepresentative) x (axis k)))
    (smooth_memLp_weakDerivative_inner _ (unitChoquard_word_contDiff [j])
      (unit_word_memLp [j]) (unit_word_axis_memLp j))

private lemma unit_first_sobolev_ae (j : Fin 3) :
    (unit_first_sobolev j).val (MultiIndex.zero 1) =ᵐ[volume]
      coordinateWordDerivative [j] unitChoquardRepresentative := by
  rw [show (unit_first_sobolev j).val (MultiIndex.zero 1) =
    (unit_word_memLp [j]).toLp (coordinateWordDerivative [j] unitChoquardRepresentative)
    from firstOrderCoordinates_zero _ _]
  exact (unit_word_memLp [j]).coeFn_toLp

def halfSpaceModeSobolev (n : ℝ³) : WeakSpace 1 :=
  ∑ j : Fin 3, (-(n j : ℂ)) • unit_first_sobolev j

lemma halfSpaceModeSobolev_zeroth_ae (n : ℝ³) :
    (halfSpaceModeSobolev n).val (MultiIndex.zero 1) =ᵐ[volume]
      (fun x => -fderiv ℝ unitChoquardRepresentative x n) := by
  have hz : (halfSpaceModeSobolev n).val (MultiIndex.zero 1) =
      ∑ j : Fin 3, (-(n j : ℂ)) • (unit_first_sobolev j).val (MultiIndex.zero 1) := by
    change coordinate 1 (MultiIndex.zero 1) (halfSpaceModeSobolev n) = _
    simp only [halfSpaceModeSobolev, map_sum, map_smul, coordinate_apply]
  rw [hz]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
    (fun j : Fin 3 => (-(n j : ℂ)) • (unit_first_sobolev j).val (MultiIndex.zero 1)),
    ae_all_iff.mpr (fun j : Fin 3 => Lp.coeFn_smul (-(n j : ℂ))
      ((unit_first_sobolev j).val (MultiIndex.zero 1))),
    ae_all_iff.mpr unit_first_sobolev_ae] with x hsum hs hd
  rw [hsum]
  simp only [Pi.smul_apply] at hs ⊢
  simp_rw [hs, hd]
  have hn : (∑ j : Fin 3, n j • axis j) = n := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr, axis]
      using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr n
  have hFD : fderiv ℝ unitChoquardRepresentative x n =
      ∑ j : Fin 3, n j • fderiv ℝ unitChoquardRepresentative x (axis j) := by
    calc
      _ = fderiv ℝ unitChoquardRepresentative x
          (∑ j : Fin 3, n j • axis j) := congrArg _ hn.symm
      _ = _ := by rw [map_sum]; simp only [map_smul]
  rw [hFD, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Complex.real_smul, smul_eq_mul, neg_mul]
  rfl

lemma halfSpaceModeSobolev_odd (n : ℝ³) (hn : ‖n‖ = 1) :
    orthogonalIsometry (normalReflection n) (halfSpaceModeSobolev n) =
      -halfSpaceModeSobolev n := by
  apply weakSpace_zeroth_injective 1
  change (orthogonalIsometry (normalReflection n) (halfSpaceModeSobolev n)).val
      (MultiIndex.zero 1) =
    (-halfSpaceModeSobolev n).val (MultiIndex.zero 1)
  rw [orthogonalIsometry_zero]
  apply Lp.ext
  have ha := ((normalReflection n).measurePreserving).quasiMeasurePreserving.ae
    (halfSpaceModeSobolev_zeroth_ae n)
  have hnz : ∀ᵐ x : ℝ³ ∂volume, x ≠ 0 := by
    rw [ae_iff]
    simp
  filter_upwards [orthogonalPullback_ae (normalReflection n)
      ((halfSpaceModeSobolev n).val (MultiIndex.zero 1)),
    ha, halfSpaceModeSobolev_zeroth_ae n,
    Lp.coeFn_neg ((halfSpaceModeSobolev n).val (MultiIndex.zero 1)), hnz]
    with x hp hy hx hneg hx0
  change _ = (-((halfSpaceModeSobolev n).val (MultiIndex.zero 1))) x
  rw [hp, hy, hneg]
  simp only [Pi.neg_apply]
  rw [hx]
  have hs0 : normalReflection n x ≠ 0 := by
    intro hs
    have he := (normalReflection n).norm_map x
    rw [hs, norm_zero] at he
    exact hx0 (norm_eq_zero.mp he.symm)
  rw [← halfSpaceModeProfile_eq_neg_derivative n hs0,
    ← halfSpaceModeProfile_eq_neg_derivative n hx0,
    halfSpaceModeProfile_odd n hn, Complex.ofReal_neg]

lemma halfSpaceModeSobolev_mem_zeroBoundary (n : ℝ³)
    (hn : ‖n‖ = 1) :
    halfSpaceSobolevRestriction n (halfSpaceModeSobolev n) ∈
      halfSpaceZeroBoundaryGraph n :=
  odd_sobolev_restriction_mem_zeroBoundaryGraph n hn _ (halfSpaceModeSobolev_odd n hn)

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped ContDiff
namespace StrongCoupling.Pekar

def halfSpaceModeRepresentative (n : ℝ³)
    (x : ℝ³) : ℂ :=
  -fderiv ℝ unitChoquardRepresentative x n

lemma halfSpaceModeRepresentative_contDiff (n : ℝ³) :
    ContDiff ℝ ∞ (halfSpaceModeRepresentative n) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ unitChoquardRepresentative) :=
    (contDiff_infty_iff_fderiv.mp unitChoquardRepresentative_contDiff).2
  exact (hd.clm_apply contDiff_const).neg

lemma halfSpaceModeRepresentative_im (n x : ℝ³) :
    (halfSpaceModeRepresentative n x).im = 0 := by
  have hae : (fun y => (halfSpaceModeRepresentative n y).im) =ᵐ[volume]
      (fun _ => (0 : ℝ)) := by
    have hne : ∀ᵐ y : ℝ³ ∂volume, y ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with y hy
    change (-fderiv ℝ unitChoquardRepresentative y n).im = 0
    rw [← halfSpaceModeProfile_eq_neg_derivative n hy, Complex.ofReal_im]
  exact congrFun (continuous_eq_of_ae_eq_volume
    (Complex.continuous_im.comp (halfSpaceModeRepresentative_contDiff n).continuous)
    continuous_const hae) x

lemma halfSpaceModeSobolev_ae_real (n : ℝ³) :
    ∀ᵐ x ∂volume, ((halfSpaceModeSobolev n).val (MultiIndex.zero 1) x).im = 0 := by
  filter_upwards [halfSpaceModeSobolev_zeroth_ae n] with x hx
  rw [hx]
  exact halfSpaceModeRepresentative_im n x

lemma halfSpaceModeRepresentative_pos (n : ℝ³)
    {x : ℝ³} (hx : x ∈ positiveNormalHalfSpace n) :
    0 < (halfSpaceModeRepresentative n x).re :=
  unitChoquard_neg_directional_pos n hx

end StrongCoupling.Pekar

end
