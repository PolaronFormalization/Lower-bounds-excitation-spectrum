module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.ChainRule
public import StrongCoupling.Analysis.Sobolev.Regularity
public import StrongCoupling.Classical.Hessian.Radial.Decay
public import StrongCoupling.Classical.Hessian.Radial.DilationMoment

/-!
# The dilation derivative as a radial H¹ function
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
open scoped ContDiff InnerProductSpace
namespace StrongCoupling.Pekar

private lemma unit_word_memLp_two (w : List (Fin 3)) :
    MemLp (coordinateWordDerivative w unitChoquardRepresentative) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm
    (unitChoquard_word_contDiff w).continuous.aestronglyMeasurable).mpr
  simpa only [pow_zero, one_mul] using integrable_unitChoquard_word_polynomial_moment w 0

lemma unit_weighted_word_contDiff (w : List (Fin 3)) (j : Fin 3) :
    ContDiff ℝ ∞ (fun x : ℝ³ => (x j : ℂ) *
      coordinateWordDerivative w unitChoquardRepresentative x) := by
  have hcoord : ContDiff ℝ ∞ (fun x : ℝ³ => (x j : ℂ)) := by
    change ContDiff ℝ ∞ (Complex.ofRealCLM.comp
      (EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ))
    exact ContinuousLinearMap.contDiff _
  exact hcoord.mul (unitChoquard_word_contDiff w)

lemma unit_weighted_word_memLp_two (w : List (Fin 3)) (j : Fin 3) :
    MemLp (fun x : ℝ³ => (x j : ℂ) *
      coordinateWordDerivative w unitChoquardRepresentative x) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm (unit_weighted_word_contDiff w j).continuous.aestronglyMeasurable).mpr
  apply (integrable_unitChoquard_word_polynomial_moment w 2).mono'
    ((unit_weighted_word_contDiff w j).continuous.norm.pow 2).aestronglyMeasurable
  exact Eventually.of_forall (fun x => by
    change ‖‖(x j : ℂ) * coordinateWordDerivative w unitChoquardRepresentative x‖ ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    have hc : |x j| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
    have hc2 : (x j) ^ 2 ≤ ‖x‖ ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (x j)) (norm_nonneg x)).mpr hc
    exact mul_le_mul_of_nonneg_right hc2 (sq_nonneg _))

def unitWeightedDerivative (j : Fin 3) (x : ℝ³) : ℂ :=
  (x j : ℂ) * coordinateWordDerivative [j] unitChoquardRepresentative x

private lemma unit_weighted_derivative_axis (j k : Fin 3) (x : ℝ³) :
    fderiv ℝ (unitWeightedDerivative j) x (axis k) =
      ((axis k) j : ℂ) * coordinateWordDerivative [j] unitChoquardRepresentative x +
        (x j : ℂ) * coordinateWordDerivative [k, j] unitChoquardRepresentative x := by
  let L : ℝ³ →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj j)
  have hd := L.hasFDerivAt.mul
    ((((unitChoquard_word_contDiff [j]).differentiable (by simp)) x).hasFDerivAt)
  have he := congrArg (fun T : ℝ³ →L[ℝ] ℂ => T (axis k)) hd.fderiv
  change fderiv ℝ (unitWeightedDerivative j) x (axis k) =
    (x j : ℂ) * fderiv ℝ (coordinateWordDerivative [j] unitChoquardRepresentative) x (axis k) +
      coordinateWordDerivative [j] unitChoquardRepresentative x * ((axis k) j : ℂ) at he
  rw [he]
  change (x j : ℂ) * coordinateWordDerivative [k, j] unitChoquardRepresentative x +
    coordinateWordDerivative [j] unitChoquardRepresentative x * ((axis k) j : ℂ) = _
  ring

lemma unitWeightedDerivative_axis_memLp (j k : Fin 3) :
    MemLp (fun x => fderiv ℝ (unitWeightedDerivative j) x (axis k)) 2 volume := by
  have h : MemLp (fun x : ℝ³ =>
      ((axis k) j : ℂ) * coordinateWordDerivative [j] unitChoquardRepresentative x +
        (x j : ℂ) * coordinateWordDerivative [k, j] unitChoquardRepresentative x) 2 volume :=
    ((unit_word_memLp_two [j]).const_mul _).add (unit_weighted_word_memLp_two [k, j] j)
  exact (memLp_congr_ae (Eventually.of_forall (unit_weighted_derivative_axis j k))).mpr h

lemma smooth_memLp_weakDerivative_inner (F : ℝ³ → ℂ)
    (hF : ContDiff ℝ ∞ F) (hF₂ : MemLp F 2 volume)
    (hD : ∀ j : Fin 3, MemLp (fun x => fderiv ℝ F x (axis j)) 2 volume)
    (j : Fin 3) (φ : Test) :
    ⟪Test.toLp 2 φ, (hD j).toLp (fun x => fderiv ℝ F x (axis j))⟫_ℂ =
      -⟪Test.toLp 2 (Test.coordinateDerivative j φ), hF₂.toLp F⟫_ℂ := by
  let ψ := Test.conj φ
  have hcψ : Continuous (fun x => fderiv ℝ ψ.val x (axis j)) :=
    ((ψ.val.smooth 1).continuous_fderiv (by simp)).clm_apply continuous_const
  have hcF : Continuous (fun x => fderiv ℝ F x (axis j)) :=
    (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  have h₁ : Integrable (fun x => fderiv ℝ ψ.val x (axis j) * F x) volume :=
    (hcψ.mul hF.continuous).integrable_of_hasCompactSupport
      ((ψ.property.fderiv_apply ℝ (axis j)).mul_right)
  have h₂ : Integrable (fun x => ψ.val x * fderiv ℝ F x (axis j)) volume :=
    (ψ.val.continuous.mul hcF).integrable_of_hasCompactSupport ψ.property.mul_right
  have h₀ : Integrable (fun x => ψ.val x * F x) volume :=
    (ψ.val.continuous.mul hF.continuous).integrable_of_hasCompactSupport ψ.property.mul_right
  have hi := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₁ h₂ h₀
    (fun x _ => (ψ.val.smooth 1).differentiable (by simp) x)
    (fun x _ => hF.differentiable (by simp) x)
  have hstar (x : ℝ³) :
      fderiv ℝ ψ.val x (axis j) = star ((Test.coordinateDerivative j φ).val x) := by
    rw [Test.coordinateDerivative_apply]
    change fderiv ℝ (fun y => star (φ.val y)) x (axis j) =
      star (fderiv ℝ φ.val x (axis j))
    exact congrArg (fun L : ℝ³ →L[ℝ] ℂ => L (axis j))
      (fderiv_star (𝕜 := ℝ) (f := (φ.val : ℝ³ → ℂ)) (x := x))
  have hl : ⟪Test.toLp 2 φ,
      (hD j).toLp (fun x => fderiv ℝ F x (axis j))⟫_ℂ =
      ∫ x, ψ.val x * fderiv ℝ F x (axis j) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Test.toLp_ae 2 φ, (hD j).coeFn_toLp] with x hx hy
    rw [hx, hy]
    exact RCLike.inner_apply' _ _
  have hr : ⟪Test.toLp 2 (Test.coordinateDerivative j φ), hF₂.toLp F⟫_ℂ =
      ∫ x, fderiv ℝ ψ.val x (axis j) * F x := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Test.toLp_ae 2 (Test.coordinateDerivative j φ), hF₂.coeFn_toLp]
      with x hx hy
    rw [hx, hy, hstar]
    exact RCLike.inner_apply' _ _
  rw [hl, hr]
  exact hi

def unitWeightedDerivativeH1 (j : Fin 3) : WeakSpace 1 :=
  firstOrderOfWeakDerivatives ((unit_weighted_word_memLp_two [j] j).toLp (unitWeightedDerivative j))
    (fun k => (unitWeightedDerivative_axis_memLp j k).toLp
      (fun x => fderiv ℝ (unitWeightedDerivative j) x (axis k)))
    (smooth_memLp_weakDerivative_inner (unitWeightedDerivative j) (unit_weighted_word_contDiff [j] j)
      (unit_weighted_word_memLp_two [j] j) (unitWeightedDerivative_axis_memLp j))

/-- The pointwise dilation response R = 2Q + x·∇Q. -/
def unitDilationRepresentative (x : ℝ³) : ℂ :=
  2 * unitChoquardRepresentative x + ∑ j : Fin 3, unitWeightedDerivative j x

lemma unitDilationRepresentative_apply (x : ℝ³) :
    unitDilationRepresentative x = 2 * unitChoquardRepresentative x +
      ∑ j : Fin 3, (x j : ℂ) * fderiv ℝ unitChoquardRepresentative x (axis j) := rfl

lemma unitDilationRepresentative_contDiff : ContDiff ℝ ∞ unitDilationRepresentative :=
  (contDiff_const.mul unitChoquardRepresentative_contDiff).add
    (ContDiff.sum (fun j _ => unit_weighted_word_contDiff [j] j))

/-- The response lies in H¹ by computing the weak derivatives of its
three weighted coordinate terms. -/
def unitDilationSobolev : WeakSpace 1 :=
  (2 : ℂ) • unitChoquard + ∑ j : Fin 3, unitWeightedDerivativeH1 j

lemma unitDilationSobolev_zeroth_ae :
    unitDilationSobolev.val (MultiIndex.zero 1) =ᵐ[volume] unitDilationRepresentative := by
  have hcoord (j : Fin 3) : (unitWeightedDerivativeH1 j).val (MultiIndex.zero 1) =
      (unit_weighted_word_memLp_two [j] j).toLp (unitWeightedDerivative j) :=
    firstOrderCoordinates_zero _ _
  have hz : unitDilationSobolev.val (MultiIndex.zero 1) =
      (2 : ℂ) • unitChoquard.val (MultiIndex.zero 1) +
        ∑ j : Fin 3, (unitWeightedDerivativeH1 j).val (MultiIndex.zero 1) := by
    change (coordinate 1 (MultiIndex.zero 1)) unitDilationSobolev = _
    simp only [unitDilationSobolev, map_add, map_smul, map_sum, coordinate_apply]
  rw [hz]
  filter_upwards [Lp.coeFn_add ((2 : ℂ) • unitChoquard.val (MultiIndex.zero 1))
      (∑ j : Fin 3, (unitWeightedDerivativeH1 j).val (MultiIndex.zero 1)),
    Lp.coeFn_smul (2 : ℂ) (unitChoquard.val (MultiIndex.zero 1)),
    Lp.coeFn_fun_finsetSum Finset.univ (fun j : Fin 3 => (unitWeightedDerivativeH1 j).val (MultiIndex.zero 1)),
    unitChoquard_zeroth_ae,
    ae_all_iff.mpr (fun j : Fin 3 => show (unitWeightedDerivativeH1 j).val
      (MultiIndex.zero 1) =ᵐ[volume] unitWeightedDerivative j by
      rw [hcoord j]
      exact (unit_weighted_word_memLp_two [j] j).coeFn_toLp)] with x ha hs hsum hq hw
  rw [ha]
  simp only [Pi.add_apply]
  rw [hs, hsum]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hq]
  unfold unitDilationRepresentative
  rw [show (∑ j : Fin 3, (unitWeightedDerivativeH1 j).val (MultiIndex.zero 1) x) =
      ∑ j : Fin 3, unitWeightedDerivative j x from Finset.sum_congr rfl (fun j hj => hw j)]

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped ContDiff Topology
namespace StrongCoupling.Pekar

private lemma unit_dilation_curve_derivative (x : ℝ³) :
    HasDerivAt (fun t : ℝ => unitChoquardRepresentative (t • x))
      (fderiv ℝ unitChoquardRepresentative x x) (1 : ℝ) := by
  have hline : HasDerivAt (fun t : ℝ => t • x) x (1 : ℝ) := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (1 : ℝ)).smul_const x
  have hdiff : Differentiable ℝ unitChoquardRepresentative :=
    unitChoquardRepresentative_contDiff.differentiable (by simp)
  have hd := (hdiff ((1 : ℝ) • x)).hasFDerivAt.comp_hasDerivAt (1 : ℝ) hline
  simpa only [one_smul, Function.comp_def] using hd

private lemma unit_radial_curve_derivative (x : ℝ³) :
    HasDerivAt (fun t : ℝ => (unitChoquardRadialProfile (t * ‖x‖) : ℂ))
      ((deriv unitChoquardRadialProfile ‖x‖ * ‖x‖ : ℝ) : ℂ) (1 : ℝ) := by
  have hmul : HasDerivAt (fun t : ℝ => t * ‖x‖) ‖x‖ (1 : ℝ) := by
    simpa only [id_eq, one_mul] using (hasDerivAt_id (1 : ℝ)).mul_const ‖x‖
  have hdiff : Differentiable ℝ unitChoquardRadialProfile :=
    unitChoquardRadialProfile_contDiff.differentiable (by simp)
  have hq := ((hdiff ((1 : ℝ) * ‖x‖)).hasDerivAt).comp (1 : ℝ) hmul
  simp only [one_mul] at hq
  have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (1 : ℝ) hq
  exact hc

lemma unitChoquard_radial_euler_derivative (x : ℝ³) :
    fderiv ℝ unitChoquardRepresentative x x =
      ((deriv unitChoquardRadialProfile ‖x‖ * ‖x‖ : ℝ) : ℂ) := by
  have he : (fun t : ℝ => unitChoquardRepresentative (t • x)) =ᶠ[𝓝 (1 : ℝ)]
      (fun t => (unitChoquardRadialProfile (t * ‖x‖) : ℂ)) := by
    filter_upwards [lt_mem_nhds (by norm_num : (0 : ℝ) < 1)] with t ht
    rw [unitChoquardRepresentative_radial_profile, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  exact (unit_dilation_curve_derivative x).unique ((unit_radial_curve_derivative x).congr_of_eventuallyEq he)

lemma unitDilationRepresentative_radial (x : ℝ³) :
    unitDilationRepresentative x = (unitDilationRadialProfile ‖x‖ : ℂ) := by
  have hx : x = ∑ j : Fin 3, x j • axis j := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, axis]
      using ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x).symm
  have hsum : (∑ j : Fin 3, (x j : ℂ) *
      fderiv ℝ unitChoquardRepresentative x (axis j)) =
      fderiv ℝ unitChoquardRepresentative x x := by
    calc
      _ = fderiv ℝ unitChoquardRepresentative x
          (∑ j : Fin 3, x j • axis j) := by
        rw [map_sum]
        simp only [map_smul, Complex.real_smul]
      _ = _ := congrArg (fun v => fderiv ℝ unitChoquardRepresentative x v) hx.symm
  rw [unitDilationRepresentative_apply, hsum, unitChoquard_radial_euler_derivative,
    unitChoquardRepresentative_radial_profile]
  simp only [unitDilationRadialProfile, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

lemma unitDilationSobolev_radial_ae :
    unitDilationSobolev.val (MultiIndex.zero 1) =ᵐ[volume]
      (fun x => (unitDilationRadialProfile ‖x‖ : ℂ)) :=
  unitDilationSobolev_zeroth_ae.trans
    (Eventually.of_forall unitDilationRepresentative_radial)

end StrongCoupling.Pekar

end
