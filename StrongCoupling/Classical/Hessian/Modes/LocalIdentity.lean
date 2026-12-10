module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import StrongCoupling.Classical.Electron.GroundState
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Hessian.Modes.HalfForm
public import StrongCoupling.Classical.Hessian.Modes.PositiveMode
public import StrongCoupling.Classical.Hessian.Modes.Ratios

/-!
# Local ground-state identity

Integrating by parts with the quotient test expresses the local remainder as a sum
of weighted squares of directional derivatives.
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
open scoped ContDiff
namespace StrongCoupling.Pekar

private lemma halfMode_eq_ofReal_re (n : ℝ³) :
    halfSpaceModeRepresentative n =
      (fun x => ((halfSpaceModeRepresentative n x).re : ℂ)) := by
  funext x
  apply Complex.ext
  · rfl
  · simpa only [Complex.ofReal_im] using halfSpaceModeRepresentative_im n x

theorem halfSpaceMode_real_halfSpace_equation
    (n : ℝ³) (hn : ‖n‖ = 1)
    (x : ℝ³) (hx : x ∈ positiveNormalHalfSpace n) :
    -barrierLaplacian
        (fun y => (halfSpaceModeRepresentative n y).re) x +
      (1 - (unitChoquardPotential x).re) *
        (halfSpaceModeRepresentative n x).re -
      (∫ y in positiveNormalHalfSpace n,
        halfSpaceModeKernel n x y *
          (halfSpaceModeRepresentative n y).re) = 0 := by
  let p : ℝ³ → ℝ := fun y =>
    (halfSpaceModeRepresentative n y).re
  have hp : ContDiff ℝ ∞ p :=
    Complex.reCLM.contDiff.comp (halfSpaceModeRepresentative_contDiff n)
  have he := halfSpaceMode_halfSpace_equation n hn x hx
  rw [halfMode_eq_ofReal_re n,
    spatialClassicalLaplacian_ofReal p hp x] at he
  have hr := congrArg Complex.re he
  simpa only [p, Complex.sub_re, Complex.add_re, Complex.neg_re,
    Complex.one_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, unitChoquardPotential_im,
    mul_zero, zero_mul,
    sub_zero, Complex.zero_re] using hr

end StrongCoupling.Pekar

end

section

open Classical MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace Topology
namespace StrongCoupling.Pekar

private lemma integral_eq_halfSpace_of_zero_outside
    (n : ℝ³) (F : ℝ³ → ℝ)
    (hF : ∀ x, x ∉ positiveNormalHalfSpace n → F x = 0) :
    (∫ x, F x) = ∫ x in positiveNormalHalfSpace n, F x := by
  rw [← integral_indicator (isOpen_affinePositiveHalfSpace n 0).measurableSet]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ positiveNormalHalfSpace n
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, hF x hx]

private lemma square_test_support_inside
    (n : ℝ³) (φ : HalfSpaceCompactTest n) :
    tsupport (halfSpaceGroundSquareFunction n φ) ⊆
      positiveNormalHalfSpace n := by
  have hs := (halfSpaceGroundSquareTest n φ).property
  change tsupport (Test.ofRealFunction
    (halfSpaceGroundSquareFunction n φ)
    (halfSpaceGroundSquareFunction_smooth n φ)
    (halfSpaceGroundSquareFunction_compact n φ)).val ⊆
      positiveNormalHalfSpace n at hs
  rw [Test.tsupport_ofRealFunction] at hs
  exact hs

private lemma square_test_zero_outside
    (n : ℝ³) (φ : HalfSpaceCompactTest n)
    (x : ℝ³) (hx : x ∉ positiveNormalHalfSpace n) :
    halfSpaceGroundSquareFunction n φ x = 0 := by
  exact image_eq_zero_of_notMem_tsupport
    (fun hs => hx (square_test_support_inside n φ hs))

private lemma square_test_derivative_zero_outside
    (n : ℝ³) (φ : HalfSpaceCompactTest n)
    (j : Fin 3) (x : ℝ³)
    (hx : x ∉ positiveNormalHalfSpace n) :
    fderiv ℝ (halfSpaceGroundSquareFunction n φ) x (axis j) = 0 := by
  have hnot : x ∉ tsupport (halfSpaceGroundSquareFunction n φ) :=
    fun hs => hx (square_test_support_inside n φ hs)
  have hz : halfSpaceGroundSquareFunction n φ =ᶠ[𝓝 x]
      (fun _ : ℝ³ => (0 : ℝ)) :=
    notMem_tsupport_iff_eventuallyEq.mp hnot
  have he := hz.fderiv_eq (𝕜 := ℝ)
  have hd := congrArg (fun L : ℝ³ →L[ℝ] ℝ =>
    L (axis j)) he
  simpa only [fderiv_const_apply, zero_apply] using hd

theorem halfSpaceGroundSquare_coordinate_ibp
    (n : ℝ³) (φ : HalfSpaceCompactTest n)
    (j : Fin 3) :
    let p : ℝ³ → ℝ := fun x =>
      (halfSpaceModeRepresentative n x).re
    let q := halfSpaceGroundSquareFunction n φ
    (∫ x in positiveNormalHalfSpace n,
      q x * fderiv ℝ (fun y => fderiv ℝ p y (axis j)) x
        (axis j)) =
      -(∫ x in positiveNormalHalfSpace n,
        fderiv ℝ q x (axis j) * fderiv ℝ p x (axis j)) := by
  dsimp only
  let p : ℝ³ → ℝ := fun x =>
    (halfSpaceModeRepresentative n x).re
  let q := halfSpaceGroundSquareFunction n φ
  let D : ℝ³ → ℝ := fun x => fderiv ℝ p x (axis j)
  have hp : ContDiff ℝ ∞ p :=
    Complex.reCLM.contDiff.comp (halfSpaceModeRepresentative_contDiff n)
  have hq : ContDiff ℝ ∞ q := halfSpaceGroundSquareFunction_smooth n φ
  have hD : ContDiff ℝ ∞ D :=
    ((contDiff_infty_iff_fderiv.mp hp).2).clm_apply contDiff_const
  have hqD : Continuous (fun x => fderiv ℝ q x (axis j)) :=
    (hq.continuous_fderiv (by simp)).clm_apply continuous_const
  have hDD : Continuous (fun x => fderiv ℝ D x (axis j)) :=
    (hD.continuous_fderiv (by simp)).clm_apply continuous_const
  have hqs : HasCompactSupport q := halfSpaceGroundSquareFunction_compact n φ
  have hi₁ : Integrable (fun x => fderiv ℝ q x (axis j) * D x) volume :=
    (hqD.mul hD.continuous).integrable_of_hasCompactSupport
      (hqs.fderiv_apply ℝ (axis j)).mul_right
  have hi₂ : Integrable (fun x => q x * fderiv ℝ D x (axis j)) volume :=
    (hq.continuous.mul hDD).integrable_of_hasCompactSupport hqs.mul_right
  have hi₀ : Integrable (fun x => q x * D x) volume :=
    (hq.continuous.mul hD.continuous).integrable_of_hasCompactSupport hqs.mul_right
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi₁ hi₂ hi₀
    (fun x _ => (hq.differentiable (by simp)) x)
    (fun x _ => (hD.differentiable (by simp)) x)
  change (∫ x, q x * fderiv ℝ D x (axis j)) =
    -(∫ x, fderiv ℝ q x (axis j) * D x) at hibp
  rw [integral_eq_halfSpace_of_zero_outside n _
      (fun x hx => by
        have hqx : q x = 0 := square_test_zero_outside n φ x hx
        rw [hqx]
        ring),
    integral_eq_halfSpace_of_zero_outside n _
      (fun x hx => by
        have hqdx : fderiv ℝ q x (axis j) = 0 :=
          square_test_derivative_zero_outside n φ j x hx
        rw [hqdx]
        ring)] at hibp
  exact hibp

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped ContDiff
namespace StrongCoupling.Pekar

private lemma coordinateDerivative_ofRealFunction
    (F : ℝ³ → ℝ) (hF : ContDiff ℝ ∞ F)
    (hFc : HasCompactSupport F) (j : Fin 3)
    (x : ℝ³) :
    (Test.coordinateDerivative j
      (Test.ofRealFunction F hF hFc)).val x =
        ((fderiv ℝ F x (axis j) : ℝ) : ℂ) := by
  rw [Test.coordinateDerivative_apply]
  have hd := Complex.ofRealCLM.hasFDerivAt.comp x
    ((hF.differentiable (by simp) x).hasFDerivAt)
  change HasFDerivAt (fun y : ℝ³ => (F y : ℂ))
    (Complex.ofRealCLM.comp (fderiv ℝ F x)) x at hd
  change fderiv ℝ (fun y : ℝ³ => (F y : ℂ)) x
    (axis j) = _
  rw [hd.fderiv]
  rfl

theorem halfSpaceGround_directional_identity
    (n : ℝ³) (φ : HalfSpaceCompactTest n)
    (j : Fin 3) (x : ℝ³) :
    (fderiv ℝ (fun y => (φ.val.val y).re) x (axis j)) ^ 2 -
      (fderiv ℝ (fun y => (halfSpaceModeRepresentative n y).re) x
        (axis j)) *
      (fderiv ℝ (halfSpaceGroundSquareFunction n φ) x
        (axis j)) =
      ((halfSpaceModeRepresentative n x).re) ^ 2 *
        (fderiv ℝ (halfSpaceGroundRatioFunction n φ) x
          (axis j)) ^ 2 := by
  let p : ℝ³ → ℝ := fun y =>
    (halfSpaceModeRepresentative n y).re
  have hp : ContDiff ℝ ∞ p :=
    Complex.reCLM.contDiff.comp (halfSpaceModeRepresentative_contDiff n)
  have h := compact_groundState_directional_identity p hp
    (halfSpaceGroundRatioTest n φ).val j x
  rw [halfSpaceGroundProduct_eq_realCore,
    halfSpaceGroundEuler_eq_squareTest] at h
  dsimp only [realHalfSpaceTestFunction, halfSpaceGroundSquareTest,
    halfSpaceGroundRatioTest] at h
  rw [coordinateDerivative_ofRealFunction
      (fun y => (φ.val.val y).re)
      (Complex.reCLM.contDiff.comp (φ.val.val.smooth (⊤ : ℕ∞)))
      (φ.val.property.comp_left (g := Complex.re) (by simp)) j x,
    coordinateDerivative_ofRealFunction
      (halfSpaceGroundSquareFunction n φ)
      (halfSpaceGroundSquareFunction_smooth n φ)
      (halfSpaceGroundSquareFunction_compact n φ) j x,
    coordinateDerivative_ofRealFunction
      (halfSpaceGroundRatioFunction n φ)
      (halfSpaceGroundRatioFunction_smooth n φ)
      (halfSpaceGroundRatioFunction_compact n φ) j x] at h
  simpa only [p, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Complex.ofReal_re, Test.ofRealFunction_apply] using h

end StrongCoupling.Pekar

end

section

open MeasureTheory
namespace StrongCoupling.Pekar

theorem halfSpaceGround_integrated_directional
    (n : ℝ³) (φ : HalfSpaceCompactTest n)
    (j : Fin 3) :
    (∫ x in positiveNormalHalfSpace n,
      (fderiv ℝ (fun y => (φ.val.val y).re) x (axis j)) ^ 2 -
      (fderiv ℝ (fun y => (halfSpaceModeRepresentative n y).re) x
        (axis j)) *
      (fderiv ℝ (halfSpaceGroundSquareFunction n φ) x
        (axis j))) =
      ∫ x in positiveNormalHalfSpace n,
        ((halfSpaceModeRepresentative n x).re) ^ 2 *
          (fderiv ℝ (halfSpaceGroundRatioFunction n φ) x
            (axis j)) ^ 2 := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x =>
    halfSpaceGround_directional_identity n φ j x)

theorem halfSpaceGround_integrated_real_equation
    (n : ℝ³) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    (∫ x in positiveNormalHalfSpace n,
      halfSpaceGroundSquareFunction n φ x *
        (-barrierLaplacian
          (fun y => (halfSpaceModeRepresentative n y).re) x +
        (1 - (unitChoquardPotential x).re) *
          (halfSpaceModeRepresentative n x).re -
        (∫ y in positiveNormalHalfSpace n,
          halfSpaceModeKernel n x y *
            (halfSpaceModeRepresentative n y).re))) = 0 := by
  have hzero : (fun x : ℝ³ =>
      halfSpaceGroundSquareFunction n φ x *
        (-barrierLaplacian
          (fun y => (halfSpaceModeRepresentative n y).re) x +
        (1 - (unitChoquardPotential x).re) *
          (halfSpaceModeRepresentative n x).re -
        (∫ y in positiveNormalHalfSpace n,
          halfSpaceModeKernel n x y *
            (halfSpaceModeRepresentative n y).re))) =ᵐ[
        volume.restrict (positiveNormalHalfSpace n)] (fun _ => 0) := by
    filter_upwards [ae_restrict_mem (isOpen_affinePositiveHalfSpace n 0).measurableSet]
      with x hx
    rw [halfSpaceMode_real_halfSpace_equation n hn x hx]
    ring
  rw [integral_congr_ae hzero]
  simp

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped ContDiff
namespace StrongCoupling.Pekar

theorem halfSpaceGround_local_coordinate_energy
    (n : ℝ³) (φ : HalfSpaceCompactTest n)
    (j : Fin 3) :
    (∫ x in positiveNormalHalfSpace n,
      (fderiv ℝ (fun y => (φ.val.val y).re) x (axis j)) ^ 2) +
      (∫ x in positiveNormalHalfSpace n,
        halfSpaceGroundSquareFunction n φ x *
          fderiv ℝ (fun y =>
            fderiv ℝ (fun w => (halfSpaceModeRepresentative n w).re)
              y (axis j)) x (axis j)) =
      ∫ x in positiveNormalHalfSpace n,
        ((halfSpaceModeRepresentative n x).re) ^ 2 *
          (fderiv ℝ (halfSpaceGroundRatioFunction n φ) x
            (axis j)) ^ 2 := by
  let f : ℝ³ → ℝ := fun x => (φ.val.val x).re
  let p : ℝ³ → ℝ := fun x =>
    (halfSpaceModeRepresentative n x).re
  let q := halfSpaceGroundSquareFunction n φ
  have hf : ContDiff ℝ ∞ f :=
    Complex.reCLM.contDiff.comp (φ.val.val.smooth (⊤ : ℕ∞))
  have hp : ContDiff ℝ ∞ p :=
    Complex.reCLM.contDiff.comp (halfSpaceModeRepresentative_contDiff n)
  have hq : ContDiff ℝ ∞ q := halfSpaceGroundSquareFunction_smooth n φ
  have hfs : HasCompactSupport f :=
    φ.val.property.comp_left (g := Complex.re) (by simp)
  have hqs : HasCompactSupport q := halfSpaceGroundSquareFunction_compact n φ
  have hdf : Continuous (fun x => fderiv ℝ f x (axis j)) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdp : Continuous (fun x => fderiv ℝ p x (axis j)) :=
    (hp.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdq : Continuous (fun x => fderiv ℝ q x (axis j)) :=
    (hq.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi_f : Integrable (fun x => (fderiv ℝ f x (axis j)) ^ 2) volume := by
    have hi_f' : Integrable (fun x =>
        fderiv ℝ f x (axis j) * fderiv ℝ f x (axis j)) volume :=
      (hdf.mul hdf).integrable_of_hasCompactSupport
        ((hfs.fderiv_apply ℝ (axis j)).mul_right)
    simpa only [pow_two] using hi_f'
  have hi_pq : Integrable (fun x =>
      fderiv ℝ p x (axis j) * fderiv ℝ q x (axis j)) volume :=
    (hdp.mul hdq).integrable_of_hasCompactSupport
      ((hqs.fderiv_apply ℝ (axis j)).mul_left)
  have hdir := halfSpaceGround_integrated_directional n φ j
  change (∫ x in positiveNormalHalfSpace n,
    (fderiv ℝ f x (axis j)) ^ 2 -
    fderiv ℝ p x (axis j) * fderiv ℝ q x (axis j)) = _ at hdir
  rw [integral_sub hi_f.integrableOn hi_pq.integrableOn] at hdir
  have hibp := halfSpaceGroundSquare_coordinate_ibp n φ j
  dsimp only at hibp
  have hcomm : (∫ x in positiveNormalHalfSpace n,
      fderiv ℝ q x (axis j) * fderiv ℝ p x (axis j)) =
      ∫ x in positiveNormalHalfSpace n,
        fderiv ℝ p x (axis j) * fderiv ℝ q x (axis j) := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun x => mul_comm _ _)
  rw [hcomm] at hibp
  linear_combination hdir + hibp

end StrongCoupling.Pekar

end

section

open MeasureTheory
namespace StrongCoupling.Pekar

theorem halfSpaceGroundSquare_mul_mode
    (n : ℝ³) (φ : HalfSpaceCompactTest n)
    (x : ℝ³) (hx : x ∈ positiveNormalHalfSpace n) :
    halfSpaceGroundSquareFunction n φ x *
      (halfSpaceModeRepresentative n x).re = (φ.val.val x).re ^ 2 := by
  have hp : (halfSpaceModeRepresentative n x).re ≠ 0 :=
    (halfSpaceModeRepresentative_pos n hx).ne'
  simp only [halfSpaceGroundSquareFunction, ite_eq_left hx]
  field_simp [hp]

theorem halfSpaceGroundRatio_mul_mode
    (n : ℝ³) (φ : HalfSpaceCompactTest n)
    (x : ℝ³) (hx : x ∈ positiveNormalHalfSpace n) :
    halfSpaceGroundRatioFunction n φ x *
      (halfSpaceModeRepresentative n x).re = (φ.val.val x).re := by
  have hp : (halfSpaceModeRepresentative n x).re ≠ 0 :=
    (halfSpaceModeRepresentative_pos n hx).ne'
  simp only [halfSpaceGroundRatioFunction, ite_eq_left hx]
  field_simp [hp]

end StrongCoupling.Pekar

end
