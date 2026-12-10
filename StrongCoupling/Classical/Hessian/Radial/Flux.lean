module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Analysis.Sobolev.Profiles
public import StrongCoupling.Analysis.Sobolev.Regularity
public import StrongCoupling.Classical.Hessian.Radial.RadialEquation
public import StrongCoupling.Classical.Hessian.Radial.WeakEquation
public import StrongCoupling.Classical.Uniqueness.Laplacian

/-!
# Recovering the radial flux equation from weak testing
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

/-- A weak solution with a smooth representative and continuous right-hand
side solves the pointwise equation. -/
theorem classicalLaplacian_eq_of_weak (μ : ℝ) (u f : L²₃)
    (P F : ℝ³ → ℂ) (hP : ContDiff ℝ ∞ P) (hF : Continuous F)
    (hu : u =ᵐ[volume] P) (hf : f =ᵐ[volume] F)
    (hw : WeakLaplacianEquation μ u f) :
    ∀ x, -spatialClassicalLaplacian P x + (μ : ℂ) * P x = F x := by
  let A : ℝ³ → ℂ := fun x =>
    -spatialClassicalLaplacian P x + (μ : ℂ) * P x
  have hA : Continuous A := (spatialClassicalLaplacian_continuous hP).neg.add
    (continuous_const.mul hP.continuous)
  have htest (φ : Test) :
      (∫ x, star (φ.val x) * A x) = ∫ x, star (φ.val x) * F x := by
    have hinner (ψ : Test) :
        ⟪Test.toLp 2 ψ, u⟫_ℂ = ∫ x, star (ψ.val x) * P x := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Test.toLp_ae 2 ψ, hu] with x hx hy
      rw [hx, hy]
      exact RCLike.inner_apply' _ _
    have hinnerF : ⟪Test.toLp 2 φ, f⟫_ℂ =
        ∫ x, star (φ.val x) * F x := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Test.toLp_ae 2 φ, hf] with x hx hy
      rw [hx, hy]
      exact RCLike.inner_apply' _ _
    have hsecond (j : Fin 3) : (ofTest 2 φ).val (MultiIndex.pureAxis 2 j) =
        Test.toLp 2 (Test.coordinateDerivative j
          (Test.coordinateDerivative j φ)) := by
      change Test.toLp 2 (testDerivative (MultiIndex.pureAxis 2 j) φ) = _
      rw [testDerivative_pureAxis_two]
    have hc : ⟪ellipticTestOperator μ (ofTest 2 φ), u⟫_ℂ =
        ⟪Test.toLp 2 φ, f⟫_ℂ := by
      calc
        _ = star ⟪u, ellipticTestOperator μ (ofTest 2 φ)⟫_ℂ :=
          (inner_conj_symm _ _).symm
        _ = star ⟪f, Test.toLp 2 φ⟫_ℂ := congrArg star (hw φ)
        _ = _ := inner_conj_symm _ _
    have hμ : (starRingEnd ℂ) (μ : ℂ) = (μ : ℂ) := Complex.conj_ofReal μ
    rw [ellipticTestOperator_apply, inner_add_left, inner_neg_left, sum_inner,
      inner_smul_left, hμ, ofTest_zeroth] at hc
    simp_rw [hsecond, hinner] at hc
    rw [hinnerF] at hc
    simp_rw [← compactTest_second_coordinate_ibp hP] at hc
    have hdf : ContDiff ℝ ∞ (fderiv ℝ P) := (contDiff_infty_iff_fderiv.mp hP).2
    have hI (j : Fin 3) : Integrable (fun x => star (φ.val x) * fderiv ℝ
        (fun y => fderiv ℝ P y (axis j)) x (axis j)) volume := by
      have hj : ContDiff ℝ ∞ (fun y => fderiv ℝ P y (axis j)) :=
        hdf.clm_apply contDiff_const
      have hd : Continuous (fun x => fderiv ℝ
          (fun y => fderiv ℝ P y (axis j)) x (axis j)) :=
        (hj.continuous_fderiv (by simp)).clm_apply continuous_const
      exact ((Test.conj φ).val.continuous.mul hd).integrable_of_hasCompactSupport
        (Test.conj φ).property.mul_right
    have hI₀ : Integrable (fun x => star (φ.val x) * P x) volume :=
      ((Test.conj φ).val.continuous.mul hP.continuous).integrable_of_hasCompactSupport
        (Test.conj φ).property.mul_right
    have hsum : Integrable (fun x => ∑ j : Fin 3, star (φ.val x) * fderiv ℝ
        (fun y => fderiv ℝ P y (axis j)) x (axis j)) volume :=
      integrable_finsetSum Finset.univ (fun j _ => hI j)
    have hformula : (∫ x, star (φ.val x) * A x) =
        -(∑ j : Fin 3, ∫ x, star (φ.val x) * fderiv ℝ
          (fun y => fderiv ℝ P y (axis j)) x (axis j)) +
          (μ : ℂ) * ∫ x, star (φ.val x) * P x := by
      have he : (fun x => star (φ.val x) * A x) =
          fun x => -(∑ j : Fin 3, star (φ.val x) * fderiv ℝ
            (fun y => fderiv ℝ P y (axis j)) x (axis j)) +
            (μ : ℂ) * (star (φ.val x) * P x) := by
        funext x
        dsimp only [A, spatialClassicalLaplacian]
        rw [mul_add, mul_neg, Finset.mul_sum]
        ring
      rw [he]
      have hadd := integral_add hsum.neg (hI₀.const_mul (μ : ℂ))
      simp only [Pi.neg_apply] at hadd
      rw [hadd, integral_neg, integral_finsetSum Finset.univ (fun j _ => hI j), integral_const_mul]
    rw [hformula]
    exact hc
  have hae : A =ᵐ[volume] F := by
    apply ae_eq_of_integral_contDiff_smul_eq
      (hA.locallyIntegrable (μ := volume)) (hF.locallyIntegrable (μ := volume))
    intro ψ hs hc
    let φ := Test.ofRealFunction ψ hs hc
    have he := htest φ
    simpa only [φ, Test.ofRealFunction_apply, Complex.star_def,
      Complex.conj_ofReal, Complex.real_smul] using he
  exact fun x => congrFun (continuous_eq_of_ae_eq_volume hA hF hae) x

end StrongCoupling.Pekar

end

section

open MeasureTheory Set
open scoped ContDiff Interval
namespace StrongCoupling.Pekar

theorem radialHomogeneous_integral_equation_of_flux
    (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v)
    (hflux : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv v t)
      (r ^ 2 * ((1 - (unitChoquardPotential (r • axis 2)).re) * v r +
        radialHomogeneousVolterraTerm unitChoquardRadialProfile v r)) r)
    {r : ℝ} (hr : 0 ≤ r) :
    v r = v 0 + ∫ s in (0 : ℝ)..r, radialVolterraKernel r s *
      ((1 - (unitChoquardPotential (s • axis 2)).re) * v s +
        radialHomogeneousVolterraTerm unitChoquardRadialProfile v s) := by
  by_cases hrz : r = 0
  · subst r
    simp
  have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hrz)
  let N : ℝ → ℝ := fun s =>
    (1 - (unitChoquardPotential (s • axis 2)).re) * v s +
      radialHomogeneousVolterraTerm unitChoquardRadialProfile v s
  have haxis : Continuous (fun s : ℝ => s • axis 2) := by fun_prop
  have hV : Continuous (fun s : ℝ => (unitChoquardPotential (s • axis 2)).re) :=
    Complex.continuous_re.comp (unitChoquardPotential_continuous.comp haxis)
  have hNc : ContinuousOn N (Ici 0) :=
    ((continuous_const.sub hV).mul hv.continuous).continuousOn.add
      (radialHomogeneousVolterraTerm_continuousOn _ _
        unitChoquardRadialProfile_continuous hv.continuous)
  have hi (k : ℕ) : IntervalIntegrable (fun s : ℝ => s ^ k * N s) volume 0 r :=
    ContinuousOn.intervalIntegrable_of_Icc hr
      ((continuous_id.pow k).continuousOn.mul (hNc.mono (fun s hs => hs.1)))
  have hv' : ContDiff ℝ ∞ (deriv v) := (contDiff_infty_iff_deriv.mp hv).2
  have hFc : Continuous (fun t : ℝ => t ^ 2 * deriv v t) :=
    (continuous_id.pow 2).mul hv'.continuous
  have hA := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hFc.continuousOn
    (fun s hs => hflux s hs.1) (hi 2)
  have hGc : Continuous (fun t : ℝ => t * deriv v t + v t) :=
    (continuous_id.mul hv'.continuous).add hv.continuous
  have hGd (s : ℝ) (hs : 0 < s) :
      HasDerivAt (fun t : ℝ => t * deriv v t + v t) (s * N s) s := by
    have hdF := ((hasDerivAt_id s).pow 2).mul (((hv'.differentiable (by simp)) s).hasDerivAt)
    have he := hdF.unique (hflux s hs)
    simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] at he
    have hcoef : s * deriv (deriv v) s + 2 * deriv v s = s * N s := by
      apply mul_left_cancel₀ hs.ne'
      calc
        s * (s * deriv (deriv v) s + 2 * deriv v s) =
            2 * s * deriv v s + s ^ 2 * deriv (deriv v) s := by ring
        _ = s ^ 2 * N s := he
        _ = s * (s * N s) := by ring
    have hd := ((hasDerivAt_id s).mul (((hv'.differentiable (by simp)) s).hasDerivAt)).add
      (((hv.differentiable (by simp)) s).hasDerivAt)
    convert hd using 1
    · funext t
      simp only [Pi.add_apply, Pi.mul_apply, id_eq]
    · simp only [id_eq, one_mul]
      rw [← hcoef]
      ring
  have hB := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hGc.continuousOn
    (fun s hs => hGd s hs.1)
    (show IntervalIntegrable (fun s : ℝ => s * N s) volume 0 r from
      by simpa only [pow_one] using hi 1)
  have hkernel : (∫ s in (0 : ℝ)..r, radialVolterraKernel r s * N s) =
      (∫ s in (0 : ℝ)..r, s * N s) - (∫ s in (0 : ℝ)..r, s ^ 2 * N s) / r := by
    have h₁ : IntervalIntegrable (fun s : ℝ => s * N s) volume 0 r := by
      simpa only [pow_one] using hi 1
    rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_sub h₁ ((hi 2).div_const r)]
    apply intervalIntegral.integral_congr
    intro s hs
    unfold radialVolterraKernel
    ring
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, zero_add, sub_zero] at hA hB
  change v r = v 0 + ∫ s in (0 : ℝ)..r, radialVolterraKernel r s * N s
  rw [hkernel, hA, hB]
  field_simp [hrp.ne']
  ring

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped ContDiff
namespace StrongCoupling.Pekar

/-- The ordinary scalar trace of a spatial real radial function. -/
def radialHomogeneousProfile (P : ℝ³ → ℝ) (r : ℝ) : ℝ :=
  P (r • axis 2)

lemma radialHomogeneousProfile_contDiff (P : ℝ³ → ℝ)
    (hP : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (radialHomogeneousProfile P) := by
  have hc : ContDiff ℝ ∞ (fun r : ℝ => r • axis 2) := by fun_prop
  exact hP.comp hc

lemma radialHomogeneousProfile_radial (P : ℝ³ → ℝ)
    (hrad : ∀ x y, ‖x‖ = ‖y‖ → P x = P y) (x : ℝ³) :
    P x = radialHomogeneousProfile P ‖x‖ := by
  apply hrad
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x), axis_norm, mul_one]

/-- For a smooth radial representative, the weak equation gives the classical radial flux. -/
theorem radialHomogeneous_weak_flux
    (P : ℝ³ → ℝ) (hP : ContDiff ℝ ∞ P)
    (hrad : ∀ x y, ‖x‖ = ‖y‖ → P x = P y)
    (h : WeakSpace 1)
    (hh : h.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (P x : ℂ)))
    (f : L²₃)
    (hf : f =ᵐ[volume] (fun x => unitChoquardPotential x *
      h.val (MultiIndex.zero 1) x -
      (radialHomogeneousVolterraTerm unitChoquardRadialProfile (radialHomogeneousProfile P) ‖x‖ : ℂ)))
    (hweak : WeakLaplacianEquation 1 (h.val (MultiIndex.zero 1)) f)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ => t ^ 2 * deriv (radialHomogeneousProfile P) t)
      (r ^ 2 * ((1 - (unitChoquardPotential (r • axis 2)).re) *
        radialHomogeneousProfile P r + radialHomogeneousVolterraTerm
          unitChoquardRadialProfile (radialHomogeneousProfile P) r)) r := by
  let v := radialHomogeneousProfile P
  let W : ℝ³ → ℝ := fun x =>
    radialHomogeneousVolterraTerm unitChoquardRadialProfile v ‖x‖
  let F : ℝ³ → ℂ := fun x => unitChoquardPotential x * (P x : ℂ) - (W x : ℂ)
  have hv : ContDiff ℝ ∞ v := radialHomogeneousProfile_contDiff P hP
  have hW : Continuous W :=
    (radialHomogeneousVolterraTerm_continuousOn _ _
      unitChoquardRadialProfile_continuous hv.continuous).comp_continuous continuous_norm
        (fun x => norm_nonneg x)
  have hF : Continuous F :=
    (unitChoquardPotential_continuous.mul (Complex.ofRealCLM.continuous.comp hP.continuous)).sub
      (Complex.ofRealCLM.continuous.comp hW)
  have hfF : f =ᵐ[volume] F := by
    filter_upwards [hf, hh] with x hx hy
    rw [hx, hy]
  have heq := classicalLaplacian_eq_of_weak 1 (h.val (MultiIndex.zero 1)) f
    (fun x => (P x : ℂ)) F (Complex.ofRealCLM.contDiff.comp hP) hF hh hfF hweak
  let x := r • axis 2
  have hxn : ‖x‖ = r := by
    simp only [x, norm_smul, Real.norm_eq_abs, abs_of_pos hr, axis_norm, mul_one]
  have hx : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hxn]; exact hr.ne')
  have hfn : P = fun y => v ‖y‖ := funext (radialHomogeneousProfile_radial P hrad)
  have hLap : spatialClassicalLaplacian (fun y => (P y : ℂ)) x =
      ((deriv (deriv v) r + 2 / r * deriv v r : ℝ) : ℂ) := by
    rw [spatialClassicalLaplacian_ofReal P hP, hfn,
      radialComposition_laplacian v hv x hx, hxn]
  have he := heq x
  rw [hLap] at he
  have hPx : P x = v r := by
    rw [hfn]
    change v ‖x‖ = v r
    rw [hxn]
  change -((deriv (deriv v) r + 2 / r * deriv v r : ℝ) : ℂ) +
      (1 : ℂ) * (P x : ℂ) = unitChoquardPotential x * (P x : ℂ) -
        (radialHomogeneousVolterraTerm unitChoquardRadialProfile v ‖x‖ : ℂ) at he
  rw [hPx, hxn] at he
  have her := congrArg Complex.re he
  simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, mul_zero, sub_zero, one_mul] at her
  have hsecond : deriv (deriv v) r + 2 / r * deriv v r =
      (1 - (unitChoquardPotential x).re) * v r +
        radialHomogeneousVolterraTerm unitChoquardRadialProfile v r := by linarith
  have hv' := (contDiff_infty_iff_deriv.mp hv).2
  have hd := ((hasDerivAt_id r).pow 2).mul (((hv'.differentiable (by simp)) r).hasDerivAt)
  have hfun : (id ^ 2 * deriv v) = (fun t : ℝ => t ^ 2 * deriv v t) := by
    funext t
    simp only [Pi.mul_apply, Pi.pow_apply, id_eq]
  rw [hfun] at hd
  have hd' : HasDerivAt (fun t : ℝ => t ^ 2 * deriv v t)
      (2 * r * deriv v r + r ^ 2 * deriv (deriv v) r) r := by
    simpa only [Pi.mul_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using hd
  have hcoef : 2 * r * deriv v r + r ^ 2 * deriv (deriv v) r =
      r ^ 2 * ((1 - (unitChoquardPotential x).re) * v r +
        radialHomogeneousVolterraTerm unitChoquardRadialProfile v r) := by
    calc
      _ = r ^ 2 * (deriv (deriv v) r + 2 / r * deriv v r) := by
        field_simp [hr.ne']
        ring
      _ = _ := by rw [hsecond]
  rw [hcoef] at hd'
  exact hd'

end StrongCoupling.Pekar

end
