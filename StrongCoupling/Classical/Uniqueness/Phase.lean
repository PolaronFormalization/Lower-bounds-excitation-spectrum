module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import StrongCoupling.Analysis.Riesz
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Derivatives
public import StrongCoupling.Analysis.Sobolev.Embedding
public import StrongCoupling.Analysis.Sobolev.FirstOrder
public import StrongCoupling.Analysis.Sobolev.Identities
public import StrongCoupling.Analysis.Sobolev.Modulus
public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Analysis.Sobolev.Representatives
public import StrongCoupling.Analysis.Sobolev.Test
public import StrongCoupling.Analysis.Sobolev.WeakGraph
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Functional.Polarization
public import StrongCoupling.Classical.Reflection.EulerEquation
public import StrongCoupling.Classical.Reflection.MinimizerModulus
public import StrongCoupling.Classical.Reflection.StrictPositivity
public import StrongCoupling.Classical.Regularity.Complex

/-!
# Equality in the gradient bound and rigidity of the phase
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
open scoped ContDiff
namespace StrongCoupling.Pekar

/-- The smooth positive modulus representative and the smooth unit-modulus
quotient of the complex minimizer, with exact kinetic equality. -/
theorem exists_smooth_modulus_quotient (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) :
    ∃ v : RealWeakSpace 1,
      ‖v.val (MultiIndex.zero 1)‖ ^ 2 = 1 ∧
      electronEnergy (RealWeakSpace.toComplex v) = massEnergy 1 ∧
      gradientNorm (RealWeakSpace.toComplex v) ^ 2 = gradientNorm u ^ 2 ∧
      ContDiff ℝ ∞ (minimizerRepresentative (RealWeakSpace.toComplex v)) ∧
      (∀ x, 0 < (minimizerRepresentative (RealWeakSpace.toComplex v) x).re) ∧
      (∀ x, minimizerRepresentative (RealWeakSpace.toComplex v) x =
        (‖minimizerRepresentative u x‖ : ℂ)) ∧
      ∃ z : ℝ³ → ℂ,
        ContDiff ℝ ∞ z ∧ (∀ x, ‖z x‖ = 1) ∧
        (∀ x, minimizerRepresentative u x =
          minimizerRepresentative (RealWeakSpace.toComplex v) x * z x) := by
  obtain ⟨v, hv, hpos, hm, he, hkin⟩ := exists_modulus_minimizer u hmass henergy
  let w := RealWeakSpace.toComplex v
  have hwEnergy : electronEnergy w = massEnergy 1 := he.trans henergy
  have hreal : ∀ᵐ x ∂volume, (w.val (MultiIndex.zero 1) x).im = 0 :=
    RealWeakSpace.coordinate_ae_real v (MultiIndex.zero 1)
  let U := minimizerRepresentative u
  let ψ := minimizerRepresentative w
  have hU : ContDiff ℝ ∞ U := (complex_minimizer_smooth u hmass henergy).1
  have hψ : ContDiff ℝ ∞ ψ := (complex_minimizer_smooth w hm hwEnergy).1
  have hψpos (x : ℝ³) : 0 < (ψ x).re :=
    minimizerRepresentative_re_pos w hm hreal hpos x
  have hψae : ψ =ᵐ[volume] (fun x => (‖U x‖ : ℂ)) := by
    filter_upwards [minimizerRepresentative_ae w hm hwEnergy, hv,
      minimizerRepresentative_ae u hmass henergy] with x hw hvx hux
    change w.val (MultiIndex.zero 1) x = ψ x at hw
    change u.val (MultiIndex.zero 1) x = U x at hux

    rw [← hw]
    change v.val (MultiIndex.zero 1) x = (‖U x‖ : ℂ)
    rw [hvx, hux]
  have hψeq : ψ = (fun x => (‖U x‖ : ℂ)) :=
    continuous_eq_of_ae_eq_volume hψ.continuous
      (Complex.continuous_ofReal.comp hU.continuous.norm) hψae
  have hψne (x : ℝ³) : ψ x ≠ 0 := by
    intro hx
    have hp := hψpos x
    rw [hx, Complex.zero_re] at hp
    exact (lt_irrefl 0) hp
  let z := fun x => U x / ψ x
  have hz : ContDiff ℝ ∞ z := by
    simpa only [z, div_eq_mul_inv] using hU.mul (hψ.fun_inv hψne)
  have hnorm (x : ℝ³) : ‖z x‖ = 1 := by
    have heq : ‖ψ x‖ = ‖U x‖ := by
      rw [congrFun hψeq x, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    change ‖U x / ψ x‖ = 1
    rw [norm_div, ← heq]
    exact div_self (norm_ne_zero_iff.mpr (hψne x))
  have hfactor (x : ℝ³) : U x = ψ x * z x := by
    change U x = ψ x * (U x / ψ x)
    field_simp [hψne x]
  exact ⟨v, hm, hwEnergy, hkin, hψ, hψpos, congrFun hψeq, z, hz, hnorm, hfactor⟩

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

private lemma first_coordinates_of_order_three (g : WeakSpace 3)
    (u : WeakSpace 1)
    (hg : g.val (MultiIndex.zero 3) = u.val (MultiIndex.zero 1)) :
    ∀ j : Fin 3, g.val ((MultiIndex.zero 3).increment j (by
      simp [MultiIndex.degree, MultiIndex.zero])) = u.val (firstIndex j) := by
  let β := fun j : Fin 3 => (MultiIndex.zero 3).increment j (by
    simp [MultiIndex.degree, MultiIndex.zero])
  let d := fun j => g.val (β j)
  have hmem : firstOrderCoordinates (g.val (MultiIndex.zero 3)) d ∈ weakGraph 1 := by
    apply firstOrderCoordinates_mem
    intro j φ
    exact weakSpace_adjacent_identity g (MultiIndex.zero 3) j
      (by simp [MultiIndex.degree, MultiIndex.zero]) φ
  let w : WeakSpace 1 := ⟨_, hmem⟩
  have hw : w = u := by
    apply weakSpace_zeroth_injective 1
    change firstOrderCoordinates (g.val (MultiIndex.zero 3)) d
      (MultiIndex.zero 1) = u.val (MultiIndex.zero 1)
    rw [firstOrderCoordinates_zero]
    exact hg
  intro j
  have hd : w.val (firstIndex j) = d j :=
    firstOrderCoordinates_first _ d j
  rw [hw] at hd
  exact hd.symm

/-- First derivatives of the representative agree with the actual
L² derivative classes in the H¹ graph. -/
theorem minimizerRepresentative_first_ae (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) (j : Fin 3) :
    (fun x => fderiv ℝ (minimizerRepresentative u) x (axis j)) =ᵐ[volume]
      (u.val (firstIndex j) : ℝ³ → ℂ) := by
  obtain ⟨g, hg⟩ := exists_complex_minimizer_all_sobolev u hmass henergy 3
  let β := (MultiIndex.zero 3).increment j (by
    simp [MultiIndex.degree, MultiIndex.zero])
  have hβ : β.degree ≤ 1 := by
    simp only [β, MultiIndex.degree_increment]
    simp [MultiIndex.degree, MultiIndex.zero]
  have hword : β.word = [j] := by
    fin_cases j <;> simp [β, MultiIndex.word, MultiIndex.increment,
      MultiIndex.zero]
  have hd := (classicalRepresentative_derivative (r := 1) g β hβ).2.2
  have hgrep := classicalRepresentative_ae (r := 1) g
  rw [hg] at hgrep
  have heq : minimizerRepresentative u = classicalRepresentative g :=
    continuous_eq_of_ae_eq_volume (continuous_minimizerRepresentative u)
      (classicalRepresentative_contDiff (r := 1) g).continuous
      ((minimizerRepresentative_ae u hmass henergy).symm.trans hgrep.symm)
  rw [← heq, hword] at hd
  have hfirst := first_coordinates_of_order_three g u hg j
  change g.val β = u.val (firstIndex j) at hfirst
  rw [hfirst] at hd
  exact hd

lemma integrable_minimizerRepresentative_first_sq (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) (j : Fin 3) :
    Integrable (fun x => ‖fderiv ℝ (minimizerRepresentative u) x (axis j)‖ ^ 2) volume := by
  apply ((Lp.memLp (u.val (firstIndex j))).integrable_norm_pow (by norm_num)).congr
  filter_upwards [minimizerRepresentative_first_ae u hmass henergy j] with x hx
  exact congrArg (fun z : ℂ => ‖z‖ ^ 2) hx.symm

/-- The kinetic energy is the ordinary integral of the classical gradient. -/
theorem integral_minimizerRepresentative_gradient_sq (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) :
    (∫ x, ∑ j : Fin 3, ‖fderiv ℝ (minimizerRepresentative u) x (axis j)‖ ^ 2) =
      gradientNorm u ^ 2 := by
  rw [integral_finsetSum Finset.univ (fun j _ =>
    integrable_minimizerRepresentative_first_sq u hmass henergy j)]
  have he (j : Fin 3) :
      (∫ x, ‖fderiv ℝ (minimizerRepresentative u) x (axis j)‖ ^ 2) =
        ‖u.val (firstIndex j)‖ ^ 2 := by
    rw [MathPhys.L2.norm_sq (𝕜 := ℂ)]
    apply integral_congr_ae
    filter_upwards [minimizerRepresentative_first_ae u hmass henergy j] with x hx
    rw [hx]
  simp only [he]
  exact (Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).symm

end StrongCoupling.Pekar

end

section

open scoped InnerProductSpace

namespace StrongCoupling.Pekar
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma inner_fderiv_eq_zero_of_norm_one {z : E → F} {x : E}
    (hz : DifferentiableAt ℝ z x) (hn : ∀ y, ‖z y‖ = 1) (a : E) :
    ⟪z x, fderiv ℝ z x a⟫_ℝ = 0 := by
  have he : (fun y => ‖z y‖ ^ 2) = (fun _ : E => (1 : ℝ)) := by
    funext y
    rw [hn y]
    norm_num
  have hc : HasFDerivAt (fun y => ‖z y‖ ^ 2) (0 : E →L[ℝ] ℝ) x := by
    rw [he]
    exact hasFDerivAt_const (1 : ℝ) x
  have hd := hz.hasFDerivAt.norm_sq
  have hv := congrArg (fun L : E →L[ℝ] ℝ => L a) (hd.unique hc)
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, zero_apply] at hv
  simp only [two_smul] at hv
  linarith

/-- The mixed kinetic term vanishes for a unit-norm factor, using real
inner products even when the value space is complex. -/
lemma norm_fderiv_smul_sq_of_norm_one {r : E → ℝ} {z : E → F} {x : E}
    (hr : DifferentiableAt ℝ r x) (hz : DifferentiableAt ℝ z x)
    (hn : ∀ y, ‖z y‖ = 1) (a : E) :
    ‖fderiv ℝ (fun y => r y • z y) x a‖ ^ 2 =
      (fderiv ℝ r x a) ^ 2 + (r x) ^ 2 * ‖fderiv ℝ z x a‖ ^ 2 := by
  rw [fderiv_fun_smul hr hz]
  change ‖r x • fderiv ℝ z x a + (fderiv ℝ r x a) • z x‖ ^ 2 = _
  have horth : ⟪fderiv ℝ z x a, z x⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_fderiv_eq_zero_of_norm_one hz hn a
  rw [norm_add_sq_real, norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right, horth]
  simp only [mul_zero, add_zero, hn x, mul_one, mul_pow, Real.norm_eq_abs, sq_abs]
  ring
end StrongCoupling.Pekar

namespace StrongCoupling.Pekar

/-- Vanishing along the three coordinate axes makes a differentiable
quotient constant throughout the Euclidean space. -/
lemma constant_of_coordinate_fderiv_eq_zero (z : ℝ³ → ℂ)
    (hz : Differentiable ℝ z)
    (hzero : ∀ (x : ℝ³) (j : Fin 3),
      fderiv ℝ z x (axis j) = 0) : ∀ x, z x = z 0 := by
  have hd (x : ℝ³) : fderiv ℝ z x = 0 := by
    apply ContinuousLinearMap.ext
    intro a
    have he : a = ∑ j : Fin 3, (a j) • axis j := by
      simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, axis]
        using ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr a).symm
    rw [he, map_sum]
    simp only [map_smul, hzero, smul_zero, Finset.sum_const_zero, zero_apply]
  intro x
  exact is_const_of_fderiv_eq_zero hz hd x 0

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter Set
open scoped ContDiff InnerProductSpace
namespace StrongCoupling.Pekar

private lemma fderiv_complex_ofReal_apply {r : ℝ³ → ℝ}
    {x : ℝ³} (hr : DifferentiableAt ℝ r x)
    (a : ℝ³) :
    fderiv ℝ (fun y => (r y : ℂ)) x a = (fderiv ℝ r x a : ℂ) := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp x hr.hasFDerivAt
  have he := congrArg (fun L : ℝ³ →L[ℝ] ℂ => L a) h.fderiv
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply] using he

/-- Every complex normalized minimizer is the positive real modulus
minimizer times one constant unit complex phase, both as L² classes and at
every point of the already chosen smooth representatives. -/
theorem exists_minimizer_constant_phase (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) :
    ∃ (v : RealWeakSpace 1) (θ : ℝ),
      ‖v.val (MultiIndex.zero 1)‖ ^ 2 = 1 ∧
      electronEnergy (RealWeakSpace.toComplex v) = massEnergy 1 ∧
      (∀ x, 0 < (minimizerRepresentative (RealWeakSpace.toComplex v) x).re) ∧
      (∀ x, (minimizerRepresentative (RealWeakSpace.toComplex v) x).im = 0) ∧
      u.val (MultiIndex.zero 1) =
        Complex.exp ((θ : ℂ) * Complex.I) • v.val (MultiIndex.zero 1) ∧
      ∀ x, minimizerRepresentative u x =
        Complex.exp ((θ : ℂ) * Complex.I) *
          minimizerRepresentative (RealWeakSpace.toComplex v) x := by
  obtain ⟨v, hm, he, hkin, hψsmooth, hψpos, hψnorm, z, hz, hznorm, hfactor⟩ :=
    exists_smooth_modulus_quotient u hmass henergy
  let w := RealWeakSpace.toComplex v
  let U := minimizerRepresentative u
  let ψ := minimizerRepresentative w
  let r := fun x => (ψ x).re
  have hU : ContDiff ℝ ∞ U := (complex_minimizer_smooth u hmass henergy).1
  have hψ : ContDiff ℝ ∞ ψ := hψsmooth
  have hr : ContDiff ℝ ∞ r := Complex.reCLM.contDiff.comp hψ
  have hrpos (x : ℝ³) : 0 < r x := hψpos x
  have hψreal : ψ = (fun x => (r x : ℂ)) := by
    funext x
    change ψ x = ((ψ x).re : ℂ)
    have hn : ψ x = (‖U x‖ : ℂ) := hψnorm x
    rw [hn]
    rfl
  have hUfactor : U = (fun x => r x • z x) := by
    funext x
    change minimizerRepresentative u x = r x • z x
    rw [hfactor x]
    change ψ x * z x = r x • z x
    rw [hψreal, Complex.real_smul]
  have hpoint (x : ℝ³) (j : Fin 3) :
      ‖fderiv ℝ U x (axis j)‖ ^ 2 =
        ‖fderiv ℝ ψ x (axis j)‖ ^ 2 +
          (r x) ^ 2 * ‖fderiv ℝ z x (axis j)‖ ^ 2 := by
    have hψd : ‖fderiv ℝ ψ x (axis j)‖ ^ 2 =
        (fderiv ℝ r x (axis j)) ^ 2 := by
      rw [hψreal, fderiv_complex_ofReal_apply (hr.differentiable (by simp) x),
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hUfactor, hψd]
    exact norm_fderiv_smul_sq_of_norm_one (hr.differentiable (by simp) x)
      (hz.differentiable (by simp) x) hznorm (axis j)
  let X := fun x => ∑ j : Fin 3, ‖fderiv ℝ U x (axis j)‖ ^ 2
  let Y := fun x => ∑ j : Fin 3, ‖fderiv ℝ ψ x (axis j)‖ ^ 2
  have hdecomp (x : ℝ³) :
      X x = Y x + (r x) ^ 2 * ∑ j : Fin 3, ‖fderiv ℝ z x (axis j)‖ ^ 2 := by
    change (∑ j : Fin 3, ‖fderiv ℝ U x (axis j)‖ ^ 2) = _
    simp_rw [hpoint x]
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hXint : Integrable X volume :=
    integrable_finsetSum Finset.univ (fun j _ =>
      integrable_minimizerRepresentative_first_sq u hmass henergy j)
  have hYint : Integrable Y volume :=
    integrable_finsetSum Finset.univ (fun j _ =>
      integrable_minimizerRepresentative_first_sq w hm he j)
  have hXcont : Continuous X := by
    apply continuous_finsetSum
    intro j _
    exact (((hU.continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2)
  have hYcont : Continuous Y := by
    apply continuous_finsetSum
    intro j _
    exact (((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2)
  have hnonneg (x : ℝ³) : 0 ≤ X x - Y x := by
    rw [hdecomp x]
    have hsum : 0 ≤ ∑ j : Fin 3, ‖fderiv ℝ z x (axis j)‖ ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    nlinarith [mul_nonneg (sq_nonneg (r x)) hsum]
  have hintzero : (∫ x, X x - Y x) = 0 := by
    rw [integral_sub hXint hYint]
    have hx : (∫ x, X x) = gradientNorm u ^ 2 :=
      integral_minimizerRepresentative_gradient_sq u hmass henergy
    have hy : (∫ x, Y x) = gradientNorm w ^ 2 :=
      integral_minimizerRepresentative_gradient_sq w hm he
    have hkin' : gradientNorm w ^ 2 = gradientNorm u ^ 2 := hkin
    rw [hx, hy, hkin']
    ring
  have hae : (fun x => X x - Y x) =ᵐ[volume] (fun _ => (0 : ℝ)) :=
    (integral_eq_zero_iff_of_nonneg hnonneg (hXint.sub hYint)).mp hintzero
  have hevery : (fun x => X x - Y x) = (fun _ => (0 : ℝ)) :=
    continuous_eq_of_ae_eq_volume (hXcont.sub hYcont) continuous_const hae
  have haxes (x : ℝ³) (j : Fin 3) :
      fderiv ℝ z x (axis j) = 0 := by
    have hzero := congrFun hevery x
    have hprod : (r x) ^ 2 * ∑ i : Fin 3, ‖fderiv ℝ z x (axis i)‖ ^ 2 = 0 := by
      rw [hdecomp x] at hzero
      linarith
    have hsum : (∑ i : Fin 3, ‖fderiv ℝ z x (axis i)‖ ^ 2) = 0 :=
      (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero 2 (ne_of_gt (hrpos x)))
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      sq_nonneg ‖fderiv ℝ z x (axis i)‖)).mp hsum j (Finset.mem_univ j)
    apply norm_eq_zero.mp
    nlinarith [norm_nonneg (fderiv ℝ z x (axis j))]
  have hzconstant := constant_of_coordinate_fderiv_eq_zero z (hz.differentiable (by simp)) haxes
  obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff (z 0)).mp (hznorm 0)
  have hfinal (x : ℝ³) : U x =
      Complex.exp ((θ : ℂ) * Complex.I) * ψ x := by
    have hf : U x = ψ x * z x := hfactor x
    rw [hf, hzconstant x, ← hθ]
    exact mul_comm _ _
  have hclass : u.val (MultiIndex.zero 1) =
      Complex.exp ((θ : ℂ) * Complex.I) • v.val (MultiIndex.zero 1) := by
    apply Lp.ext
    filter_upwards [minimizerRepresentative_ae u hmass henergy,
      minimizerRepresentative_ae w hm he,
      Lp.coeFn_smul (Complex.exp ((θ : ℂ) * Complex.I)) (v.val (MultiIndex.zero 1))]
      with x hux hvx hs
    simp only [Pi.smul_apply] at hs
    rw [hs, hux]
    change U x = Complex.exp ((θ : ℂ) * Complex.I) • v.val (MultiIndex.zero 1) x
    change v.val (MultiIndex.zero 1) x = ψ x at hvx
    rw [hvx, smul_eq_mul]
    exact hfinal x
  refine ⟨v, θ, hm, he, hψpos, ?_, hclass, hfinal⟩
  intro x
  change (ψ x).im = 0
  rw [hψreal]
  rfl

end StrongCoupling.Pekar

end
