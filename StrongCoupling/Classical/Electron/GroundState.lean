module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import StrongCoupling.Classical.Functional
public import StrongCoupling.Classical.Functional.SecondVariation

/-!
# The nonnegative electron form and the ground state transform
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2 StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open Filter
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

/-- The electron quadratic form with its ground state energy subtracted. -/
def electronForm (u h : WeakSpace 1) : ℝ :=
  gradientNorm h ^ 2 - 3 * massEnergy 1 * ‖h.val (MultiIndex.zero 1)‖ ^ 2 -
    2 * ⟪optimalField u, optimalField h⟫_ℝ

private lemma densityField_real_smul_as_real (c : ℝ) (h : WeakSpace 1) :
    optimalField (c • h) = (c ^ 2 : ℝ) • optimalField h := by
  rw [optimalField_real_smul]
  exact (RCLike.real_smul_eq_coe_smul (K := ℂ) (E := L²₃)
    (c ^ 2) (optimalField h)).symm

lemma electronForm_real_smul (u h : WeakSpace 1) (c : ℝ) :
    electronForm u (c • h) = c ^ 2 * electronForm u h := by
  unfold electronForm
  rw [gradientNorm_real_smul_sq, densityField_real_smul_as_real, real_inner_smul_right]
  change c ^ 2 * gradientNorm h ^ 2 -
      3 * massEnergy 1 * ‖c • h.val (MultiIndex.zero 1)‖ ^ 2 -
      2 * (c ^ 2 * ⟪optimalField u, optimalField h⟫_ℝ) = _
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

@[simp] lemma electronForm_zero (u : WeakSpace 1) :
    electronForm u 0 = 0 := by
  simpa only [zero_smul, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] using
    electronForm_real_smul u u 0

/-- The electron form differs from the constrained quadratic coefficient by the squared mixed-
field norm. -/
lemma electronForm_eq_constrained_plus_cross (u h : WeakSpace 1) :
    electronForm u h = electronVariationQuadratic u h -
      3 * massEnergy 1 * ‖h.val (MultiIndex.zero 1)‖ ^ 2 +
      4 * ‖crossDensityField u h‖ ^ 2 := by
  unfold electronForm electronVariationQuadratic
  ring

/-- Comparing the energy of a normalized trial state at the fixed minimizing field gives
nonnegativity on H¹. -/
theorem electronForm_nonneg (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) (h : WeakSpace 1) :
    0 ≤ electronForm u h := by
  by_cases hzero : ‖h.val (MultiIndex.zero 1)‖ = 0
  · have hh : h = 0 := weakSpace_zero_of_zeroth_zero h (norm_eq_zero.mp hzero)
    simpa only [hh, electronForm_zero] using (le_refl (0 : ℝ))
  · let c := ‖h.val (MultiIndex.zero 1)‖⁻¹
    have hr : 0 < ‖h.val (MultiIndex.zero 1)‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    have hc : 0 < c := inv_pos.mpr hr
    have hcunit : c ^ 2 * ‖h.val (MultiIndex.zero 1)‖ ^ 2 = 1 := by
      dsimp [c]
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hzero)]
    have hmtrial : ‖(c • h).val (MultiIndex.zero 1)‖ ^ 2 = 1 := by
      change ‖c • h.val (MultiIndex.zero 1)‖ ^ 2 = 1
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      exact hcunit
    have hj : massEnergy 1 ≤ gradientNorm (c • h) ^ 2 +
        ‖optimalField u‖ ^ 2 - 2 * ⟪optimalField u, optimalField (c • h)⟫_ℝ := by
      calc
        _ ≤ electronEnergy (c • h) := massEnergy_le hmtrial
        _ ≤ electronEnergy (c • h) + ‖optimalField u - optimalField (c • h)‖ ^ 2 :=
          le_add_of_nonneg_right (sq_nonneg _)
        _ = _ := by
          unfold electronEnergy
          rw [norm_sub_sq_real]
          ring
    rw [gradientNorm_real_smul_sq, densityField_real_smul_as_real, real_inner_smul_right,
      minimizer_interaction_energy u hmass henergy] at hj
    have hscaled : 0 ≤ c ^ 2 * electronForm u h := by
      have heq : 3 * massEnergy 1 * (c ^ 2 * ‖h.val (MultiIndex.zero 1)‖ ^ 2) =
          3 * massEnergy 1 := by rw [hcunit, mul_one]
      unfold electronForm
      nlinarith
    by_contra hn
    have hneg : c ^ 2 * electronForm u h < 0 :=
      mul_neg_of_pos_of_neg (sq_pos_of_pos hc) (lt_of_not_ge hn)
    exact (not_lt_of_ge hscaled) hneg

/-- The minimizer belongs to the nullspace of the electron form. -/
theorem electronForm_self (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) : electronForm u u = 0 := by
  have hself : ⟪optimalField u, optimalField u⟫_ℝ = ‖optimalField u‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℝ) (optimalField u)).symm
  unfold electronForm
  rw [hmass, hself]
  have hm := (minimizer_multiplier u hmass henergy).1
  linarith

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped InnerProductSpace ContDiff
namespace StrongCoupling.Pekar

private lemma groundState_directional_identity
    {r : ℝ³ → ℝ} {q : ℝ³ → ℂ}
    {x : ℝ³} (hr : DifferentiableAt ℝ r x)
    (hq : DifferentiableAt ℝ q x) (v : ℝ³) :
    ‖fderiv ℝ (fun y => r y • q y) x v‖ ^ 2 -
        (fderiv ℝ r x v) * fderiv ℝ (fun y => r y * ‖q y‖ ^ 2) x v =
      (r x) ^ 2 * ‖fderiv ℝ q x v‖ ^ 2 := by
  have hn := hq.hasFDerivAt.norm_sq
  have hev := congrArg (fun L : ℝ³ →L[ℝ] ℝ => L v) hn.fderiv
  have hnorm : fderiv ℝ (fun y => ‖q y‖ ^ 2) x v = 2 * ⟪q x, fderiv ℝ q x v⟫_ℝ := by
    simpa only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, two_smul, two_mul] using hev
  rw [fderiv_fun_smul hr hq, fderiv_fun_mul hr hn.differentiableAt]
  change ‖r x • fderiv ℝ q x v + (fderiv ℝ r x v) • q x‖ ^ 2 -
    (fderiv ℝ r x v) * (r x * fderiv ℝ (fun y => ‖q y‖ ^ 2) x v +
      ‖q x‖ ^ 2 * fderiv ℝ r x v) = _
  rw [hnorm, norm_add_sq_real, norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right]
  simp only [Real.norm_eq_abs, mul_pow, sq_abs]
  rw [real_inner_comm (fderiv ℝ q x v) (q x)]
  ring

namespace Test
open StrongCoupling.Analysis.Sobolev.Test

/-- Multiply a compact test by a smooth real weight. -/
def groundStateProduct (r : ℝ³ → ℝ) (hr : ContDiff ℝ ∞ r)
    (q : Test) : Test :=
  mulSmooth (fun x => (r x : ℂ)) (Complex.ofRealCLM.contDiff.comp hr) q

/-- The compact real-valued Euler test ψ|q|². -/
def groundStateEulerTest (r : ℝ³ → ℝ) (hr : ContDiff ℝ ∞ r)
    (q : Test) : Test :=
  ofRealFunction (fun x => r x * ‖q.val x‖ ^ 2)
    (hr.mul ((contDiff_norm_sq ℂ).comp (q.val.smooth (⊤ : ℕ∞))))
    ((q.property.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)).mul_left)

@[simp] lemma groundStateProduct_apply (r : ℝ³ → ℝ)
    (hr : ContDiff ℝ ∞ r) (q : Test) (x : ℝ³) :
    (groundStateProduct r hr q).val x = r x • q.val x := by
  change (r x : ℂ) * q.val x = r x • q.val x
  rw [Complex.real_smul]

@[simp] lemma groundStateEulerTest_apply (r : ℝ³ → ℝ)
    (hr : ContDiff ℝ ∞ r) (q : Test) (x : ℝ³) :
    (groundStateEulerTest r hr q).val x = ((r x * ‖q.val x‖ ^ 2 : ℝ) : ℂ) := rfl

end Test

/-- The exact local compact ground-state identity, with the canonical
coordinate derivatives on both the trial and the Euler test. -/
theorem compact_groundState_directional_identity
    (r : ℝ³ → ℝ) (hr : ContDiff ℝ ∞ r)
    (q : Test) (j : Fin 3) (x : ℝ³) :
    ‖(Test.coordinateDerivative j (Test.groundStateProduct r hr q)).val x‖ ^ 2 -
      (fderiv ℝ r x (axis j)) *
        ((Test.coordinateDerivative j (Test.groundStateEulerTest r hr q)).val x).re =
      (r x) ^ 2 * ‖(Test.coordinateDerivative j q).val x‖ ^ 2 := by
  let e := fun y => r y * ‖q.val y‖ ^ 2
  have he : ContDiff ℝ ∞ e := hr.mul ((contDiff_norm_sq ℂ).comp (q.val.smooth (⊤ : ℕ∞)))
  have hd := Complex.ofRealCLM.hasFDerivAt.comp x
    ((he.differentiable (by simp) x).hasFDerivAt)
  have hde := congrArg (fun L : ℝ³ →L[ℝ] ℂ => L (axis j)) hd.fderiv
  have hp : ((Test.groundStateProduct r hr q).val : ℝ³ → ℂ) =
      (fun y => r y • q.val y) := funext (Test.groundStateProduct_apply r hr q)
  have heta : ((Test.groundStateEulerTest r hr q).val : ℝ³ → ℂ) =
      (fun y => (e y : ℂ)) := rfl
  simp only [ContinuousLinearMap.comp_apply, Function.comp_def, Complex.ofRealCLM_apply] at hde
  rw [Test.coordinateDerivative_apply, hp,
    Test.coordinateDerivative_apply, heta,
    Test.coordinateDerivative_apply, hde, Complex.ofReal_re]
  exact groundState_directional_identity (hr.differentiable (by simp) x)
    q.val.differentiableAt (axis j)

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped InnerProductSpace ContDiff
namespace StrongCoupling.Pekar

private lemma groundProduct_graph_ae (r : ℝ³ → ℝ)
    (hr : ContDiff ℝ ∞ r) (q : Test) :
    (ofTest 1 (Test.groundStateProduct r hr q)).val
      (MultiIndex.zero 1) =ᵐ[volume] (fun x => r x • q.val x) := by
  rw [ofTest_zeroth]
  filter_upwards [Test.toLp_ae 2 (Test.groundStateProduct r hr q)] with x hx
  exact hx.trans (Test.groundStateProduct_apply r hr q x)

private lemma groundEuler_graph_ae (r : ℝ³ → ℝ)
    (hr : ContDiff ℝ ∞ r) (q : Test) :
    (ofTest 1 (Test.groundStateEulerTest r hr q)).val
      (MultiIndex.zero 1) =ᵐ[volume] (fun x => ((r x * ‖q.val x‖ ^ 2 : ℝ) : ℂ)) := by
  rw [ofTest_zeroth]
  exact Test.toLp_ae 2 (Test.groundStateEulerTest r hr q)

private lemma groundState_cross_density_ae (u : WeakSpace 1)
    (r : ℝ³ → ℝ) (hr : ContDiff ℝ ∞ r)
    (hu : u.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (q : Test) :
    crossDensity u (ofTest 1 (Test.groundStateEulerTest r hr q)) =ᵐ[volume]
      electronDensity (ofTest 1 (Test.groundStateProduct r hr q)) := by
  filter_upwards [hu, groundEuler_graph_ae r hr q, groundProduct_graph_ae r hr q] with x hx hη hH
  unfold crossDensity electronDensity density
  rw [hx, hη, hH, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [Complex.star_def, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  ring

/-- The Euler test has precisely the trial's density, as ORIGINAL L² Riesz fields. -/
theorem groundState_crossDensityField (u : WeakSpace 1)
    (r : ℝ³ → ℝ) (hr : ContDiff ℝ ∞ r)
    (hu : u.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (q : Test) :
    crossDensityField u (ofTest 1 (Test.groundStateEulerTest r hr q)) =
      optimalField (ofTest 1 (Test.groundStateProduct r hr q)) := by
  let E := ofTest 1 (Test.groundStateEulerTest r hr q)
  let H := ofTest 1 (Test.groundStateProduct r hr q)
  let hc := (crossDensity_memLp_sixFifths u E).ofReal (K := ℂ)
  let hd := (memLp_electronDensity_sixFifths H).ofReal (K := ℂ)
  rw [optimalField_eq_dualSobolevOperator]
  change dualSobolevOperator (hc.toLp (fun x => (crossDensity u E x : ℂ))) =
    dualSobolevOperator (hd.toLp (fun x => (electronDensity H x : ℂ)))
  apply congrArg dualSobolevOperator
  apply Lp.ext
  filter_upwards [hc.coeFn_toLp, hd.coeFn_toLp, groundState_cross_density_ae u r hr hu q]
    with x hcx hdx he
  exact hcx.trans ((congrArg (fun t : ℝ => (t : ℂ)) he).trans hdx.symm)

private lemma ground_inner_self_real_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x : E) : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [← inner_self_ofReal_re (𝕜 := ℂ) x, ← norm_sq_eq_re_inner (𝕜 := ℂ) x]
  rfl

private lemma ground_mass_inner_eq
    (f E H : L²₃) (r : ℝ³ → ℝ)
    (q : ℝ³ → ℂ)
    (hf : f =ᵐ[volume] (fun x => (r x : ℂ)))
    (hE : E =ᵐ[volume] (fun x => ((r x * ‖q x‖ ^ 2 : ℝ) : ℂ)))
    (hH : H =ᵐ[volume] (fun x => r x • q x)) :
    ⟪f, E⟫_ℂ = ⟪H, H⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf, hE, hH] with x hx hη hprod
  rw [hx, hη, hprod]
  have hself := ground_inner_self_real_norm (r x • q x : ℂ)
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hself
  rw [hself, RCLike.inner_apply']
  change star (r x : ℂ) * ((r x * ‖q x‖ ^ 2 : ℝ) : ℂ) =
    (((r x) ^ 2 * ‖q x‖ ^ 2 : ℝ) : ℂ)
  simp only [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

private lemma ground_mass_pairing_of_ae
    (f E H : L²₃) (r : ℝ³ → ℝ)
    (q : ℝ³ → ℂ)
    (hf : f =ᵐ[volume] (fun x => (r x : ℂ)))
    (hE : E =ᵐ[volume] (fun x => ((r x * ‖q x‖ ^ 2 : ℝ) : ℂ)))
    (hH : H =ᵐ[volume] (fun x => r x • q x)) :
    ⟪f, E⟫_ℂ = ((‖H‖ ^ 2 : ℝ) : ℂ) := by
  rw [ground_mass_inner_eq f E H r q hf hE hH]
  exact ground_inner_self_real_norm H

/-- The same compact Euler test also reproduces the ORIGINAL trial mass. -/
theorem groundState_mass_pairing (u : WeakSpace 1)
    (r : ℝ³ → ℝ) (hr : ContDiff ℝ ∞ r)
    (hu : u.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (q : Test) :
    ⟪u.val (MultiIndex.zero 1),
      (ofTest 1 (Test.groundStateEulerTest r hr q)).val (MultiIndex.zero 1)⟫_ℂ =
      ((‖(ofTest 1 (Test.groundStateProduct r hr q)).val
        (MultiIndex.zero 1)‖ ^ 2 : ℝ) : ℂ) :=
  ground_mass_pairing_of_ae (u.val (MultiIndex.zero 1))
    ((ofTest 1 (Test.groundStateEulerTest r hr q)).val (MultiIndex.zero 1))
    ((ofTest 1 (Test.groundStateProduct r hr q)).val (MultiIndex.zero 1))
    r q.val hu (groundEuler_graph_ae r hr q) (groundProduct_graph_ae r hr q)

private lemma ground_real_complex_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [InnerProductSpace ℂ E] (x y : E) :
    ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  have hr := norm_add_sq_real x y
  have hc := norm_add_sq (𝕜 := ℂ) x y
  change ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (⟪x, y⟫_ℂ).re + ‖y‖ ^ 2 at hc
  linarith

/-- Actual Euler stationarity tested with ψ|q|² converts the form
into its kinetic difference, ready for the local ground-state identity. -/
theorem groundState_form_pairing (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (r : ℝ³ → ℝ) (hr : ContDiff ℝ ∞ r)
    (hu : u.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (q : Test) :
    electronForm u (ofTest 1 (Test.groundStateProduct r hr q)) =
      gradientNorm (ofTest 1 (Test.groundStateProduct r hr q)) ^ 2 -
      ⟪gradientMap u, gradientMap
        (ofTest 1 (Test.groundStateEulerTest r hr q))⟫_ℝ := by
  have hs := stationarity_of_minimizer u hmass henergy
    (ofTest 1 (Test.groundStateEulerTest r hr q))
  rw [groundState_crossDensityField u r hr hu q, groundState_mass_pairing u r hr hu q,
    Complex.ofReal_re] at hs
  rw [← ground_real_complex_inner, ← ground_real_complex_inner] at hs
  unfold electronForm
  linarith

end StrongCoupling.Pekar

end
