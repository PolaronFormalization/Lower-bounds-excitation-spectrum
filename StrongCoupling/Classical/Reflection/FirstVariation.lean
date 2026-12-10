module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import StrongCoupling.Analysis.Riesz.Homogeneous
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Functional.Binding
public import StrongCoupling.Classical.Functional.CrossDensity
public import StrongCoupling.Classical.Functional.Polarization
public import StrongCoupling.Classical.Functional.Scaling

/-!
# First variation of the electron energy

Differentiate the mass, kinetic energy and optimal field along a real line in the
complex Sobolev space. Cubic mass scaling gives stationarity at a normalized
minimizer.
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
open scoped Topology InnerProductSpace ENNReal NNReal
namespace StrongCoupling.Pekar

private local instance : Fact (1 ≤ (6 / 5 : ENNReal)) := ⟨by
  have he : ENNReal.ofReal (6 / 5 : ℝ) = (6 / 5 : ENNReal) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [← he]
  simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ 6 / 5 by norm_num)⟩

lemma crossDensity_real_smul_right_ae (t : ℝ) (u h : WeakSpace 1) :
    crossDensity u (t • h) =ᵐ[volume] (fun x => t * crossDensity u h x) := by
  filter_upwards [Lp.coeFn_smul t (h.val (MultiIndex.zero 1))] with x hx
  change (t • h).val (MultiIndex.zero 1) x =
    t • h.val (MultiIndex.zero 1) x at hx
  unfold crossDensity
  rw [hx, Complex.real_smul]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, sub_zero]
  ring

lemma crossDensityField_real_smul_right (t : ℝ) (u h : WeakSpace 1) :
    crossDensityField u (t • h) = t • crossDensityField u h := by
  let hA := (crossDensity_memLp_sixFifths u (t • h)).ofReal (K := ℂ)
  let hB := (crossDensity_memLp_sixFifths u h).ofReal (K := ℂ)
  have he : hA.toLp (fun x => (crossDensity u (t • h) x : ℂ)) =
      t • hB.toLp (fun x => (crossDensity u h x : ℂ)) := by
    apply Lp.ext
    filter_upwards [hA.coeFn_toLp, hB.coeFn_toLp,
      crossDensity_real_smul_right_ae t u h,
      Lp.coeFn_smul t (hB.toLp (fun x => (crossDensity u h x : ℂ)))]
      with x ha hb hr hs
    simp only [Pi.smul_apply] at hs
    have hc : (crossDensity u (t • h) x : ℂ) =
        t • (crossDensity u h x : ℂ) := by
      rw [hr, Complex.ofReal_mul, Complex.real_smul]
    exact ha.trans (hc.trans ((congrArg (fun z : ℂ => t • z) hb).symm.trans hs.symm))
  change dualSobolevOperator (hA.toLp (fun x => (crossDensity u (t • h) x : ℂ))) =
    t • dualSobolevOperator (hB.toLp (fun x => (crossDensity u h x : ℂ)))
  rw [he]
  exact (dualSobolevOperator.restrictScalars ℝ).map_smul t _

/-- The linear and quadratic coefficients of a real variation are L² fields. -/
theorem optimalField_real_variation (t : ℝ) (u h : WeakSpace 1) :
    optimalField (u + t • h) = optimalField u +
      (2 * t) • crossDensityField u h + (t ^ 2) • optimalField h := by
  have he := optimalField_add u (t • h)
  change optimalField (u + t • h) = optimalField u +
    (2 : ℝ) • crossDensityField u (t • h) + optimalField (t • h) at he
  rw [crossDensityField_real_smul_right, optimalField_real_smul] at he
  have hc : ((t ^ 2 : ℝ) : ℂ) • optimalField h = (t ^ 2 : ℝ) • optimalField h := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul ((t ^ 2 : ℝ) : ℂ) (optimalField h),
      Lp.coeFn_smul (t ^ 2 : ℝ) (optimalField h)] with x hcomplex hreal
    simp only [Pi.smul_apply] at hcomplex hreal
    rw [hcomplex, hreal, Complex.real_smul, smul_eq_mul]
  rw [hc] at he
  simpa only [smul_smul] using he

theorem hasDerivAt_optimalField_real_variation (u h : WeakSpace 1) :
    HasDerivAt (fun t : ℝ => optimalField (u + t • h))
      ((2 : ℝ) • crossDensityField u h) 0 := by
  have hd := ((hasDerivAt_const (0 : ℝ) (optimalField u)).add
    (((hasDerivAt_id (0 : ℝ)).const_mul 2).smul_const (crossDensityField u h))).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).smul_const (optimalField h))
  have hd' : HasDerivAt (fun t : ℝ => optimalField u +
      (2 * t) • crossDensityField u h + t ^ 2 • optimalField h)
      ((2 : ℝ) • crossDensityField u h) 0 := by
    convert hd using 1 <;>
      first | rfl | norm_num [Pi.add_apply, Pi.pow_apply]
  apply hd'.congr_of_eventuallyEq
  exact Eventually.of_forall fun t => optimalField_real_variation t u h

private lemma affine_real_curve_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x y : F) : HasDerivAt (fun t : ℝ => x + t • y) y 0 := by
  convert (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const y) using 1 <;>
    first | rfl | norm_num [Pi.add_apply]

private lemma complex_curve_norm_sq_deriv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [NormedSpace ℝ F] {f : ℝ → F} {f' : F}
    (hf : HasDerivAt f f' 0) :
    HasDerivAt (fun t => ‖f t‖ ^ 2) (2 * (inner ℂ (f 0) f').re) 0 := by
  have hi := hf.inner ℂ hf
  have hr := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hi
  have hr' : HasDerivAt (fun t => (inner ℂ (f t) (f t)).re)
      ((inner ℂ (f 0) f' + inner ℂ f' (f 0)).re) 0 := by
    exact hr
  convert hr' using 1
  · funext t
    exact norm_sq_eq_re_inner (𝕜 := ℂ) (f t)
  · have hs : (inner ℂ f' (f 0)).re = (inner ℂ (f 0) f').re :=
      inner_re_symm (𝕜 := ℂ) f' (f 0)
    rw [Complex.add_re, hs]
    ring

lemma hasDerivAt_kinetic_variation (u h : WeakSpace 1) :
    HasDerivAt (fun t : ℝ => gradientNorm (u + t • h) ^ 2)
      (2 * (inner ℂ (gradientMap u) (gradientMap h)).re) 0 := by
  have hd := affine_real_curve_deriv (gradientMap u) (gradientMap h)
  have he : (fun t : ℝ => gradientMap (u + t • h)) =
      (fun t => gradientMap u + t • gradientMap h) := by
    funext t
    rw [map_add]
    exact congrArg (fun z => gradientMap u + z)
      ((gradientMap.restrictScalars ℝ).map_smul t h)
  rw [← he] at hd
  simpa only [gradientMap_norm, zero_smul, add_zero] using complex_curve_norm_sq_deriv hd

lemma hasDerivAt_mass_variation (u h : WeakSpace 1) :
    HasDerivAt (fun t : ℝ => ‖(u + t • h).val (MultiIndex.zero 1)‖ ^ 2)
      (2 * (inner ℂ (u.val (MultiIndex.zero 1))
        (h.val (MultiIndex.zero 1))).re) 0 := by
  let L := coordinate 1 (MultiIndex.zero 1)
  have hd := affine_real_curve_deriv (L u) (L h)
  have he : (fun t : ℝ => L (u + t • h)) = (fun t => L u + t • L h) := by
    funext t
    rw [map_add]
    exact congrArg (fun z => L u + z) ((L.restrictScalars ℝ).map_smul t h)
  rw [← he] at hd
  change HasDerivAt (fun t : ℝ => ‖L (u + t • h)‖ ^ 2)
    (2 * (inner ℂ (L u) (L h)).re) 0
  simpa only [zero_smul, add_zero] using complex_curve_norm_sq_deriv hd

theorem hasDerivAt_electronEnergy_real_variation (u h : WeakSpace 1) :
    HasDerivAt (fun t : ℝ => electronEnergy (u + t • h))
      (2 * (inner ℂ (gradientMap u) (gradientMap h)).re -
        4 * (inner ℂ (optimalField u) (crossDensityField u h)).re) 0 := by
  have hf := complex_curve_norm_sq_deriv (hasDerivAt_optimalField_real_variation u h)
  have hf' : HasDerivAt (fun t : ℝ => ‖optimalField (u + t • h)‖ ^ 2)
      (4 * (inner ℂ (optimalField u) (crossDensityField u h)).re) 0 := by
    simp only [zero_smul, add_zero] at hf
    convert hf using 1
    rw [inner_smul_right_eq_smul]
    change 4 * RCLike.re (inner ℂ (optimalField u) (crossDensityField u h)) =
      2 * RCLike.re ((2 : ℝ) • inner ℂ (optimalField u) (crossDensityField u h))
    rw [RCLike.smul_re]
    ring
  exact (hasDerivAt_kinetic_variation u h).sub hf'

/-- The first derivative vanishes in every H¹ direction after subtraction of the mass
multiplier. -/
theorem stationarity_of_minimizer (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) (h : WeakSpace 1) :
    (inner ℂ (gradientMap u) (gradientMap h)).re -
      2 * (inner ℂ (optimalField u) (crossDensityField u h)).re =
        3 * massEnergy 1 *
          (inner ℂ (u.val (MultiIndex.zero 1)) (h.val (MultiIndex.zero 1))).re := by
  let P : ℝ → ℝ := fun t => electronEnergy (u + t • h) -
    massEnergy 1 * (‖(u + t • h).val (MultiIndex.zero 1)‖ ^ 2) ^ 3
  have hP : P 0 = 0 := by simp [P, hmass, henergy]
  have hmin : IsLocalMin P 0 := by
    change ∀ᶠ t in 𝓝 (0 : ℝ), P 0 ≤ P t
    rw [hP]
    exact Eventually.of_forall fun t => sub_nonneg.mpr (by
      simpa only [mul_comm] using electronEnergy_ge_cubic_mass (u + t • h))
  have hd := (hasDerivAt_electronEnergy_real_variation u h).sub
    (((hasDerivAt_mass_variation u h).pow 3).const_mul (massEnergy 1))
  have hd' := hmin.hasDerivAt_eq_zero hd
  simp only [zero_smul, add_zero, hmass, one_pow, mul_one, Nat.cast_ofNat] at hd'
  nlinarith [hd']

theorem first_variation_of_minimizer (u h : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) :
    (inner ℂ (gradientMap u) (gradientMap h)).re -
      2 * (inner ℂ (optimalField u) (crossDensityField u h)).re =
        3 * massEnergy 1 *
          (inner ℂ (u.val (MultiIndex.zero 1)) (h.val (MultiIndex.zero 1))).re :=
  stationarity_of_minimizer u hmass henergy h

end StrongCoupling.Pekar

end
