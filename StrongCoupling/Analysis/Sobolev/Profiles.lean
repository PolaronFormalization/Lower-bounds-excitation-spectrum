module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import StrongCoupling.Analysis.Sobolev.Test

/-!
# Radial test functions

A normalized radial mollifier and a smooth cutoff with a flat unit ball have fixed
support, normalization and sign properties.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

open MeasureTheory Set
open scoped Topology ContDiff
namespace StrongCoupling.Analysis.Sobolev

/-- The explicit nonnegative unit-ball profile. -/
def radialTestSeed (x : ℝ³) : ℝ := expNegInvGlue (1 - ‖x‖ ^ 2)

theorem radialTestSeed_contDiff : ContDiff ℝ ∞ radialTestSeed :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

theorem radialTestSeed_nonneg (x : ℝ³) : 0 ≤ radialTestSeed x :=
  expNegInvGlue.nonneg _

theorem radialTestSeed_support : tsupport radialTestSeed ⊆
    Metric.closedBall (0 : ℝ³) 1 := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have harg : 0 < 1 - ‖x‖ ^ 2 := by
    by_contra h
    exact hx (expNegInvGlue.zero_of_nonpos (le_of_not_gt h))
  rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith [norm_nonneg x]

theorem radialTestSeed_hasCompactSupport : HasCompactSupport radialTestSeed :=
  (isCompact_closedBall (0 : ℝ³) 1).of_isClosed_subset
    (isClosed_tsupport _) radialTestSeed_support

/-- A positive finite normalization, defined using the fixed spatial volume. -/
def radialTestMass : ℝ := ∫ x, radialTestSeed x ∂volume

theorem radialTestMass_pos : 0 < radialTestMass := by
  apply radialTestSeed_contDiff.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    radialTestSeed_hasCompactSupport radialTestSeed_nonneg (x := 0)
  simp [radialTestSeed]

/-- The normalized radial mollifier with support in the closed unit ball. -/
def unitRadialMollifier (x : ℝ³) : ℝ :=
  radialTestMass⁻¹ * radialTestSeed x

theorem unitRadialMollifier_contDiff : ContDiff ℝ ∞ unitRadialMollifier :=
  contDiff_const.mul radialTestSeed_contDiff

theorem unitRadialMollifier_nonneg (x : ℝ³) :
    0 ≤ unitRadialMollifier x :=
  mul_nonneg (inv_nonneg.mpr radialTestMass_pos.le) (radialTestSeed_nonneg x)

theorem unitRadialMollifier_support : tsupport unitRadialMollifier ⊆
    Metric.closedBall (0 : ℝ³) 1 := by
  exact (tsupport_mul_subset_right : tsupport (fun x => radialTestMass⁻¹ * radialTestSeed x) ⊆
    tsupport radialTestSeed).trans radialTestSeed_support

theorem unitRadialMollifier_hasCompactSupport : HasCompactSupport unitRadialMollifier :=
  (isCompact_closedBall (0 : ℝ³) 1).of_isClosed_subset
    (isClosed_tsupport _) unitRadialMollifier_support

theorem unitRadialMollifier_integrable : Integrable unitRadialMollifier volume :=
  unitRadialMollifier_contDiff.continuous.integrable_of_hasCompactSupport
    unitRadialMollifier_hasCompactSupport

theorem unitRadialMollifier_integral : (∫ x, unitRadialMollifier x ∂volume) = 1 := by
  unfold unitRadialMollifier
  rw [integral_const_mul]
  exact inv_mul_cancel₀ radialTestMass_pos.ne'

theorem unitRadialMollifier_radial {x y : ℝ³} (h : ‖x‖ = ‖y‖) :
    unitRadialMollifier x = unitRadialMollifier y := by
  simp only [unitRadialMollifier, radialTestSeed, h]

/-- A fixed cutoff, one on the closed unit ball and zero
outside the open ball of radius two. -/
def unitSpatialCutoff (x : ℝ³) : ℝ :=
  Real.smoothTransition ((4 - ‖x‖ ^ 2) / 3)

theorem unitSpatialCutoff_contDiff : ContDiff ℝ ∞ unitSpatialCutoff :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const 3)

theorem unitSpatialCutoff_nonneg (x : ℝ³) :
    0 ≤ unitSpatialCutoff x := Real.smoothTransition.nonneg _

theorem unitSpatialCutoff_le_one (x : ℝ³) :
    unitSpatialCutoff x ≤ 1 := Real.smoothTransition.le_one _

theorem unitSpatialCutoff_eq_one {x : ℝ³} (hx : ‖x‖ ≤ 1) :
    unitSpatialCutoff x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hm := mul_nonneg (sub_nonneg.mpr hx)
    (show 0 ≤ 1 + ‖x‖ by linarith [norm_nonneg x])
  nlinarith

theorem unitSpatialCutoff_eq_zero {x : ℝ³} (hx : 2 ≤ ‖x‖) :
    unitSpatialCutoff x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hm := mul_nonneg (sub_nonneg.mpr hx)
    (show 0 ≤ ‖x‖ + 2 by linarith [norm_nonneg x])
  nlinarith

theorem unitSpatialCutoff_support : tsupport unitSpatialCutoff ⊆
    Metric.closedBall (0 : ℝ³) 2 := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  exact hx (unitSpatialCutoff_eq_zero (le_of_lt (lt_of_not_ge h)))

theorem unitSpatialCutoff_hasCompactSupport : HasCompactSupport unitSpatialCutoff :=
  (isCompact_closedBall (0 : ℝ³) 2).of_isClosed_subset
    (isClosed_tsupport _) unitSpatialCutoff_support

theorem unitSpatialCutoff_radial {x y : ℝ³} (h : ‖x‖ = ‖y‖) :
    unitSpatialCutoff x = unitSpatialCutoff y := by simp only [unitSpatialCutoff, h]

end StrongCoupling.Analysis.Sobolev

open MeasureTheory Set
open scoped Topology ContDiff
namespace StrongCoupling.Analysis.Sobolev

namespace Test

/-- Embed a real smooth compactly supported function in the canonical complex test core. -/
def ofRealFunction (f : ℝ³ → ℝ)
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : Test :=
  ofFunction (fun x => (f x : ℂ)) (Complex.ofRealCLM.contDiff.comp hs)
    (hc.comp_left (g := Complex.ofReal) (by simp))

@[simp] theorem ofRealFunction_apply (f : ℝ³ → ℝ)
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x : ℝ³) :
    (ofRealFunction f hs hc).val x = (f x : ℂ) := rfl

@[simp] theorem ofRealFunction_re (f : ℝ³ → ℝ)
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x : ℝ³) :
    ((ofRealFunction f hs hc).val x).re = f x := rfl

@[simp] theorem ofRealFunction_im (f : ℝ³ → ℝ)
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x : ℝ³) :
    ((ofRealFunction f hs hc).val x).im = 0 := rfl

theorem tsupport_ofRealFunction (f : ℝ³ → ℝ)
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    tsupport (ofRealFunction f hs hc).val = tsupport f := by
  change tsupport (Complex.ofReal ∘ f) = tsupport f
  exact tsupport_comp_eq (by simp) _

end Test

/-- The fixed real radial unit-mass mollifier, in the canonical test core. -/
def compactRadialMollifier : Test :=
  Test.ofRealFunction unitRadialMollifier
    unitRadialMollifier_contDiff unitRadialMollifier_hasCompactSupport

/-- The fixed real spatial cutoff, in the canonical test core. -/
def compactSpatialCutoff : Test :=
  Test.ofRealFunction unitSpatialCutoff
    unitSpatialCutoff_contDiff unitSpatialCutoff_hasCompactSupport

@[simp] theorem compactRadialMollifier_apply (x : ℝ³) :
    compactRadialMollifier.val x = (unitRadialMollifier x : ℂ) := rfl

@[simp] theorem compactSpatialCutoff_apply (x : ℝ³) :
    compactSpatialCutoff.val x = (unitSpatialCutoff x : ℂ) := rfl

@[simp] theorem compactRadialMollifier_im (x : ℝ³) :
    (compactRadialMollifier.val x).im = 0 := rfl

@[simp] theorem compactSpatialCutoff_im (x : ℝ³) :
    (compactSpatialCutoff.val x).im = 0 := rfl

theorem compactRadialMollifier_real (x : ℝ³) :
    ∃ r : ℝ, compactRadialMollifier.val x = (r : ℂ) :=
  ⟨unitRadialMollifier x, rfl⟩

theorem compactSpatialCutoff_real (x : ℝ³) :
    ∃ r : ℝ, compactSpatialCutoff.val x = (r : ℂ) :=
  ⟨unitSpatialCutoff x, rfl⟩

theorem compactRadialMollifier_radial {x y : ℝ³} (h : ‖x‖ = ‖y‖) :
    compactRadialMollifier.val x = compactRadialMollifier.val y :=
  congrArg Complex.ofReal (unitRadialMollifier_radial h)

theorem compactSpatialCutoff_radial {x y : ℝ³} (h : ‖x‖ = ‖y‖) :
    compactSpatialCutoff.val x = compactSpatialCutoff.val y :=
  congrArg Complex.ofReal (unitSpatialCutoff_radial h)

theorem compactRadialMollifier_support : tsupport compactRadialMollifier.val ⊆
    Metric.closedBall (0 : ℝ³) 1 := by
  unfold compactRadialMollifier
  rw [Test.tsupport_ofRealFunction]
  exact unitRadialMollifier_support

theorem compactSpatialCutoff_support : tsupport compactSpatialCutoff.val ⊆
    Metric.closedBall (0 : ℝ³) 2 := by
  unfold compactSpatialCutoff
  rw [Test.tsupport_ofRealFunction]
  exact unitSpatialCutoff_support

theorem compactRadialMollifier_integral :
    (∫ x, compactRadialMollifier.val x ∂volume) = 1 := by
  change (∫ x, (unitRadialMollifier x : ℂ) ∂volume) = 1
  rw [integral_complex_ofReal, unitRadialMollifier_integral]
  rfl

theorem compactRadialMollifier_nonneg (x : ℝ³) :
    0 ≤ (compactRadialMollifier.val x).re :=
  unitRadialMollifier_nonneg x

theorem compactSpatialCutoff_nonneg (x : ℝ³) :
    0 ≤ (compactSpatialCutoff.val x).re :=
  unitSpatialCutoff_nonneg x

theorem compactSpatialCutoff_le_one (x : ℝ³) :
    (compactSpatialCutoff.val x).re ≤ 1 :=
  unitSpatialCutoff_le_one x

theorem compactSpatialCutoff_eq_one {x : ℝ³} (hx : ‖x‖ ≤ 1) :
    compactSpatialCutoff.val x = 1 := by
  simp only [compactSpatialCutoff_apply, unitSpatialCutoff_eq_one hx, Complex.ofReal_one]

theorem compactSpatialCutoff_eq_zero {x : ℝ³} (hx : 2 ≤ ‖x‖) :
    compactSpatialCutoff.val x = 0 := by
  simp only [compactSpatialCutoff_apply, unitSpatialCutoff_eq_zero hx, Complex.ofReal_zero]

end StrongCoupling.Analysis.Sobolev
