module

public import StrongCoupling.Classical.Electron.GroundState
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Hessian.Modes.Kernel
public import StrongCoupling.Classical.Hessian.Modes.OddTests
public import StrongCoupling.Classical.Hessian.Modes.PositiveMode

/-!
# Compactly supported quotient tests

Dividing by the positive mode is safe on the support of a compact test. The
resulting quotient and its product with the test are smooth and supported away
from the plane.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open Classical MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace Topology
namespace StrongCoupling.Pekar

def halfSpaceGroundSquareFunction (n : ℝ³)
    (φ : HalfSpaceCompactTest n) (x : ℝ³) : ℝ :=
  if x ∈ positiveNormalHalfSpace n then
    (φ.val.val x).re ^ 2 / (halfSpaceModeRepresentative n x).re
  else 0

private lemma halfSpaceGroundSquareFunction_zero_near
    (n : ℝ³) (φ : HalfSpaceCompactTest n)
    {x : ℝ³} (hx : x ∉ tsupport φ.val.val) :
    halfSpaceGroundSquareFunction n φ =ᶠ[𝓝 x] fun _ => 0 := by
  have hφ := notMem_tsupport_iff_eventuallyEq.mp hx
  filter_upwards [hφ] with y hy
  unfold halfSpaceGroundSquareFunction
  by_cases hhy : y ∈ positiveNormalHalfSpace n
  · rw [ite_eq_left hhy, hy]
    simp
  · rw [ite_eq_right hhy]

lemma halfSpaceGroundSquareFunction_smooth
    (n : ℝ³) (φ : HalfSpaceCompactTest n) :
    ContDiff ℝ ∞ (halfSpaceGroundSquareFunction n φ) := by
  let f : ℝ³ → ℝ := fun x => (φ.val.val x).re
  let p : ℝ³ → ℝ := fun x =>
    (halfSpaceModeRepresentative n x).re
  have hf : ContDiff ℝ ∞ f :=
    Complex.reCLM.contDiff.comp (φ.val.val.smooth (⊤ : ℕ∞))
  have hp : ContDiff ℝ ∞ p :=
    Complex.reCLM.contDiff.comp (halfSpaceModeRepresentative_contDiff n)
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ positiveNormalHalfSpace n
  · have hne : p x ≠ 0 := (halfSpaceModeRepresentative_pos n hx).ne'
    have hdiv : ContDiffAt ℝ ∞ (fun y => f y ^ 2 / p y) x :=
      (hf.contDiffAt.pow 2).div hp.contDiffAt hne
    apply hdiv.congr_of_eventuallyEq
    filter_upwards [(isOpen_affinePositiveHalfSpace n 0).mem_nhds hx] with y hy
    simp only [halfSpaceGroundSquareFunction, ite_eq_left hy, f, p]
  · have hnot : x ∉ tsupport φ.val.val := fun hs => hx (φ.property hs)
    exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ³ => (0 : ℝ)) x)
      |>.congr_of_eventuallyEq
        (halfSpaceGroundSquareFunction_zero_near n φ hnot)

lemma halfSpaceGroundSquareFunction_compact
    (n : ℝ³) (φ : HalfSpaceCompactTest n) :
    HasCompactSupport (halfSpaceGroundSquareFunction n φ) := by
  have hs : tsupport (halfSpaceGroundSquareFunction n φ) ⊆
      tsupport φ.val.val := by
    intro x hx
    by_contra hnot
    exact (notMem_tsupport_iff_eventuallyEq.mpr
      (halfSpaceGroundSquareFunction_zero_near n φ hnot)) hx
  exact φ.val.property.of_isClosed_subset (isClosed_tsupport _) hs

def halfSpaceGroundSquareTest (n : ℝ³)
    (φ : HalfSpaceCompactTest n) : HalfSpaceCompactTest n :=
  ⟨Test.ofRealFunction
      (halfSpaceGroundSquareFunction n φ)
      (halfSpaceGroundSquareFunction_smooth n φ)
      (halfSpaceGroundSquareFunction_compact n φ), by
    rw [Test.tsupport_ofRealFunction]
    exact (show tsupport (halfSpaceGroundSquareFunction n φ) ⊆
      tsupport φ.val.val from by
        intro x hx
        by_contra hnot
        exact (notMem_tsupport_iff_eventuallyEq.mpr
          (halfSpaceGroundSquareFunction_zero_near n φ hnot)) hx).trans φ.property⟩

end StrongCoupling.Pekar

end

section

open Classical MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace Topology
namespace StrongCoupling.Pekar

def halfSpaceGroundRatioFunction (n : ℝ³)
    (φ : HalfSpaceCompactTest n) (x : ℝ³) : ℝ :=
  if x ∈ positiveNormalHalfSpace n then
    (φ.val.val x).re / (halfSpaceModeRepresentative n x).re
  else 0

private lemma halfSpaceGroundRatioFunction_zero_near
    (n : ℝ³) (φ : HalfSpaceCompactTest n)
    {x : ℝ³} (hx : x ∉ tsupport φ.val.val) :
    halfSpaceGroundRatioFunction n φ =ᶠ[𝓝 x] fun _ => 0 := by
  have hφ := notMem_tsupport_iff_eventuallyEq.mp hx
  filter_upwards [hφ] with y hy
  unfold halfSpaceGroundRatioFunction
  by_cases hhy : y ∈ positiveNormalHalfSpace n
  · rw [ite_eq_left hhy, hy]
    simp
  · rw [ite_eq_right hhy]

lemma halfSpaceGroundRatioFunction_smooth
    (n : ℝ³) (φ : HalfSpaceCompactTest n) :
    ContDiff ℝ ∞ (halfSpaceGroundRatioFunction n φ) := by
  let f : ℝ³ → ℝ := fun x => (φ.val.val x).re
  let p : ℝ³ → ℝ := fun x =>
    (halfSpaceModeRepresentative n x).re
  have hf : ContDiff ℝ ∞ f :=
    Complex.reCLM.contDiff.comp (φ.val.val.smooth (⊤ : ℕ∞))
  have hp : ContDiff ℝ ∞ p :=
    Complex.reCLM.contDiff.comp (halfSpaceModeRepresentative_contDiff n)
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ positiveNormalHalfSpace n
  · have hne : p x ≠ 0 := (halfSpaceModeRepresentative_pos n hx).ne'
    have hdiv : ContDiffAt ℝ ∞ (fun y => f y / p y) x :=
      hf.contDiffAt.div hp.contDiffAt hne
    apply hdiv.congr_of_eventuallyEq
    filter_upwards [(isOpen_affinePositiveHalfSpace n 0).mem_nhds hx] with y hy
    simp only [halfSpaceGroundRatioFunction, ite_eq_left hy, f, p]
  · have hnot : x ∉ tsupport φ.val.val := fun hs => hx (φ.property hs)
    exact (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ³ => (0 : ℝ)) x)
      |>.congr_of_eventuallyEq
        (halfSpaceGroundRatioFunction_zero_near n φ hnot)

lemma halfSpaceGroundRatioFunction_compact
    (n : ℝ³) (φ : HalfSpaceCompactTest n) :
    HasCompactSupport (halfSpaceGroundRatioFunction n φ) := by
  have hs : tsupport (halfSpaceGroundRatioFunction n φ) ⊆
      tsupport φ.val.val := by
    intro x hx
    by_contra hnot
    exact (notMem_tsupport_iff_eventuallyEq.mpr
      (halfSpaceGroundRatioFunction_zero_near n φ hnot)) hx
  exact φ.val.property.of_isClosed_subset (isClosed_tsupport _) hs

def halfSpaceGroundRatioTest (n : ℝ³)
    (φ : HalfSpaceCompactTest n) : HalfSpaceCompactTest n :=
  ⟨Test.ofRealFunction
      (halfSpaceGroundRatioFunction n φ)
      (halfSpaceGroundRatioFunction_smooth n φ)
      (halfSpaceGroundRatioFunction_compact n φ), by
    rw [Test.tsupport_ofRealFunction]
    exact (show tsupport (halfSpaceGroundRatioFunction n φ) ⊆
      tsupport φ.val.val from by
        intro x hx
        by_contra hnot
        exact (notMem_tsupport_iff_eventuallyEq.mpr
          (halfSpaceGroundRatioFunction_zero_near n φ hnot)) hx).trans φ.property⟩

@[simp] lemma halfSpaceGroundRatioTest_apply
    (n : ℝ³) (φ : HalfSpaceCompactTest n)
    (x : ℝ³) :
    (halfSpaceGroundRatioTest n φ).val.val x =
      (halfSpaceGroundRatioFunction n φ x : ℂ) := rfl

end StrongCoupling.Pekar

end

section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace
namespace StrongCoupling.Pekar

lemma halfMode_real_smooth (n : ℝ³) :
    ContDiff ℝ ∞ (fun x => (halfSpaceModeRepresentative n x).re) :=
  Complex.reCLM.contDiff.comp (halfSpaceModeRepresentative_contDiff n)

def realHalfSpaceTestFunction (n : ℝ³)
    (φ : HalfSpaceCompactTest n) : Test :=
  Test.ofRealFunction (fun x => (φ.val.val x).re)
    (Complex.reCLM.contDiff.comp (φ.val.val.smooth (⊤ : ℕ∞)))
    (φ.val.property.comp_left (g := Complex.re) (by simp))

theorem halfSpaceGroundProduct_eq_realCore
    (n : ℝ³) (φ : HalfSpaceCompactTest n) :
    Test.groundStateProduct
      (fun x => (halfSpaceModeRepresentative n x).re)
      (halfMode_real_smooth n) (halfSpaceGroundRatioTest n φ).val =
        realHalfSpaceTestFunction n φ := by
  apply Subtype.ext
  apply SchwartzMap.ext
  intro x
  rw [Test.groundStateProduct_apply,
    halfSpaceGroundRatioTest_apply]
  change (halfSpaceModeRepresentative n x).re •
      (halfSpaceGroundRatioFunction n φ x : ℂ) =
        ((φ.val.val x).re : ℂ)
  rw [Complex.real_smul]
  by_cases hx : x ∈ positiveNormalHalfSpace n
  · have hp : (halfSpaceModeRepresentative n x).re ≠ 0 :=
      (halfSpaceModeRepresentative_pos n hx).ne'
    simp only [halfSpaceGroundRatioFunction, ite_eq_left hx, ← Complex.ofReal_mul]
    congr 1
    field_simp [hp]
  · have hf : φ.val.val x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hs => hx (φ.property hs))
    simp only [halfSpaceGroundRatioFunction, ite_eq_right hx, Complex.ofReal_zero,
      mul_zero, hf, Complex.zero_re]

theorem halfSpaceGroundEuler_eq_squareTest
    (n : ℝ³) (φ : HalfSpaceCompactTest n) :
    Test.groundStateEulerTest
      (fun x => (halfSpaceModeRepresentative n x).re)
      (halfMode_real_smooth n) (halfSpaceGroundRatioTest n φ).val =
        (halfSpaceGroundSquareTest n φ).val := by
  apply Subtype.ext
  apply SchwartzMap.ext
  intro x
  rw [Test.groundStateEulerTest_apply]
  change (((halfSpaceModeRepresentative n x).re *
      ‖(halfSpaceGroundRatioTest n φ).val.val x‖ ^ 2 : ℝ) : ℂ) =
        (halfSpaceGroundSquareFunction n φ x : ℂ)
  rw [halfSpaceGroundRatioTest_apply, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  by_cases hx : x ∈ positiveNormalHalfSpace n
  · have hp : (halfSpaceModeRepresentative n x).re ≠ 0 :=
      (halfSpaceModeRepresentative_pos n hx).ne'
    simp only [halfSpaceGroundRatioFunction,
      halfSpaceGroundSquareFunction, ite_eq_left hx]
    congr 1
    field_simp [hp]
  · simp only [halfSpaceGroundRatioFunction,
      halfSpaceGroundSquareFunction, ite_eq_right hx, mul_zero, zero_pow (by norm_num : 2 ≠ 0),
      Complex.ofReal_zero]

end StrongCoupling.Pekar

end

section

open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace Topology
namespace StrongCoupling.Pekar

lemma oddRealTest_eq_inside
    (n : ℝ³) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) {x : ℝ³}
    (hx : x ∈ positiveNormalHalfSpace n) :
    oddRealTest n φ x = (φ.val.val x).re := by
  have hc := halfSpaceReflection_normalCoordinate n hn 0 x
  simp only [halfSpaceReflection_apply, zero_smul, sub_zero, add_zero,
    mul_zero, zero_sub] at hc
  have hnot : normalReflection n x ∉ positiveNormalHalfSpace n := by
    change ¬ 0 < ⟪n, normalReflection n x⟫_ℝ
    change 0 < ⟪n, x⟫_ℝ at hx
    rw [hc]
    linarith
  have hz : φ.val.val (normalReflection n x) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hs => hnot (φ.property hs))
  unfold oddRealTest compactHalfSpaceOddExtension
  simp only [Test.add_apply, Test.smul_apply,
    Test.compOrthogonal_apply, hz, mul_zero, add_zero]

lemma oddRealTest_directional_eq_inside
    (n : ℝ³) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) (j : Fin 3) {x : ℝ³}
    (hx : x ∈ positiveNormalHalfSpace n) :
    fderiv ℝ (oddRealTest n φ) x (axis j) =
      fderiv ℝ (fun y => (φ.val.val y).re) x (axis j) := by
  have he : oddRealTest n φ =ᶠ[𝓝 x]
      (fun y => (φ.val.val y).re) := by
    filter_upwards [(isOpen_affinePositiveHalfSpace n 0).mem_nhds hx] with y hy
    exact oddRealTest_eq_inside n hn φ hy
  exact congrArg (fun L : ℝ³ →L[ℝ] ℝ => L (axis j))
    he.fderiv_eq

end StrongCoupling.Pekar

end

section

namespace StrongCoupling.Pekar

lemma halfSpaceMode_ground_pair_algebra
    (n : ℝ³) (x y : ℝ³)
    (p z : ℝ³ → ℝ) :
    (1 / 2 : ℝ) * halfSpaceModeKernel n x y * p x * p y *
        (z x - z y) ^ 2 =
      (1 / 2 : ℝ) * halfSpaceModeKernel n x y * p x * p y *
        ((z x) ^ 2 + (z y) ^ 2) -
        halfSpaceModeKernel n x y * (p x * z x) * (p y * z y) := by
  ring

end StrongCoupling.Pekar

end
