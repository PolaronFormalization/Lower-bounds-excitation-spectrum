module

public import StrongCoupling.Analysis.Sobolev.OddExtension
public import StrongCoupling.Analysis.Sobolev.OddGraph
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Hessian.Modes.Kernel
public import StrongCoupling.Classical.Hessian.Radial.RealForm
public import StrongCoupling.Classical.Reflection.Interaction

/-!
# Odd extensions of real tests

Identify the weak derivatives of a reflected test and express its mass and
Dirichlet energy using the positive half-space alone.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Set
namespace StrongCoupling.Pekar

theorem coulombPairing_eq_odd_halfSpace
    (n : ℝ³) (hn : ‖n‖ = 1)
    {ρ : ℝ³ → ℝ}
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume)
    (hodd : ∀ x, ρ (halfSpaceReflection n 0 x) = -ρ x) :
    (∫ x, ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y) =
      ∫ x in positiveNormalHalfSpace n,
        ∫ y in positiveNormalHalfSpace n,
          2 * (‖x - y‖⁻¹ - ‖x - normalReflection n y‖⁻¹) * ρ x * ρ y := by
  rw [coulombPairing_eq_halfSpace_quadrants n hn 0 h₁ h₃]
  apply setIntegral_congr_fun (isOpen_affinePositiveHalfSpace n 0).measurableSet
  intro x _
  apply setIntegral_congr_fun (isOpen_affinePositiveHalfSpace n 0).measurableSet
  intro y _
  have hs : halfSpaceReflection n 0 y = normalReflection n y := by
    rw [halfSpaceReflection_apply]
    simp only [zero_smul, sub_zero, add_zero]
  unfold quadrantIntegrand
  dsimp only
  rw [hodd x, hodd y, hs]
  ring

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped ContDiff
namespace StrongCoupling.Pekar

def oddRealTest (n : ℝ³)
    (φ : HalfSpaceCompactTest n) (x : ℝ³) : ℝ :=
  ((compactHalfSpaceOddExtension n φ).val x).re

lemma oddRealTest_smooth (n : ℝ³)
    (φ : HalfSpaceCompactTest n) :
    ContDiff ℝ ∞ (oddRealTest n φ) :=
  Complex.reCLM.contDiff.comp ((compactHalfSpaceOddExtension n φ).val.smooth (⊤ : ℕ∞))

lemma oddRealTest_compact (n : ℝ³)
    (φ : HalfSpaceCompactTest n) :
    HasCompactSupport (oddRealTest n φ) :=
  (compactHalfSpaceOddExtension n φ).property.comp_left (g := Complex.re) (by simp)

lemma oddRealTest_odd (n : ℝ³)
    (φ : HalfSpaceCompactTest n) (x : ℝ³) :
    oddRealTest n (φ) (normalReflection n x) =
      -oddRealTest n φ x := by
  unfold oddRealTest
  rw [compactHalfSpaceOddExtension_odd n φ x, Complex.neg_re]

def oddTestDensity (n : ℝ³)
    (φ : HalfSpaceCompactTest n) (x : ℝ³) : ℝ :=
  (unitChoquardRepresentative x).re * oddRealTest n φ x

lemma oddTestDensity_odd (n : ℝ³)
    (_hn : ‖n‖ = 1) (φ : HalfSpaceCompactTest n) (x : ℝ³) :
    oddTestDensity n φ (halfSpaceReflection n 0 x) =
      -oddTestDensity n φ x := by
  have hs : halfSpaceReflection n 0 x = normalReflection n x := by
    rw [halfSpaceReflection_apply]
    simp only [zero_smul, sub_zero, add_zero]
  have hQ : (unitChoquardRepresentative (normalReflection n x)).re =
      (unitChoquardRepresentative x).re := by
    rw [unitChoquardRepresentative_radial_profile,
      unitChoquardRepresentative_radial_profile,
      (normalReflection n).norm_map]
  unfold oddTestDensity
  rw [hs, hQ, oddRealTest_odd]
  ring

lemma oddTestDensity_memLp_one (n : ℝ³)
    (φ : HalfSpaceCompactTest n) :
    MemLp (oddTestDensity n φ) 1 volume := by
  have hc : Continuous (oddTestDensity n φ) :=
    (Complex.continuous_re.comp unitChoquardRepresentative_contDiff.continuous).mul
      (oddRealTest_smooth n φ).continuous
  exact hc.memLp_of_hasCompactSupport
    (oddRealTest_compact n φ).mul_left

lemma oddTestDensity_memLp_three (n : ℝ³)
    (φ : HalfSpaceCompactTest n) :
    MemLp (oddTestDensity n φ) 3 volume := by
  have hc : Continuous (oddTestDensity n φ) :=
    (Complex.continuous_re.comp unitChoquardRepresentative_contDiff.continuous).mul
      (oddRealTest_smooth n φ).continuous
  exact hc.memLp_of_hasCompactSupport
    (oddRealTest_compact n φ).mul_left

end StrongCoupling.Pekar

end

section

open MeasureTheory
namespace StrongCoupling.Pekar

def oddRealTestExtension (n : ℝ³)
    (φ : HalfSpaceCompactTest n) : RealWeakSpace 1 :=
  ofRealTest (oddRealTest n φ)
    (oddRealTest_smooth n φ)
    (oddRealTest_compact n φ)

lemma oddRealTestExtension_zeroth_ae
    (n : ℝ³) (φ : HalfSpaceCompactTest n) :
    (RealWeakSpace.toComplex (oddRealTestExtension n φ)).val
      (MultiIndex.zero 1) =ᵐ[volume]
        (fun x => (oddRealTest n φ x : ℂ)) := by
  change (ofTest 1
    (Test.ofRealFunction (oddRealTest n φ)
      (oddRealTest_smooth n φ)
      (oddRealTest_compact n φ))).val
        (MultiIndex.zero 1) =ᵐ[volume] _
  rw [ofTest_zeroth]
  exact Test.toLp_ae 2 _

lemma oddRealTestExtension_odd
    (n : ℝ³) (φ : HalfSpaceCompactTest n) :
    orthogonalIsometry (normalReflection n)
      (RealWeakSpace.toComplex (oddRealTestExtension n φ)) =
      -RealWeakSpace.toComplex (oddRealTestExtension n φ) := by
  let g := RealWeakSpace.toComplex (oddRealTestExtension n φ)
  apply weakSpace_zeroth_injective 1
  change (orthogonalIsometry (normalReflection n) g).val
      (MultiIndex.zero 1) = (-g).val (MultiIndex.zero 1)
  rw [orthogonalIsometry_zero]
  apply Lp.ext
  have hAE := oddRealTestExtension_zeroth_ae n φ
  have ha := ((normalReflection n).measurePreserving).quasiMeasurePreserving.ae hAE
  filter_upwards [orthogonalPullback_ae (normalReflection n)
      (g.val (MultiIndex.zero 1)), ha, hAE,
      Lp.coeFn_neg (g.val (MultiIndex.zero 1))]
      with x hp hy hx hneg
  change _ = (-g.val (MultiIndex.zero 1)) x
  rw [hp, hy, hneg]
  simp only [Pi.neg_apply]
  rw [hx, oddRealTest_odd n φ x, Complex.ofReal_neg]

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped ContDiff
namespace StrongCoupling.Pekar

lemma oddRealTestExtension_first_ae
    (n : ℝ³) (φ : HalfSpaceCompactTest n) (j : Fin 3) :
    (RealWeakSpace.toComplex (oddRealTestExtension n φ)).val
      (firstIndex j) =ᵐ[volume]
        (fun x => ((fderiv ℝ (oddRealTest n φ) x
          (axis j) : ℝ) : ℂ)) := by
  let F := oddRealTest n φ
  let ψ := Test.ofRealFunction F
    (oddRealTest_smooth n φ)
    (oddRealTest_compact n φ)
  change (ofTest 1 ψ).val (firstIndex j) =ᵐ[volume] _
  rw [ofTest_first_coordinate]
  filter_upwards [Test.toLp_ae 2
    (Test.coordinateDerivative j ψ)] with x hx
  rw [hx, Test.coordinateDerivative_apply]
  have hd := Complex.ofRealCLM.hasFDerivAt.comp x
    (((oddRealTest_smooth n φ).differentiable (by simp)) x).hasFDerivAt
  change HasFDerivAt (fun y : ℝ³ => (F y : ℂ))
    (Complex.ofRealCLM.comp (fderiv ℝ F x)) x at hd
  change (fderiv ℝ (fun y : ℝ³ => (F y : ℂ)) x)
    (axis j) = _
  rw [hd.fderiv]
  rfl

end StrongCoupling.Pekar

end

section

open MeasureTheory
namespace StrongCoupling.Pekar

lemma oddSobolev_mass_norm_sq_halfSpace
    (n : ℝ³) (hn : ‖n‖ = 1)
    (g : WeakSpace 1)
    (hodd : orthogonalIsometry (normalReflection n) g = -g) :
    ‖g.val (MultiIndex.zero 1)‖ ^ 2 =
      2 * ‖halfSpaceL2Restriction n (g.val (MultiIndex.zero 1))‖ ^ 2 := by
  have hzero : orthogonalPullback (normalReflection n)
      (g.val (MultiIndex.zero 1)) =
      -g.val (MultiIndex.zero 1) := by
    calc
      _ = (orthogonalIsometry (normalReflection n) g).val
          (MultiIndex.zero 1) :=
        (orthogonalIsometry_zero (normalReflection n) g).symm
      _ = (-g).val (MultiIndex.zero 1) :=
        congrArg (fun h : WeakSpace 1 => h.val (MultiIndex.zero 1)) hodd
      _ = _ := rfl
  have hs := halfSpaceL2_norm_sq_split n hn (g.val (MultiIndex.zero 1))
  rw [hzero, map_neg, norm_neg] at hs
  linarith

lemma oddSobolev_gradient_norm_sq_halfSpace
    (n : ℝ³) (hn : ‖n‖ = 1)
    (g : WeakSpace 1)
    (hodd : orthogonalIsometry (normalReflection n) g = -g) :
    (∑ j : Fin 3, ‖g.val (firstIndex j)‖ ^ 2) =
      2 * ∑ j : Fin 3,
        ‖halfSpaceL2Restriction n (g.val (firstIndex j))‖ ^ 2 := by
  have hs := oddSobolev_norm_sq n hn g hodd
  rw [weakSpace_norm_sq, sum_firstOrderIndex,
    halfSpaceSobolevAmbient_norm_sq] at hs
  change ‖g.val (MultiIndex.zero 1)‖ ^ 2 +
      (∑ j : Fin 3, ‖g.val (firstIndex j)‖ ^ 2) =
    2 * (‖halfSpaceL2Restriction n (g.val (MultiIndex.zero 1))‖ ^ 2 +
      ∑ j : Fin 3,
        ‖halfSpaceL2Restriction n (g.val (firstIndex j))‖ ^ 2) at hs
  have hz := oddSobolev_mass_norm_sq_halfSpace n hn g hodd
  linarith

end StrongCoupling.Pekar

end
