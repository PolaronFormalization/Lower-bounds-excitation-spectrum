module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.OddCore
public import StrongCoupling.Analysis.Sobolev.Regularity
public import StrongCoupling.Classical.Hessian.Radial.RealForm
public import StrongCoupling.Classical.Hessian.Radial.WeakKernel

/-!
# Radial nondegeneracy of the real linearized form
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
open scoped ContDiff InnerProductSpace
namespace StrongCoupling.Pekar

private lemma compact_real_imag_decomposition (φ : Test) :
    φ = Test.add
      (Test.ofRealFunction (fun x => (φ.val x).re)
        (Complex.reCLM.contDiff.comp (φ.val.smooth (⊤ : ℕ∞)))
        (φ.property.comp_left (g := Complex.re) (by simp)))
      (Test.smul Complex.I
        (Test.ofRealFunction (fun x => (φ.val x).im)
          (Complex.imCLM.contDiff.comp (φ.val.smooth (⊤ : ℕ∞)))
          (φ.property.comp_left (g := Complex.im) (by simp)))) := by
  apply Subtype.ext
  apply SchwartzMap.ext
  intro x
  simp only [Test.add_apply, Test.smul_apply]

  change φ.val x = ((φ.val x).re : ℂ) + Complex.I * ((φ.val x).im : ℂ)
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

/-- A null vector of the real form solves the complex weak equation. -/
theorem weakLaplacianEquation_of_unitLinearizedRealForm_null
    (h : RealWeakSpace 1)
    (hnull : ∀ k : RealWeakSpace 1, unitLinearizedRealForm h k = 0) :
    WeakLaplacianEquation 1
      ((RealWeakSpace.toComplex h).val (MultiIndex.zero 1))
      (unitLinearizedSource (RealWeakSpace.toComplex h)) := by
  apply weakLaplacianEquation_of_gradient
  intro φ
  let f : ℝ³ → ℝ := fun x => (φ.val x).re
  let g : ℝ³ → ℝ := fun x => (φ.val x).im
  have hf : ContDiff ℝ ∞ f := Complex.reCLM.contDiff.comp (φ.val.smooth (⊤ : ℕ∞))
  have hg : ContDiff ℝ ∞ g := Complex.imCLM.contDiff.comp (φ.val.smooth (⊤ : ℕ∞))
  have hfc : HasCompactSupport f := φ.property.comp_left (g := Complex.re) (by simp)
  have hgc : HasCompactSupport g := φ.property.comp_left (g := Complex.im) (by simp)
  let kf := ofRealTest f hf hfc
  let kg := ofRealTest g hg hgc
  have hR := unitLinearizedTestPairing_eq_zero_of_form_null h kf (hnull kf)
  have hI := unitLinearizedTestPairing_eq_zero_of_form_null h kg (hnull kg)
  change unitLinearizedTestPairing (RealWeakSpace.toComplex h)
    (ofTest 1 (Test.ofRealFunction f hf hfc)) = 0 at hR
  change unitLinearizedTestPairing (RealWeakSpace.toComplex h)
    (ofTest 1 (Test.ofRealFunction g hg hgc)) = 0 at hI
  have hφ : ofTest 1 φ =
      ofTest 1 (Test.ofRealFunction f hf hfc) +
        Complex.I • ofTest 1 (Test.ofRealFunction g hg hgc) := by
    conv_lhs => rw [compact_real_imag_decomposition φ]
    rw [ofTest_add, ofTest_smul]
  have hz : unitLinearizedTestPairing (RealWeakSpace.toComplex h)
      (ofTest 1 φ) = 0 := by
    rw [hφ, unitLinearizedTestPairing_add, unitLinearizedTestPairing_smul, hR, hI]
    ring
  unfold unitLinearizedTestPairing at hz
  rw [ofTest_zeroth] at hz
  simp only [Complex.ofReal_one, one_mul]
  linear_combination hz

/-- The radial real-form nullspace is zero, without any regularity assumption. -/
theorem unitLinearized_real_form_radial_kernel_trivial
    (h : RealWeakSpace 1)
    (hrad : ∀ U : ℝ³ ≃ₗᵢ[ℝ] ℝ³,
      orthogonalPullback U (h.val (MultiIndex.zero 1)) = h.val (MultiIndex.zero 1))
    (hnull : ∀ k : RealWeakSpace 1, unitLinearizedRealForm h k = 0) :
    h = 0 := by
  have hz := unitLinearized_weak_radial_kernel_trivial
    (RealWeakSpace.toComplex h)
    (RealWeakSpace.coordinate_ae_real h (MultiIndex.zero 1)) hrad
    (weakLaplacianEquation_of_unitLinearizedRealForm_null h hnull)
  apply Subtype.ext
  have hv := congrArg (fun g : WeakSpace 1 => g.val) hz
  exact hv

end StrongCoupling.Pekar

end
