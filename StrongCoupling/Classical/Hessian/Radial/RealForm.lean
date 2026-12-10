module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.FirstOrder
public import StrongCoupling.Analysis.Sobolev.Modulus
public import StrongCoupling.Analysis.Sobolev.Profiles
public import StrongCoupling.Analysis.Sobolev.Regularity
public import StrongCoupling.Classical.Hessian.Radial.Composition
public import StrongCoupling.Classical.Hessian.Radial.Linearization
public import StrongCoupling.Classical.Hessian.Radial.WeakEquation
public import StrongCoupling.Classical.Reflection.YukawaRepresentation

/-!
# Real test functions and the linearized bilinear form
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

lemma test_real_first_derivative (f : ℝ³ → ℝ)
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (j : Fin 3)
    (x : ℝ³) :
    ((Test.coordinateDerivative j
      (Test.ofRealFunction f hs hc)).val x).im = 0 := by
  rw [Test.coordinateDerivative_apply]
  have hd := Complex.ofRealCLM.hasFDerivAt.comp x
    ((hs.differentiable (by simp) x).hasFDerivAt)
  have he : (fun y => (f y : ℂ)) = Complex.ofRealCLM ∘ f := rfl
  change (fderiv ℝ (fun y => (f y : ℂ)) x (axis j)).im = 0
  rw [he, hd.fderiv]
  change (((fderiv ℝ f x (axis j) : ℝ) : ℂ)).im = 0
  exact Complex.ofReal_im _

lemma test_ofReal_mem_realGraph (f : ℝ³ → ℝ)
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (ofTest 1 (Test.ofRealFunction f hs hc)).val ∈
      realWeakGraph 1 := by
  apply (mem_realWeakGraph_iff _).mpr
  refine ⟨(ofTest 1 _).property, ?_⟩
  intro β
  have hr : ∀ᵐ x ∂volume,
      ((ofTest 1 (Test.ofRealFunction f hs hc)).val β x).im = 0 := by
    obtain ⟨o, rfl⟩ := firstOrderIndexMap_surjective β
    cases o with
    | none =>
      change ∀ᵐ x ∂volume, ((ofTest 1 _).val (MultiIndex.zero 1) x).im = 0
      rw [ofTest_zeroth]
      filter_upwards [Test.toLp_ae 2 (Test.ofRealFunction f hs hc)] with x hx
      rw [hx]
      rfl
    | some j =>
      change ∀ᵐ x ∂volume, ((ofTest 1 _).val (firstIndex j) x).im = 0
      rw [ofTest_first_coordinate]
      filter_upwards [Test.toLp_ae 2
        (Test.coordinateDerivative j (Test.ofRealFunction f hs hc))] with x hx
      rw [hx]
      exact test_real_first_derivative f hs hc j x
  apply Lp.ext
  filter_upwards [l2Conjugation_ae
    ((ofTest 1 (Test.ofRealFunction f hs hc)).val β), hr] with x hx hy
  rw [hx]
  apply Complex.ext <;>
    simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, hy, neg_zero]

/-- A real compact test function as an element of the real Sobolev space. -/
def ofRealTest (f : ℝ³ → ℝ)
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : RealWeakSpace 1 :=
  ⟨(ofTest 1 (Test.ofRealFunction f hs hc)).val,
    test_ofReal_mem_realGraph f hs hc⟩

@[simp] lemma ofRealTest_toComplex (f : ℝ³ → ℝ)
    (hs : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    RealWeakSpace.toComplex (ofRealTest f hs hc) =
      ofTest 1 (Test.ofRealFunction f hs hc) := rfl

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

/-- The sesquilinear test expression for the normalized L₊ equation. -/
def unitLinearizedTestPairing (h k : WeakSpace 1) : ℂ :=
  ⟪gradientMap h, gradientMap k⟫_ℂ +
    ⟪h.val (MultiIndex.zero 1), k.val (MultiIndex.zero 1)⟫_ℂ -
    ⟪unitLinearizedSource h, k.val (MultiIndex.zero 1)⟫_ℂ

/-- The real normalized H¹ form, with the exact V and 2Q C(Qh) terms. -/
def unitLinearizedRealForm (h k : RealWeakSpace 1) : ℝ :=
  (unitLinearizedTestPairing (RealWeakSpace.toComplex h)
    (RealWeakSpace.toComplex k)).re

lemma unitLinearizedSource_ae_real (h : RealWeakSpace 1) :
    ∀ᵐ x ∂volume, (unitLinearizedSource (RealWeakSpace.toComplex h) x).im = 0 := by
  have hC (x : ℝ³) :
      (unitLinearizedCoulomb (RealWeakSpace.toComplex h) x).im = 0 := by
    unfold unitLinearizedCoulomb
    exact coulombPotential_ofReal_im _ x
  filter_upwards [unitLinearizedSource_ae (RealWeakSpace.toComplex h),
    RealWeakSpace.coordinate_ae_real h (MultiIndex.zero 1)] with x hx hy
  simp only [RealWeakSpace.toComplex_coordinate] at hx
  rw [hx]
  have htwo : (2 : ℂ).im = 0 := by norm_num
  simp only [Complex.add_im, Complex.mul_im,
    unitChoquardPotential_im, unitChoquardRepresentative_im,
    hC, hy, htwo, mul_zero, zero_mul, add_zero]

lemma unitLinearizedTestPairing_real (h k : RealWeakSpace 1) :
    (unitLinearizedTestPairing (RealWeakSpace.toComplex h)
      (RealWeakSpace.toComplex k)).im = 0 := by
  have hg : (⟪gradientMap (RealWeakSpace.toComplex h),
      gradientMap (RealWeakSpace.toComplex k)⟫_ℂ).im = 0 := by
    rw [PiLp.inner_apply]
    change Complex.imCLM (∑ j : Fin 3,
      ⟪gradientMap (RealWeakSpace.toComplex h) j,
        gradientMap (RealWeakSpace.toComplex k) j⟫_ℂ) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [gradientMap_apply, gradientMap_apply]
    simp only [Complex.imCLM_apply, RealWeakSpace.toComplex_coordinate]
    exact L2.inner_im_eq_zero_of_real_ae _ _
      (RealWeakSpace.coordinate_ae_real h (firstIndex j))
      (RealWeakSpace.coordinate_ae_real k (firstIndex j))
  have hm := L2.inner_im_eq_zero_of_real_ae _ _
    (RealWeakSpace.coordinate_ae_real h (MultiIndex.zero 1))
    (RealWeakSpace.coordinate_ae_real k (MultiIndex.zero 1))
  have hs := L2.inner_im_eq_zero_of_real_ae _ _ (unitLinearizedSource_ae_real h)
    (RealWeakSpace.coordinate_ae_real k (MultiIndex.zero 1))
  change (_ + _ - _ : ℂ).im = 0
  rw [Complex.sub_im, Complex.add_im, hg]
  simp only [RealWeakSpace.toComplex_coordinate]
  rw [hm, hs]
  ring

lemma unitLinearizedTestPairing_eq_zero_of_form_null
    (h k : RealWeakSpace 1) (hk : unitLinearizedRealForm h k = 0) :
    unitLinearizedTestPairing (RealWeakSpace.toComplex h)
      (RealWeakSpace.toComplex k) = 0 := by
  apply Complex.ext
  · exact hk
  · exact unitLinearizedTestPairing_real h k

lemma unitLinearizedTestPairing_add (h k l : WeakSpace 1) :
    unitLinearizedTestPairing h (k + l) =
      unitLinearizedTestPairing h k + unitLinearizedTestPairing h l := by
  have hz : (k + l).val (MultiIndex.zero 1) =
      k.val (MultiIndex.zero 1) + l.val (MultiIndex.zero 1) := rfl
  unfold unitLinearizedTestPairing
  rw [map_add, hz, inner_add_right, inner_add_right, inner_add_right]
  ring

lemma unitLinearizedTestPairing_smul (h k : WeakSpace 1) (c : ℂ) :
    unitLinearizedTestPairing h (c • k) = c * unitLinearizedTestPairing h k := by
  have hz : (c • k).val (MultiIndex.zero 1) =
      c • k.val (MultiIndex.zero 1) := rfl
  unfold unitLinearizedTestPairing
  rw [map_smul, hz, inner_smul_right, inner_smul_right, inner_smul_right]
  ring

end StrongCoupling.Pekar

end
