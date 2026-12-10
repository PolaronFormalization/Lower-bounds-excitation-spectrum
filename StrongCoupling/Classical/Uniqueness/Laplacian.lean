module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.ChainRule
public import StrongCoupling.Analysis.Sobolev.EllipticRegularity
public import StrongCoupling.Analysis.Sobolev.EllipticTests
public import StrongCoupling.Analysis.Sobolev.Identities
public import StrongCoupling.Analysis.Sobolev.Mollification
public import StrongCoupling.Analysis.Sobolev.Test
public import StrongCoupling.Analysis.Sobolev.WeakGraph
public import StrongCoupling.Analysis.Sobolev.Weights
public import StrongCoupling.Classical.Decay.Barrier
public import StrongCoupling.Classical.Uniqueness.RadialEquation

/-!
# From weak derivatives to the classical Laplacian
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2 StrongCoupling.Pekar
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace StrongCoupling.Analysis.Sobolev

/-- Compact support of the test alone justifies the first integration by
parts, including every required product integrability premise. -/
lemma compactTest_coordinate_ibp {f : ℝ³ → ℂ}
    (hf : ContDiff ℝ 1 f) (j : Fin 3) (φ : Test) :
    (∫ x, star (φ.val x) * fderiv ℝ f x (axis j)) =
      -(∫ x, star ((Test.coordinateDerivative j φ).val x) * f x) := by
  let ψ := Test.conj φ
  have hcψ : Continuous (fun x => fderiv ℝ ψ.val x (axis j)) :=
    ((ψ.val.smooth 1).continuous_fderiv (by simp)).clm_apply continuous_const
  have hcf : Continuous (fun x => fderiv ℝ f x (axis j)) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi₁ : Integrable (fun x => fderiv ℝ ψ.val x (axis j) * f x) volume :=
    (hcψ.mul hf.continuous).integrable_of_hasCompactSupport
      ((ψ.property.fderiv_apply ℝ (axis j)).mul_right)
  have hi₂ : Integrable (fun x => ψ.val x * fderiv ℝ f x (axis j)) volume :=
    (ψ.val.continuous.mul hcf).integrable_of_hasCompactSupport ψ.property.mul_right
  have hi₀ : Integrable (fun x => ψ.val x * f x) volume :=
    (ψ.val.continuous.mul hf.continuous).integrable_of_hasCompactSupport ψ.property.mul_right
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi₁ hi₂ hi₀
    (fun x _ => (ψ.val.smooth 1).differentiable (by simp) x)
    (fun x _ => hf.differentiable (by simp) x)
  have hstar (x : ℝ³) :
      fderiv ℝ ψ.val x (axis j) =
        star ((Test.coordinateDerivative j φ).val x) := by
    rw [Test.coordinateDerivative_apply]
    change fderiv ℝ (fun y => star (φ.val y)) x (axis j) = _
    exact congrArg (fun L : ℝ³ →L[ℝ] ℂ => L (axis j))
      (fderiv_star (𝕜 := ℝ) (f := (φ.val : ℝ³ → ℂ)) (x := x))
  change (∫ x, star (φ.val x) * fderiv ℝ f x (axis j)) =
    -(∫ x, fderiv ℝ ψ.val x (axis j) * f x) at hibp
  simp_rw [hstar] at hibp
  exact hibp

/-- Two compact-test integrations by parts transfer the second
coordinate derivative. The ordinary function need not be compact supported. -/
lemma compactTest_second_coordinate_ibp {f : ℝ³ → ℂ}
    (hf : ContDiff ℝ ∞ f) (j : Fin 3) (φ : Test) :
    (∫ x, star (φ.val x) * fderiv ℝ
      (fun y => fderiv ℝ f y (axis j)) x (axis j)) =
      ∫ x, star ((Test.coordinateDerivative j
        (Test.coordinateDerivative j φ)).val x) * f x := by
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := (contDiff_infty_iff_fderiv.mp hf).2
  have hdir : ContDiff ℝ ∞ (fun x => fderiv ℝ f x (axis j)) :=
    hdf.clm_apply contDiff_const
  have h₁ := compactTest_coordinate_ibp (hf.of_le (by simp)) j
    (Test.coordinateDerivative j φ)
  have h₂ := compactTest_coordinate_ibp (hdir.of_le (by simp)) j φ
  linear_combination h₂ - h₁

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter
open scoped ContDiff InnerProductSpace
namespace StrongCoupling.Analysis.Sobolev

def spatialClassicalLaplacian (P : ℝ³ → ℂ)
    (x : ℝ³) : ℂ :=
  ∑ j : Fin 3, fderiv ℝ (fun y => fderiv ℝ P y (axis j)) x (axis j)

private lemma compactTest_second_product_integrable {P : ℝ³ → ℂ}
    (hP : ContDiff ℝ ∞ P) (φ : Test) (j : Fin 3) :
    Integrable (fun x => star (φ.val x) * fderiv ℝ
      (fun y => fderiv ℝ P y (axis j)) x (axis j)) volume := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ P) := (contDiff_infty_iff_fderiv.mp hP).2
  have hj : ContDiff ℝ ∞ (fun y => fderiv ℝ P y (axis j)) :=
    hd.clm_apply contDiff_const
  have hc : Continuous (fun x => fderiv ℝ
      (fun y => fderiv ℝ P y (axis j)) x (axis j)) :=
    (hj.continuous_fderiv (by simp)).clm_apply continuous_const
  exact ((Test.conj φ).val.continuous.mul hc).integrable_of_hasCompactSupport
    (Test.conj φ).property.mul_right

/-- A genuine ordinary smooth representative satisfying the pointwise PDE
supplies the L² weak equation. Neither derivatives in L² nor a weak
PDE are hidden among the assumptions. -/
theorem weakLaplacianEquation_of_classical (μ : ℝ) (u f : L²₃)
    (P F : ℝ³ → ℂ) (hP : ContDiff ℝ ∞ P)
    (hu : u =ᵐ[volume] P) (hf : f =ᵐ[volume] F)
    (hPDE : ∀ x, -spatialClassicalLaplacian P x + (μ : ℂ) * P x = F x) :
    WeakLaplacianEquation μ u f := by
  intro φ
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
  have hsecond (j : Fin 3) :
      (ofTest 2 φ).val (MultiIndex.pureAxis 2 j) =
      Test.toLp 2 (Test.coordinateDerivative j
        (Test.coordinateDerivative j φ)) := by
    change Test.toLp 2 (testDerivative (MultiIndex.pureAxis 2 j) φ) = _
    rw [testDerivative_pureAxis_two]
  have hI (j : Fin 3) : Integrable (fun x => star (φ.val x) * fderiv ℝ
      (fun y => fderiv ℝ P y (axis j)) x (axis j)) volume :=
    compactTest_second_product_integrable hP φ j
  have hI₀ : Integrable (fun x => star (φ.val x) * P x) volume :=
    ((Test.conj φ).val.continuous.mul hP.continuous).integrable_of_hasCompactSupport
      (Test.conj φ).property.mul_right
  have hsum : Integrable (fun x => ∑ j : Fin 3, star (φ.val x) * fderiv ℝ
      (fun y => fderiv ℝ P y (axis j)) x (axis j)) volume :=
    integrable_finsetSum Finset.univ (fun j _ => hI j)
  have hformula : (∫ x, star (φ.val x) * F x) =
      -(∑ j : Fin 3, ∫ x, star (φ.val x) * fderiv ℝ
        (fun y => fderiv ℝ P y (axis j)) x (axis j)) +
        (μ : ℂ) * ∫ x, star (φ.val x) * P x := by
    have hfun : (fun x => star (φ.val x) * F x) =
        fun x => -(∑ j : Fin 3, star (φ.val x) * fderiv ℝ
          (fun y => fderiv ℝ P y (axis j)) x (axis j)) +
          (μ : ℂ) * (star (φ.val x) * P x) := by
      funext x
      rw [← hPDE x]
      unfold spatialClassicalLaplacian
      rw [mul_add, mul_neg, Finset.mul_sum]
      ring
    rw [hfun]
    have hadd := integral_add hsum.neg (hI₀.const_mul (μ : ℂ))
    simp only [Pi.neg_apply] at hadd
    rw [hadd, integral_neg, integral_finsetSum Finset.univ (fun j _ => hI j), integral_const_mul]
  have hμ : (starRingEnd ℂ) (μ : ℂ) = (μ : ℂ) := Complex.conj_ofReal μ
  have ht : ⟪ellipticTestOperator μ (ofTest 2 φ), u⟫_ℂ =
      ⟪Test.toLp 2 φ, f⟫_ℂ := by
    rw [ellipticTestOperator_apply, inner_add_left, inner_neg_left, sum_inner,
      inner_smul_left, hμ, ofTest_zeroth]
    simp_rw [hsecond, hinner]
    rw [hinnerF, hformula]
    simp_rw [compactTest_second_coordinate_ibp hP]
  have hconj := congrArg (star : ℂ → ℂ) ht
  have hl : star ⟪ellipticTestOperator μ (ofTest 2 φ), u⟫_ℂ =
      ⟪u, ellipticTestOperator μ (ofTest 2 φ)⟫_ℂ := inner_conj_symm _ _
  have hr : star ⟪Test.toLp 2 φ, f⟫_ℂ =
      ⟪f, Test.toLp 2 φ⟫_ℂ := inner_conj_symm _ _
  rw [hl, hr] at hconj
  exact hconj

end StrongCoupling.Analysis.Sobolev

end

section

open scoped ContDiff
namespace StrongCoupling.Analysis.Sobolev

lemma spatialClassicalLaplacian_continuous {P : ℝ³ → ℂ}
    (hP : ContDiff ℝ ∞ P) : Continuous (spatialClassicalLaplacian P) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ P) := (contDiff_infty_iff_fderiv.mp hP).2
  unfold spatialClassicalLaplacian
  apply continuous_finsetSum Finset.univ
  intro j hj
  have hjc : ContDiff ℝ ∞ (fun x => fderiv ℝ P x (axis j)) :=
    hd.clm_apply contDiff_const
  exact (hjc.continuous_fderiv (by simp)).clm_apply continuous_const

private lemma ofReal_direction (P : ℝ³ → ℝ)
    (hP : ContDiff ℝ ∞ P) (x v : ℝ³) :
    fderiv ℝ (fun y => (P y : ℂ)) x v = ((fderiv ℝ P x v : ℝ) : ℂ) := by
  have hd := Complex.ofRealCLM.hasFDerivAt.comp x
    (((hP.differentiable (by simp)) x).hasFDerivAt)
  change HasFDerivAt (fun y : ℝ³ => (P y : ℂ))
    (Complex.ofRealCLM.comp (fderiv ℝ P x)) x at hd
  rw [hd.fderiv]
  rfl

lemma spatialClassicalLaplacian_ofReal (P : ℝ³ → ℝ)
    (hP : ContDiff ℝ ∞ P) (x : ℝ³) :
    spatialClassicalLaplacian (fun y => (P y : ℂ)) x =
      ((barrierLaplacian P x : ℝ) : ℂ) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ P) := (contDiff_infty_iff_fderiv.mp hP).2
  have hsecond (j : Fin 3) :
      fderiv ℝ (fun y => fderiv ℝ (fun z => (P z : ℂ)) y (axis j)) x (axis j) =
      ((fderiv ℝ (fun y => fderiv ℝ P y (axis j)) x (axis j) : ℝ) : ℂ) := by
    have he : (fun y => fderiv ℝ (fun z => (P z : ℂ)) y (axis j)) =
        fun y => ((fderiv ℝ P y (axis j) : ℝ) : ℂ) := by
      funext y
      exact ofReal_direction P hP y (axis j)
    rw [he]
    exact ofReal_direction _ (hd.clm_apply contDiff_const) x (axis j)
  unfold spatialClassicalLaplacian barrierLaplacian
  simp_rw [hsecond]
  simp only [Fin.sum_univ_three, Complex.ofReal_add]

end StrongCoupling.Analysis.Sobolev

end
