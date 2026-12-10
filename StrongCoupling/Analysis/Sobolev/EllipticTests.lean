module

public import MathPhys.Analysis.Fourier.Physical
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Weights

/-!
# Testing the shifted Laplacian on the compact core

The test operator on H² is −Δ + μ. Density of compact tests allows the equation
to be tested against all H² functions, including inverse Fourier transforms of tests.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory
open scoped InnerProductSpace
namespace StrongCoupling.Analysis.Sobolev

/-- The operator −Δ + μ on the H² test graph. -/
def ellipticTestOperator (μ : ℝ) : WeakSpace 2 →L[ℂ] L²₃ :=
  -(∑ j : Fin 3, coordinate 2 (MultiIndex.pureAxis 2 j)) +
    (μ : ℂ) • coordinate 2 (MultiIndex.zero 2)

lemma ellipticTestOperator_apply (μ : ℝ) (g : WeakSpace 2) :
    ellipticTestOperator μ g =
      -(∑ j : Fin 3, g.val (MultiIndex.pureAxis 2 j)) +
        (μ : ℂ) • g.val (MultiIndex.zero 2) := by
  simp [ellipticTestOperator]

lemma testDerivative_pureAxis_two (j : Fin 3) (φ : Test) :
    testDerivative (MultiIndex.pureAxis 2 j) φ =
      Test.coordinateDerivative j (Test.coordinateDerivative j φ) := by
  fin_cases j <;> apply Subtype.ext <;> rfl

/-- The compact test identity, conjugated so its test variable is complex linear. -/
def WeakLaplacianEquation (μ : ℝ) (u f : L²₃) : Prop :=
  ∀ φ : Test,
    ⟪u, ellipticTestOperator μ (ofTest 2 φ)⟫_ℂ =
      ⟪f, Test.toLp 2 φ⟫_ℂ

/-- Density in the H² graph extends both sides, without assuming u has derivatives. -/
theorem weakLaplacianEquation_iff_sobolevTests (μ : ℝ) (u f : L²₃) :
    WeakLaplacianEquation μ u f ↔ ∀ g : WeakSpace 2,
      ⟪u, ellipticTestOperator μ g⟫_ℂ =
        ⟪f, g.val (MultiIndex.zero 2)⟫_ℂ := by
  constructor
  · intro hw
    have he := (denseRange_ofTest 2).equalizer
      (((innerSL ℂ u).comp (ellipticTestOperator μ)).continuous)
      (((innerSL ℂ f).comp (coordinate 2 (MultiIndex.zero 2))).continuous)
      (funext fun φ => by
        change ⟪u, ellipticTestOperator μ (ofTest 2 φ)⟫_ℂ =
          ⟪f, (ofTest 2 φ).val (MultiIndex.zero 2)⟫_ℂ
        rw [ofTest_zeroth]
        exact hw φ)
    intro g
    exact congrFun he g
  · intro hw φ
    simpa only [ofTest_zeroth] using hw (ofTest 2 φ)

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter Finset
namespace StrongCoupling.Analysis.Sobolev

lemma fourierMonomial_pureAxis_two (j : Fin 3) (k : ℝ³) :
    fourierMonomial (MultiIndex.pureAxis 2 j) k = -(k j : ℂ) ^ 2 := by
  classical
  have he : (∏ i : Fin 3, (Complex.I * (k i : ℂ)) ^ (if i = j then 2 else 0)) =
      (Complex.I * (k j : ℂ)) ^ 2 := by simp
  change (∏ i : Fin 3, (Complex.I * (k i : ℂ)) ^ (if i = j then 2 else 0)) = _
  rw [he, mul_pow, Complex.I_sq]
  ring

/-- The symbol is |k|²+mu on the physical Fourier unitary. -/
theorem ellipticTestOperator_fourier_ae (μ : ℝ) (g : WeakSpace 2) :
    (physicalFourier ℝ³ ℂ) (ellipticTestOperator μ g) =ᵐ[volume]
      fun k => ((‖k‖ ^ 2 + μ : ℝ) : ℂ) *
        (physicalFourier ℝ³ ℂ) (g.val (MultiIndex.zero 2)) k := by
  let a (j : Fin 3) := (physicalFourier ℝ³ ℂ) (g.val (MultiIndex.pureAxis 2 j))
  let z := (physicalFourier ℝ³ ℂ) (g.val (MultiIndex.zero 2))
  have he : (physicalFourier ℝ³ ℂ) (ellipticTestOperator μ g) =
      -(∑ j : Fin 3, a j) + (μ : ℂ) • z := by
    rw [ellipticTestOperator_apply]
    simp only [map_add, map_neg, map_sum, map_smul]
    rfl
  rw [he]
  have hcoords : ∀ᵐ k ∂(volume : Measure ℝ³),
      ∀ j : Fin 3, a j k = fourierMonomial (MultiIndex.pureAxis 2 j) k * z k :=
    ae_all_iff.mpr (fun j => weakSpace_fourier_ae g (MultiIndex.pureAxis 2 j))
  filter_upwards [Lp.coeFn_add (-(∑ j, a j)) ((μ : ℂ) • z),
    Lp.coeFn_neg (∑ j, a j), Lp.coeFn_fun_finsetSum Finset.univ a,
    Lp.coeFn_smul (μ : ℂ) z, hcoords] with k hadd hneg hsum hsmul hc
  rw [hadd, Pi.add_apply, hneg, Pi.neg_apply, hsum, hsmul, Pi.smul_apply, smul_eq_mul]
  simp_rw [hc, fourierMonomial_pureAxis_two]
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_three]
  push_cast
  ring

end StrongCoupling.Analysis.Sobolev

end
