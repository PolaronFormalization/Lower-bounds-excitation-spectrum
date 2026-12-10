module

public import StrongCoupling.Analysis.Riesz.Homogeneous
public import StrongCoupling.Analysis.Sobolev.EllipticTests
public import StrongCoupling.Analysis.Sobolev.YukawaResolvent
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Reflection.EulerEquation

/-!
# Yukawa representation of a minimizer

Testing the weak Euler equation against smooth functions identifies the resolvent
and gives a continuous representative.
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
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

lemma gradient_compactTest_inner (u : WeakSpace 1) (φ : Test) :
    ⟪gradientMap u, gradientMap (ofTest 1 φ)⟫_ℂ =
      -(∑ j : Fin 3, ⟪u.val (MultiIndex.zero 1), Test.toLp 2
        (Test.coordinateDerivative j (Test.coordinateDerivative j φ))⟫_ℂ) := by
  rw [PiLp.inner_apply, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [gradientMap_apply, gradientMap_apply, ofTest_first_coordinate]
  have ht := weakSpace_adjacent_identity u (MultiIndex.zero 1) j
    (by simp [MultiIndex.degree, MultiIndex.zero])
    (Test.coordinateDerivative j φ)
  change ⟪Test.toLp 2 (Test.coordinateDerivative j φ),
    u.val (firstIndex j)⟫_ℂ = -⟪Test.toLp 2
      (Test.coordinateDerivative j (Test.coordinateDerivative j φ)),
      u.val (MultiIndex.zero 1)⟫_ℂ at ht
  have hc := congrArg (star : ℂ → ℂ) ht
  have hleft : star ⟪Test.toLp 2 (Test.coordinateDerivative j φ),
      u.val (firstIndex j)⟫_ℂ =
      ⟪u.val (firstIndex j),
        Test.toLp 2 (Test.coordinateDerivative j φ)⟫_ℂ :=
    inner_conj_symm _ _
  have hright : star ⟪Test.toLp 2
      (Test.coordinateDerivative j (Test.coordinateDerivative j φ)),
      u.val (MultiIndex.zero 1)⟫_ℂ =
      ⟪u.val (MultiIndex.zero 1), Test.toLp 2
        (Test.coordinateDerivative j (Test.coordinateDerivative j φ))⟫_ℂ :=
    inner_conj_symm _ _
  rw [hleft, star_neg, hright] at hc
  exact hc

/-- Integration by parts converts a weak gradient equation into the distributional
Laplacian equation on compact tests. -/
theorem weakLaplacianEquation_of_gradient
    (μ : ℝ) (u : WeakSpace 1) (f : L²₃)
    (hf : ∀ φ : Test,
      ⟪gradientMap u, gradientMap (ofTest 1 φ)⟫_ℂ +
        (μ : ℂ) * ⟪u.val (MultiIndex.zero 1), Test.toLp 2 φ⟫_ℂ =
        ⟪f, Test.toLp 2 φ⟫_ℂ) :
    WeakLaplacianEquation μ (u.val (MultiIndex.zero 1)) f := by
  intro φ
  have hsecond (j : Fin 3) : (ofTest 2 φ).val (MultiIndex.pureAxis 2 j) =
      Test.toLp 2
        (Test.coordinateDerivative j (Test.coordinateDerivative j φ)) := by
    change Test.toLp 2 (testDerivative (MultiIndex.pureAxis 2 j) φ) = _
    rw [testDerivative_pureAxis_two]
  rw [ellipticTestOperator_apply, inner_add_right, inner_neg_right, inner_sum,
    inner_smul_right, ofTest_zeroth]
  simp_rw [hsecond]
  rw [← gradient_compactTest_inner]
  exact hf φ

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

theorem minimizer_weakLaplacianEquation (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) :
    WeakLaplacianEquation (-3 * massEnergy 1)
      (u.val (MultiIndex.zero 1)) (potentialTimesElectron u) := by
  apply weakLaplacianEquation_of_gradient (-3 * massEnergy 1) u (potentialTimesElectron u)
  intro φ
  have he := weak_euler_equation_of_minimizer u hmass henergy (ofTest 1 φ)
  rw [ofTest_zeroth] at he
  have hcoeff : ((-3 * massEnergy 1 : ℝ) : ℂ) =
      -((3 * massEnergy 1 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcoeff]
  linear_combination he

/-- Equality of the L² class with the Yukawa inverse. -/
theorem minimizer_eq_yukawaInverse (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) :
    u.val (MultiIndex.zero 1) =
      yukawaInverse (-3 * massEnergy 1) neg_three_mul_massEnergy_pos (potentialTimesElectron u) :=
  yukawaInverse_unique _ neg_three_mul_massEnergy_pos _ _
    (minimizer_weakLaplacianEquation u hmass henergy)

/-- The minimizer belongs to the order-two Sobolev space. -/
theorem exists_minimizer_sobolev_two (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) :
    ∃ v : WeakSpace 2,
      v.val (MultiIndex.zero 2) = u.val (MultiIndex.zero 1) := by
  obtain ⟨v, hv⟩ := yukawaInverse_mem_sobolev (-3 * massEnergy 1)
    neg_three_mul_massEnergy_pos (potentialTimesElectron u)
  exact ⟨v, hv.trans (minimizer_eq_yukawaInverse u hmass henergy).symm⟩

theorem minimizer_yukawa_ae (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) :
    u.val (MultiIndex.zero 1) =ᵐ[volume]
      yukawaConvolution (-3 * massEnergy 1) (potentialTimesElectron u) := by
  rw [minimizer_eq_yukawaInverse u hmass henergy]
  exact yukawaInverse_ae_integral _ neg_three_mul_massEnergy_pos _

lemma continuous_minimizer_yukawa (u : WeakSpace 1) :
    Continuous (yukawaConvolution (-3 * massEnergy 1) (potentialTimesElectron u)) :=
  continuous_yukawaConvolution neg_three_mul_massEnergy_pos (Lp.memLp _)

lemma integrable_minimizer_yukawa_integrand (u : WeakSpace 1)
    (x : ℝ³) :
    Integrable (fun y => (yukawaKernel (-3 * massEnergy 1) (x - y) : ℂ) *
      potentialTimesElectron u y) volume :=
  integrable_yukawaConvolution neg_three_mul_massEnergy_pos (Lp.memLp _) x

end StrongCoupling.Pekar

end
