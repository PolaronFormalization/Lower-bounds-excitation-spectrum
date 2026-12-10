module

public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Hessian.Modes.HalfForm
public import StrongCoupling.Classical.Hessian.Modes.LocalIdentity
public import StrongCoupling.Classical.Hessian.Modes.PairIdentity
public import StrongCoupling.Classical.Hessian.Modes.Ratios

/-!
# The half-space ground-state identity for tests

Combine the local and nonlocal remainders in the quadratic form of a compact real
test.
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

private theorem halfSpaceGround_tested_source
    (n : ℝ³) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    (∫ x in positiveNormalHalfSpace n,
      halfSpaceGroundSquareFunction n φ x *
        barrierLaplacian
          (fun y => (halfSpaceModeRepresentative n y).re) x) =
      (∫ x in positiveNormalHalfSpace n,
        (1 - (unitChoquardPotential x).re) * (φ.val.val x).re ^ 2) -
      (∫ x in positiveNormalHalfSpace n,
        halfSpaceGroundSquareFunction n φ x *
          (∫ y in positiveNormalHalfSpace n,
            halfSpaceModeKernel n x y *
              (halfSpaceModeRepresentative n y).re)) := by
  let p : ℝ³ → ℝ := fun x =>
    (halfSpaceModeRepresentative n x).re
  let q := halfSpaceGroundSquareFunction n φ
  let V : ℝ³ → ℝ := fun x =>
    (unitChoquardPotential x).re
  let K : ℝ³ → ℝ := fun x =>
    ∫ y in positiveNormalHalfSpace n,
      halfSpaceModeKernel n x y * p y
  have hp : ContDiff ℝ ∞ p :=
    Complex.reCLM.contDiff.comp (halfSpaceModeRepresentative_contDiff n)
  have hq : Continuous q :=
    (halfSpaceGroundSquareFunction_smooth n φ).continuous
  have hqs : HasCompactSupport q := halfSpaceGroundSquareFunction_compact n φ
  have hV : Continuous V :=
    Complex.continuous_re.comp unitChoquardPotential_continuous
  have hL : Continuous (barrierLaplacian p) := by
    unfold barrierLaplacian
    apply continuous_finsetSum
    intro j hj
    have hD : ContDiff ℝ ∞ (fun x => fderiv ℝ p x (axis j)) :=
      ((contDiff_infty_iff_fderiv.mp hp).2).clm_apply contDiff_const
    exact (hD.continuous_fderiv (by simp)).clm_apply continuous_const
  have hiL : Integrable (fun x => q x * barrierLaplacian p x) volume :=
    (hq.mul hL).integrable_of_hasCompactSupport hqs.mul_right
  have hf : Continuous (fun x => (φ.val.val x).re) :=
    Complex.continuous_re.comp φ.val.val.continuous
  have hfs : HasCompactSupport (fun x => (φ.val.val x).re) :=
    φ.val.property.comp_left (g := Complex.re) (by simp)
  have hiV : Integrable (fun x => (1 - V x) * (φ.val.val x).re ^ 2) volume := by
    have hi : Integrable (fun x =>
        (1 - V x) * ((φ.val.val x).re * (φ.val.val x).re)) volume :=
      ((continuous_const.sub hV).mul (hf.mul hf)).integrable_of_hasCompactSupport
        (hfs.mul_right).mul_left
    simpa only [pow_two] using hi
  have hKpoint (x : ℝ³) (hx : x ∈ positiveNormalHalfSpace n) :
      q x * K x = (1 - V x) * (φ.val.val x).re ^ 2 -
        q x * barrierLaplacian p x := by
    have he := halfSpaceMode_real_halfSpace_equation n hn x hx
    have hqp := halfSpaceGroundSquare_mul_mode n φ x hx
    have hKeq : K x = -barrierLaplacian p x + (1 - V x) * p x := by
      dsimp only [K, p, V]
      linarith [he]
    calc
      q x * K x = q x * (-barrierLaplacian p x +
          (1 - V x) * p x) := by rw [hKeq]
      _ = (1 - V x) * (q x * p x) -
          q x * barrierLaplacian p x := by ring
      _ = _ := by rw [hqp]
  have hiK : IntegrableOn (fun x => q x * K x)
      (positiveNormalHalfSpace n) volume := by
    apply (hiV.integrableOn.sub hiL.integrableOn).congr
    filter_upwards [ae_restrict_mem (isOpen_affinePositiveHalfSpace n 0).measurableSet]
      with x hx
    exact (hKpoint x hx).symm
  change (∫ x in positiveNormalHalfSpace n, q x * barrierLaplacian p x) =
    (∫ x in positiveNormalHalfSpace n,
      (1 - V x) * (φ.val.val x).re ^ 2) -
      (∫ x in positiveNormalHalfSpace n, q x * K x)
  calc
    _ = ∫ x in positiveNormalHalfSpace n,
          (1 - V x) * (φ.val.val x).re ^ 2 - q x * K x := by
            apply integral_congr_ae
            filter_upwards [ae_restrict_mem
              (isOpen_affinePositiveHalfSpace n 0).measurableSet] with x hx
            linarith [hKpoint x hx]
    _ = _ := integral_sub hiV.integrableOn hiK

private theorem halfSpaceGround_laplacian_integral_sum
    (n : ℝ³) (φ : HalfSpaceCompactTest n) :
    (∫ x in positiveNormalHalfSpace n,
      halfSpaceGroundSquareFunction n φ x *
        barrierLaplacian
          (fun y => (halfSpaceModeRepresentative n y).re) x) =
      ∑ j : Fin 3, ∫ x in positiveNormalHalfSpace n,
        halfSpaceGroundSquareFunction n φ x *
          fderiv ℝ (fun y =>
            fderiv ℝ (fun w => (halfSpaceModeRepresentative n w).re)
              y (axis j)) x (axis j) := by
  let p : ℝ³ → ℝ := fun x =>
    (halfSpaceModeRepresentative n x).re
  let q := halfSpaceGroundSquareFunction n φ
  have hp : ContDiff ℝ ∞ p :=
    Complex.reCLM.contDiff.comp (halfSpaceModeRepresentative_contDiff n)
  have hq : Continuous q :=
    (halfSpaceGroundSquareFunction_smooth n φ).continuous
  have hqs : HasCompactSupport q := halfSpaceGroundSquareFunction_compact n φ
  have hi (j : Fin 3) : IntegrableOn (fun x => q x *
      fderiv ℝ (fun y => fderiv ℝ p y (axis j)) x
        (axis j)) (positiveNormalHalfSpace n) volume := by
    have hD : ContDiff ℝ ∞ (fun y => fderiv ℝ p y (axis j)) :=
      ((contDiff_infty_iff_fderiv.mp hp).2).clm_apply contDiff_const
    exact ((hq.mul ((hD.continuous_fderiv (by simp)).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hqs.mul_right).integrableOn
  change (∫ x in positiveNormalHalfSpace n,
    q x * (∑ j : Fin 3,
      fderiv ℝ (fun y => fderiv ℝ p y (axis j)) x
        (axis j))) = _
  calc
    _ = ∫ x in positiveNormalHalfSpace n, ∑ j : Fin 3,
          q x * fderiv ℝ (fun y => fderiv ℝ p y (axis j)) x
            (axis j) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by
        dsimp only
        rw [Finset.mul_sum])
    _ = _ := by
      rw [integral_finsetSum Finset.univ (fun j _ => hi j)]

theorem halfSpaceGround_compact_local_identity
    (n : ℝ³) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    (∑ j : Fin 3, ∫ x in positiveNormalHalfSpace n,
      (fderiv ℝ (fun y => (φ.val.val y).re) x (axis j)) ^ 2) +
      (∫ x in positiveNormalHalfSpace n,
        (1 - (unitChoquardPotential x).re) * (φ.val.val x).re ^ 2) -
      (∫ x in positiveNormalHalfSpace n,
        halfSpaceGroundSquareFunction n φ x *
          (∫ y in positiveNormalHalfSpace n,
            halfSpaceModeKernel n x y *
              (halfSpaceModeRepresentative n y).re)) =
      ∑ j : Fin 3, ∫ x in positiveNormalHalfSpace n,
        ((halfSpaceModeRepresentative n x).re) ^ 2 *
          (fderiv ℝ (halfSpaceGroundRatioFunction n φ) x
            (axis j)) ^ 2 := by
  let A : Fin 3 → ℝ := fun j => ∫ x in positiveNormalHalfSpace n,
    (fderiv ℝ (fun y => (φ.val.val y).re) x (axis j)) ^ 2
  let B : Fin 3 → ℝ := fun j => ∫ x in positiveNormalHalfSpace n,
    halfSpaceGroundSquareFunction n φ x *
      fderiv ℝ (fun y =>
        fderiv ℝ (fun w => (halfSpaceModeRepresentative n w).re)
          y (axis j)) x (axis j)
  let C : Fin 3 → ℝ := fun j => ∫ x in positiveNormalHalfSpace n,
    ((halfSpaceModeRepresentative n x).re) ^ 2 *
      (fderiv ℝ (halfSpaceGroundRatioFunction n φ) x
        (axis j)) ^ 2
  have hcoord (j : Fin 3) : A j + B j = C j :=
    halfSpaceGround_local_coordinate_energy n φ j
  have hsum : (∑ j : Fin 3, (A j + B j)) = ∑ j : Fin 3, C j :=
    Finset.sum_congr rfl (fun j _ => hcoord j)
  rw [Finset.sum_add_distrib] at hsum
  change (∑ j : Fin 3, A j) +
    (∑ j : Fin 3, ∫ x in positiveNormalHalfSpace n,
      halfSpaceGroundSquareFunction n φ x *
        fderiv ℝ (fun y =>
          fderiv ℝ (fun w => (halfSpaceModeRepresentative n w).re)
            y (axis j)) x (axis j)) = ∑ j : Fin 3, C j at hsum
  rw [← halfSpaceGround_laplacian_integral_sum n φ,
    halfSpaceGround_tested_source n hn φ] at hsum
  dsimp only [A, C] at hsum
  linarith

end StrongCoupling.Pekar

end

section

open MeasureTheory
namespace StrongCoupling.Pekar

private theorem halfSpaceGround_mass_potential_split
    (n : ℝ³) (φ : HalfSpaceCompactTest n) :
    (∫ x in positiveNormalHalfSpace n,
      (1 - (unitChoquardPotential x).re) * (φ.val.val x).re ^ 2) =
      (∫ x in positiveNormalHalfSpace n, (φ.val.val x).re ^ 2) -
      (∫ x in positiveNormalHalfSpace n,
        (unitChoquardPotential x).re * (φ.val.val x).re ^ 2) := by
  let f : ℝ³ → ℝ := fun x => (φ.val.val x).re
  have hf : Continuous f := Complex.continuous_re.comp φ.val.val.continuous
  have hfs : HasCompactSupport f :=
    φ.val.property.comp_left (g := Complex.re) (by simp)
  have hV : Continuous (fun x => (unitChoquardPotential x).re) :=
    Complex.continuous_re.comp unitChoquardPotential_continuous
  have hmass : Integrable (fun x => f x ^ 2) volume := by
    have hi : Integrable (fun x => f x * f x) volume :=
      (hf.mul hf).integrable_of_hasCompactSupport hfs.mul_right
    simpa only [pow_two] using hi
  have hpot : Integrable (fun x => (unitChoquardPotential x).re * f x ^ 2)
      volume := by
    have hi : Integrable (fun x => (unitChoquardPotential x).re *
        (f x * f x)) volume :=
      (hV.mul (hf.mul hf)).integrable_of_hasCompactSupport
        (hfs.mul_right).mul_left
    simpa only [pow_two] using hi
  change (∫ x in positiveNormalHalfSpace n,
    (1 - (unitChoquardPotential x).re) * f x ^ 2) = _
  calc
    _ = ∫ x in positiveNormalHalfSpace n,
          f x ^ 2 - (unitChoquardPotential x).re * f x ^ 2 := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => by ring)
    _ = _ := integral_sub hmass.integrableOn hpot.integrableOn

private theorem halfSpaceGround_source_nested
    (n : ℝ³) (φ : HalfSpaceCompactTest n) :
    (∫ x in positiveNormalHalfSpace n,
      halfSpaceGroundSquareFunction n φ x *
        (∫ y in positiveNormalHalfSpace n,
          halfSpaceModeKernel n x y *
            (halfSpaceModeRepresentative n y).re)) =
      ∫ x in positiveNormalHalfSpace n,
        ∫ y in positiveNormalHalfSpace n,
          halfSpaceModeKernel n x y *
            halfSpaceGroundSquareFunction n φ x *
              (halfSpaceModeRepresentative n y).re := by
  apply setIntegral_congr_fun (isOpen_affinePositiveHalfSpace n 0).measurableSet
  intro x hx
  dsimp only
  rw [← integral_const_mul]
  apply setIntegral_congr_fun (isOpen_affinePositiveHalfSpace n 0).measurableSet
  intro y hy
  ring

theorem halfSpaceGround_compact_integral_identity
    (n : ℝ³) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    (∫ x in positiveNormalHalfSpace n, (φ.val.val x).re ^ 2) +
      (∑ j : Fin 3, ∫ x in positiveNormalHalfSpace n,
        (fderiv ℝ (fun y => (φ.val.val y).re) x (axis j)) ^ 2) -
      (∫ x in positiveNormalHalfSpace n,
        (unitChoquardPotential x).re * (φ.val.val x).re ^ 2) -
      (∫ x in positiveNormalHalfSpace n,
        ∫ y in positiveNormalHalfSpace n,
          halfSpaceModeKernel n x y *
            (φ.val.val x).re * (φ.val.val y).re) =
      (∑ j : Fin 3, ∫ x in positiveNormalHalfSpace n,
        ((halfSpaceModeRepresentative n x).re) ^ 2 *
          (fderiv ℝ (halfSpaceGroundRatioFunction n φ) x
            (axis j)) ^ 2) +
      (1 / 2 : ℝ) *
        ∫ x in positiveNormalHalfSpace n,
          ∫ y in positiveNormalHalfSpace n,
            halfSpaceModeKernel n x y *
              (halfSpaceModeRepresentative n x).re *
              (halfSpaceModeRepresentative n y).re *
              (halfSpaceGroundRatioFunction n φ x -
                halfSpaceGroundRatioFunction n φ y) ^ 2 := by
  have hl := halfSpaceGround_compact_local_identity n hn φ
  have hp := halfSpaceGround_compact_pair_identity n hn φ
  rw [halfSpaceGround_mass_potential_split n φ,
    halfSpaceGround_source_nested n φ] at hl
  linarith

end StrongCoupling.Pekar

end

section

open MeasureTheory
namespace StrongCoupling.Pekar

theorem halfSpaceGround_compact_realForm_identity
    (n : ℝ³) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    unitLinearizedRealForm
      (oddRealTestExtension n φ)
      (oddRealTestExtension n φ) =
      2 * ((∑ j : Fin 3, ∫ x in positiveNormalHalfSpace n,
        ((halfSpaceModeRepresentative n x).re) ^ 2 *
          (fderiv ℝ (halfSpaceGroundRatioFunction n φ) x
            (axis j)) ^ 2) +
      (1 / 2 : ℝ) *
        ∫ x in positiveNormalHalfSpace n,
          ∫ y in positiveNormalHalfSpace n,
            halfSpaceModeKernel n x y *
              (halfSpaceModeRepresentative n x).re *
              (halfSpaceModeRepresentative n y).re *
              (halfSpaceGroundRatioFunction n φ x -
                halfSpaceGroundRatioFunction n φ y) ^ 2) := by
  have hnorm := oddRealTestExtension_halfSpace_norm_integrals n φ
  dsimp only at hnorm
  rcases hnorm with ⟨hmass, hgrad⟩
  have hm :
      ‖halfSpaceL2Restriction n
        ((RealWeakSpace.toComplex (oddRealTestExtension n φ)).val
          (MultiIndex.zero 1))‖ ^ 2 =
      ∫ x in positiveNormalHalfSpace n, (φ.val.val x).re ^ 2 := by
    rw [hmass]
    apply setIntegral_congr_fun (isOpen_affinePositiveHalfSpace n 0).measurableSet
    intro x hx
    dsimp only
    rw [oddRealTest_eq_inside n hn φ hx]
  have hg :
      (∑ j : Fin 3,
        ‖halfSpaceL2Restriction n
          ((RealWeakSpace.toComplex (oddRealTestExtension n φ)).val
            (firstIndex j))‖ ^ 2) =
      ∑ j : Fin 3, ∫ x in positiveNormalHalfSpace n,
        (fderiv ℝ (fun y => (φ.val.val y).re) x (axis j)) ^ 2 := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hgrad j]
    apply setIntegral_congr_fun (isOpen_affinePositiveHalfSpace n 0).measurableSet
    intro x hx
    dsimp only
    rw [oddRealTest_directional_eq_inside n hn φ j hx]
  have hV :
      (∫ x in positiveNormalHalfSpace n,
        (unitChoquardPotential x).re *
          oddRealTest n φ x ^ 2) =
      ∫ x in positiveNormalHalfSpace n,
        (unitChoquardPotential x).re * (φ.val.val x).re ^ 2 := by
    apply setIntegral_congr_fun (isOpen_affinePositiveHalfSpace n 0).measurableSet
    intro x hx
    dsimp only
    rw [oddRealTest_eq_inside n hn φ hx]
  have hK :
      (∫ x in positiveNormalHalfSpace n,
        ∫ y in positiveNormalHalfSpace n,
          halfSpaceModeKernel n x y *
            oddRealTest n φ x *
              oddRealTest n φ y) =
      ∫ x in positiveNormalHalfSpace n,
        ∫ y in positiveNormalHalfSpace n,
          halfSpaceModeKernel n x y *
            (φ.val.val x).re * (φ.val.val y).re := by
    apply setIntegral_congr_fun (isOpen_affinePositiveHalfSpace n 0).measurableSet
    intro x hx
    dsimp only
    apply setIntegral_congr_fun (isOpen_affinePositiveHalfSpace n 0).measurableSet
    intro y hy
    dsimp only
    rw [oddRealTest_eq_inside n hn φ hx,
      oddRealTest_eq_inside n hn φ hy]
  rw [oddRealTestExtension_form_eq_halfSpace n hn φ]
  rw [hm, hg, hV, hK]
  have he := halfSpaceGround_compact_integral_identity n hn φ
  linarith

end StrongCoupling.Pekar

end
