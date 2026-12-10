module

public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Hessian.Modes.Equation
public import StrongCoupling.Classical.Hessian.Modes.OddNull
public import StrongCoupling.Classical.Reflection.YukawaRepresentation

/-!
# The odd kernel of the linearized operator

The directional derivative satisfies the full form equation. Together with the
half-space equality case this characterizes the odd kernel.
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
open scoped Topology
namespace StrongCoupling.Pekar

theorem halfSpaceGround_realProjection_mem_zeroBoundary
    (n : ℝ³)
    (v : HalfSpaceZeroBoundarySpace n) :
    halfSpaceRealProjection n v.val ∈ halfSpaceZeroBoundaryGraph n := by
  obtain ⟨φ, hφ⟩ := exists_halfSpaceCore_approximation n v
  have ht := ((halfSpaceRealProjection n).continuous.tendsto v.val).comp hφ
  apply (halfSpaceCompactCore n).isClosed_topologicalClosure.mem_of_tendsto ht
  apply Eventually.of_forall
  intro k
  change halfSpaceRealProjection n
    (halfSpaceSobolevRestriction n (ofTest 1 (φ k).val)) ∈
      halfSpaceZeroBoundaryGraph n
  rw [halfSpaceRealProjection_compactCore n (φ k)]
  exact halfSpaceCompactTest_mem_zeroBoundaryGraph n
    (realHalfSpaceTest n (φ k))

end StrongCoupling.Pekar

end

section

open MeasureTheory
namespace StrongCoupling.Pekar

theorem halfSpaceGround_realProjection_idempotent
    (n : ℝ³) (v : HalfSpaceSobolevAmbient n) :
    halfSpaceRealProjection n (halfSpaceRealProjection n v) =
      halfSpaceRealProjection n v := by
  ext β : 1
  apply Lp.ext
  have h₁ := halfSpaceRealProjection_coordinate_ae n
    (halfSpaceRealProjection n v) β
  have h₂ := halfSpaceRealProjection_coordinate_ae n v β
  filter_upwards [h₁, h₂] with x h₁ h₂
  rw [h₁, h₂]
  simp

theorem halfSpaceGround_modeProjection_zeroth
    (n : ℝ³) :
    (halfSpaceRealProjection n
      (halfSpaceSobolevRestriction n (halfSpaceModeSobolev n)))
        (MultiIndex.zero 1) =
      (halfSpaceSobolevRestriction n (halfSpaceModeSobolev n))
        (MultiIndex.zero 1) := by
  apply Lp.ext
  let v := halfSpaceSobolevRestriction n (halfSpaceModeSobolev n)
  have hp := halfSpaceRealProjection_coordinate_ae n v (MultiIndex.zero 1)
  have hr := LpToLpRestrictCLM_coeFn ℂ (positiveNormalHalfSpace n)
    ((halfSpaceModeSobolev n).val (MultiIndex.zero 1))
  have hm := ae_restrict_of_ae (s := positiveNormalHalfSpace n)
    (halfSpaceModeSobolev_zeroth_ae n)
  filter_upwards [hp, hr, hm] with x hp hr hm
  change (halfSpaceRealProjection n v (MultiIndex.zero 1)) x =
    (v (MultiIndex.zero 1)) x
  rw [hp]
  have hrep : (v (MultiIndex.zero 1)) x =
      halfSpaceModeRepresentative n x := by
    have hr' : (v (MultiIndex.zero 1)) x =
        ((halfSpaceModeSobolev n).val (MultiIndex.zero 1)) x := by
      change (v (MultiIndex.zero 1)) x =
        ((halfSpaceModeSobolev n).val (MultiIndex.zero 1)) x at hr
      exact hr
    exact hr'.trans hm
  rw [hrep]
  apply Complex.ext <;> simp [halfSpaceModeRepresentative_im n x]

end StrongCoupling.Pekar

end

section

open MeasureTheory
namespace StrongCoupling.Pekar

def halfSpaceGround_modeRealPoint
    (n : ℝ³) (hn : ‖n‖ = 1) :
    HalfSpaceRealZeroBoundarySpace n :=
  ⟨⟨halfSpaceRealProjection n
      (halfSpaceSobolevRestriction n (halfSpaceModeSobolev n)),
      halfSpaceGround_realProjection_mem_zeroBoundary n
        ⟨halfSpaceSobolevRestriction n (halfSpaceModeSobolev n),
          halfSpaceModeSobolev_mem_zeroBoundary n hn⟩⟩,
    halfSpaceGround_realProjection_idempotent n _⟩

def halfSpaceGround_realMode
    (n : ℝ³) (hn : ‖n‖ = 1) :
    RealWeakSpace 1 :=
  realOddExtension n hn
    (halfSpaceGround_modeRealPoint n hn)

theorem halfSpaceGround_realMode_toComplex
    (n : ℝ³) (hn : ‖n‖ = 1) :
    RealWeakSpace.toComplex (halfSpaceGround_realMode n hn) =
      halfSpaceModeSobolev n := by
  let v := halfSpaceGround_modeRealPoint n hn
  let g := halfSpaceGround_realMode n hn
  have hodd : orthogonalIsometry (normalReflection n)
      (RealWeakSpace.toComplex g) =
      -RealWeakSpace.toComplex g := by
    exact (mem_oddSobolevGraph_iff n _).mp
      (((oddHalfSpaceEquiv n hn).symm v.val).property)
  have hres : halfSpaceSobolevRestriction n
      (RealWeakSpace.toComplex g) =
      halfSpaceRealProjection n
        (halfSpaceSobolevRestriction n (halfSpaceModeSobolev n)) := by
    have he := congrArg (fun w : HalfSpaceZeroBoundarySpace n => w.val)
      ((oddHalfSpaceEquiv n hn).apply_symm_apply v.val)
    exact he
  have hzero := congrArg (fun w : HalfSpaceSobolevAmbient n =>
    w (MultiIndex.zero 1)) hres
  rw [halfSpaceGround_modeProjection_zeroth n] at hzero
  exact halfSpaceGround_odd_eq_of_restricted_zeroth_eq n hn _ _
    hodd (halfSpaceModeSobolev_odd n hn) hzero

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

theorem halfSpaceGround_mode_compactPairing_zero
    (n : ℝ³) (φ : Test) :
    unitLinearizedTestPairing (halfSpaceModeSobolev n)
      (ofTest 1 φ) = 0 := by
  let u := halfSpaceModeSobolev n
  let f := unitLinearizedSource u
  have hsecond (j : Fin 3) :
      (ofTest 2 φ).val (MultiIndex.pureAxis 2 j) =
        Test.toLp 2
          (Test.coordinateDerivative j
            (Test.coordinateDerivative j φ)) := by
    change Test.toLp 2
      (testDerivative (MultiIndex.pureAxis 2 j) φ) = _
    rw [testDerivative_pureAxis_two]
  have hw := halfSpaceMode_normal_weak_equation n φ
  change ⟪u.val (MultiIndex.zero 1),
      ellipticTestOperator 1 (ofTest 2 φ)⟫_ℂ =
      ⟪f, Test.toLp 2 φ⟫_ℂ at hw
  rw [ellipticTestOperator_apply, inner_add_right, inner_neg_right,
    inner_sum, inner_smul_right, ofTest_zeroth] at hw
  simp_rw [hsecond] at hw
  rw [← gradient_compactTest_inner] at hw
  simp only [Complex.ofReal_one, one_mul] at hw
  unfold unitLinearizedTestPairing
  rw [ofTest_zeroth]
  change ⟪gradientMap u, gradientMap (ofTest 1 φ)⟫_ℂ +
      ⟪u.val (MultiIndex.zero 1), Test.toLp 2 φ⟫_ℂ -
      ⟪f, Test.toLp 2 φ⟫_ℂ = 0
  linear_combination hw

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

theorem halfSpaceGround_mode_fullPairing_zero
    (n : ℝ³) (k : WeakSpace 1) :
    unitLinearizedTestPairing (halfSpaceModeSobolev n) k = 0 := by
  let u := halfSpaceModeSobolev n
  have hcont : Continuous (fun k : WeakSpace 1 =>
      unitLinearizedTestPairing u k) := by
    have hg : Continuous (fun k : WeakSpace 1 =>
        ⟪gradientMap u, gradientMap k⟫_ℂ) :=
      ((innerSL ℂ (gradientMap u)).continuous.comp
        gradientMap.continuous)
    have hm : Continuous (fun k : WeakSpace 1 =>
        ⟪u.val (MultiIndex.zero 1),
          k.val (MultiIndex.zero 1)⟫_ℂ) :=
      ((innerSL ℂ (u.val (MultiIndex.zero 1))).continuous.comp
        (coordinate 1 (MultiIndex.zero 1)).continuous)
    have hs : Continuous (fun k : WeakSpace 1 =>
        ⟪unitLinearizedSource u,
          k.val (MultiIndex.zero 1)⟫_ℂ) :=
      ((innerSL ℂ (unitLinearizedSource u)).continuous.comp
        (coordinate 1 (MultiIndex.zero 1)).continuous)
    exact (hg.add hm).sub hs
  have he := (denseRange_ofTest 1).equalizer
    hcont continuous_const (funext fun φ =>
      halfSpaceGround_mode_compactPairing_zero n φ)
  exact congrFun he k

theorem halfSpaceGround_realMode_form_null
    (n : ℝ³) (hn : ‖n‖ = 1)
    (k : RealWeakSpace 1) :
    unitLinearizedRealForm (halfSpaceGround_realMode n hn) k = 0 := by
  unfold unitLinearizedRealForm
  rw [halfSpaceGround_realMode_toComplex n hn,
    halfSpaceGround_mode_fullPairing_zero n (RealWeakSpace.toComplex k)]
  simp

theorem halfSpaceGround_realMode_odd
    (n : ℝ³) (hn : ‖n‖ = 1) :
    realOrthogonalIsometry (normalReflection n)
      (halfSpaceGround_realMode n hn) =
      -halfSpaceGround_realMode n hn := by
  apply Subtype.ext
  change (orthogonalIsometry (normalReflection n)
      (RealWeakSpace.toComplex (halfSpaceGround_realMode n hn))).val =
      (-RealWeakSpace.toComplex (halfSpaceGround_realMode n hn)).val
  rw [halfSpaceGround_realMode_toComplex n hn,
    halfSpaceModeSobolev_odd n hn]

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

private lemma reflectionOdd_three_smul_re (c : ℝ) (a b d : ℂ) :
    (((c : ℂ) • a).re + ((c : ℂ) • b).re - ((c : ℂ) • d).re) =
      c * (a.re + b.re - d.re) := by
  simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  ring

private theorem reflectionOdd_linearizedSource_real_smul
    (c : ℝ) (h : WeakSpace 1) :
    unitLinearizedSource (c • h) = c • unitLinearizedSource h := by
  apply Lp.ext
  filter_upwards [unitLinearizedSource_ae (c • h),
    unitLinearizedSource_ae h,
    Lp.coeFn_smul c (unitLinearizedSource h),
    Lp.coeFn_smul c (h.val (MultiIndex.zero 1))]
      with x hsum hh hs hval
  rw [hsum, hs]
  simp only [Pi.smul_apply]
  rw [hh]
  change (c • h).val (MultiIndex.zero 1) x =
    c • h.val (MultiIndex.zero 1) x at hval
  rw [hval, unitLinearizedCoulomb_real_smul]
  simp only [Complex.real_smul]
  ring

theorem unitLinearizedRealForm_smul_left
    (c : ℝ) (h k : RealWeakSpace 1) :
    unitLinearizedRealForm (c • h) k =
      c * unitLinearizedRealForm h k := by
  have hs : unitLinearizedSource
      (RealWeakSpace.toComplex (c • h)) =
      c • unitLinearizedSource (RealWeakSpace.toComplex h) := by
    change unitLinearizedSource (c • RealWeakSpace.toComplex h) = _
    exact reflectionOdd_linearizedSource_real_smul c _
  unfold unitLinearizedRealForm unitLinearizedTestPairing
  change (⟪gradientMap (c • RealWeakSpace.toComplex h),
      gradientMap (RealWeakSpace.toComplex k)⟫_ℂ +
      ⟪(c • RealWeakSpace.toComplex h).val (MultiIndex.zero 1),
        (RealWeakSpace.toComplex k).val (MultiIndex.zero 1)⟫_ℂ -
      ⟪unitLinearizedSource (c • RealWeakSpace.toComplex h),
        (RealWeakSpace.toComplex k).val (MultiIndex.zero 1)⟫_ℂ).re = _
  have hgrad : gradientMap (c • RealWeakSpace.toComplex h) =
      c • gradientMap (RealWeakSpace.toComplex h) :=
    gradientMap.map_smul_of_tower c _
  have hzero : (c • RealWeakSpace.toComplex h).val (MultiIndex.zero 1) =
      c • (RealWeakSpace.toComplex h).val (MultiIndex.zero 1) := rfl
  change unitLinearizedSource (c • RealWeakSpace.toComplex h) = _ at hs
  rw [hgrad, hzero, hs]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_real_left,
    Complex.sub_re, Complex.add_re]
  change (((c : ℂ) •
      ⟪gradientMap (RealWeakSpace.toComplex h),
        gradientMap (RealWeakSpace.toComplex k)⟫_ℂ).re +
      ((c : ℂ) •
        ⟪(RealWeakSpace.toComplex h).val (MultiIndex.zero 1),
          (RealWeakSpace.toComplex k).val (MultiIndex.zero 1)⟫_ℂ).re -
      ((c : ℂ) •
        ⟪unitLinearizedSource (RealWeakSpace.toComplex h),
          (RealWeakSpace.toComplex k).val (MultiIndex.zero 1)⟫_ℂ).re) = _
  exact reflectionOdd_three_smul_re c _ _ _

end StrongCoupling.Pekar

end

section

open MeasureTheory
namespace StrongCoupling.Pekar

def translationMode
    (n : ℝ³) (hn : ‖n‖ = 1) :
    RealWeakSpace 1 :=
  -halfSpaceGround_realMode n hn

theorem translationMode_zeroth_ae
    (n : ℝ³) (hn : ‖n‖ = 1) :
    (RealWeakSpace.toComplex
      (translationMode n hn)).val
        (MultiIndex.zero 1) =ᵐ[volume]
      (fun x => fderiv ℝ unitChoquardRepresentative x n) := by
  change (-RealWeakSpace.toComplex
    (halfSpaceGround_realMode n hn)).val (MultiIndex.zero 1) =ᵐ[volume] _
  rw [halfSpaceGround_realMode_toComplex n hn]
  have hm := halfSpaceModeSobolev_zeroth_ae n
  filter_upwards [Lp.coeFn_neg
    ((halfSpaceModeSobolev n).val (MultiIndex.zero 1)), hm]
    with x hneg hm
  change ((-((halfSpaceModeSobolev n).val
      (MultiIndex.zero 1)) : L²₃) x) = _
  rw [hneg]
  simp only [Pi.neg_apply, hm, neg_neg]

theorem mem_oddKernel_iff_eq_smul_translationMode
    (n : ℝ³) (hn : ‖n‖ = 1)
    (h : RealWeakSpace 1) :
    (realOrthogonalIsometry (normalReflection n) h = -h ∧
      ∀ k : RealWeakSpace 1, unitLinearizedRealForm h k = 0) ↔
    ∃ c : ℝ, h = c • translationMode n hn := by
  constructor
  · rintro ⟨hodd, hnull⟩
    obtain ⟨c, hc⟩ := halfSpaceGround_realOddNull_full_mode n hn h hodd hnull
    have hr : h = c • halfSpaceGround_realMode n hn := by
      apply Subtype.ext
      have he := congrArg (fun w : WeakSpace 1 => w.val) hc
      rw [← halfSpaceGround_realMode_toComplex n hn] at he
      change h.val = (c • halfSpaceGround_realMode n hn).val at he
      exact he
    refine ⟨-c, ?_⟩
    change h = (-c) • (-halfSpaceGround_realMode n hn)
    simpa only [neg_smul, smul_neg, neg_neg] using hr
  · rintro ⟨c, rfl⟩
    let m := halfSpaceGround_realMode n hn
    have hoddm := halfSpaceGround_realMode_odd n hn
    have hoddneg : realOrthogonalIsometry (normalReflection n) (-m) = -(-m) := by
      rw [map_neg, hoddm]
    constructor
    · change realOrthogonalIsometry (normalReflection n) (c • (-m)) =
        -(c • (-m))
      rw [map_smul, hoddneg, smul_neg]
    · intro k
      have hneg : unitLinearizedRealForm (-m) k = 0 := by
        have hs := unitLinearizedRealForm_smul_left (-1) m k
        have hz : unitLinearizedRealForm m k = 0 := by
          dsimp only [m]
          exact halfSpaceGround_realMode_form_null n hn k
        rw [neg_one_smul, hz, mul_zero] at hs
        exact hs
      change unitLinearizedRealForm (c • (-m)) k = 0
      rw [unitLinearizedRealForm_smul_left, hneg, mul_zero]

end StrongCoupling.Pekar

end
