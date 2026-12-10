module

public import StrongCoupling.Analysis.Riesz.Pairing
public import StrongCoupling.Analysis.Sobolev.OddGraph
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Hessian.Modes.Kernel
public import StrongCoupling.Classical.Hessian.Modes.LocalIdentity
public import StrongCoupling.Classical.Hessian.Modes.OddTests
public import StrongCoupling.Classical.Hessian.Modes.Ratios
public import StrongCoupling.Classical.Reflection.Interaction

/-!
# The nonlocal remainder

Absolute integrability permits interchange of the two points. Symmetrizing gives a
nonnegative integral involving the squared difference of the ratios.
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
namespace StrongCoupling.Pekar

private def groundTrialDensity (n : ℝ³)
    (φ : HalfSpaceCompactTest n) (x : ℝ³) : ℝ :=
  (unitChoquardRepresentative x).re *
    halfSpaceGroundSquareFunction n φ x

private theorem groundTrialDensity_memLp_one (n : ℝ³)
    (φ : HalfSpaceCompactTest n) :
    MemLp (groundTrialDensity n φ) 1 volume := by
  have hc : Continuous (groundTrialDensity n φ) :=
    (Complex.continuous_re.comp unitChoquardRepresentative_contDiff.continuous).mul
      (halfSpaceGroundSquareFunction_smooth n φ).continuous
  exact hc.memLp_of_hasCompactSupport
    (halfSpaceGroundSquareFunction_compact n φ).mul_left

private theorem groundReflectedMixedPair_integrable
    (n : ℝ³) (hn : ‖n‖ = 1)
    (τ : ℝ³ → ℝ) (hτ : MemLp τ 1 volume) :
    Integrable (fun t : ℝ³ × ℝ³ =>
      τ t.1 * (‖t.1 - normalReflection n t.2‖⁻¹ *
        halfSpaceModeRealDensity n t.2))
      ((volume : Measure ℝ³).prod volume) := by
  have hi : Integrable (fun t : ℝ³ × ℝ³ =>
      τ t.1 * (‖t.1 - t.2‖⁻¹ * halfSpaceModeRealDensity n t.2))
      ((volume : Measure ℝ³).prod volume) :=
    integrable_real_coulombPairing hτ
      (halfSpaceModeRealDensity_memLp_one n)
      (halfSpaceModeRealDensity_memLp_three n)
  have hm := ((MeasurePreserving.id
    (volume : Measure ℝ³)).prod
      (measurePreserving_halfSpaceReflection n 0)).integrable_comp_of_integrable hi
  apply hm.neg.congr
  filter_upwards [] with t
  have hs (y : ℝ³) :
      halfSpaceReflection n 0 y = normalReflection n y := by
    rw [halfSpaceReflection_apply]
    simp only [zero_smul, sub_zero, add_zero]
  change -(τ t.1 * (‖t.1 - halfSpaceReflection n 0 t.2‖⁻¹ *
    halfSpaceModeRealDensity n (halfSpaceReflection n 0 t.2))) = _
  rw [hs, halfSpaceModeRealDensity_odd n hn]
  ring

private theorem groundMixedKernelPair_integrable
    (n : ℝ³) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    Integrable (fun t : ℝ³ × ℝ³ =>
      halfSpaceModeKernel n t.1 t.2 *
        halfSpaceGroundSquareFunction n φ t.1 *
          (halfSpaceModeRepresentative n t.2).re)
      ((volume : Measure ℝ³).prod volume) := by
  let τ := groundTrialDensity n φ
  let ρ := halfSpaceModeRealDensity n
  have hτ : MemLp τ 1 volume := groundTrialDensity_memLp_one n φ
  have hdirect : Integrable (fun t : ℝ³ × ℝ³ =>
      τ t.1 * (‖t.1 - t.2‖⁻¹ * ρ t.2))
      ((volume : Measure ℝ³).prod volume) :=
    integrable_real_coulombPairing hτ
      (halfSpaceModeRealDensity_memLp_one n)
      (halfSpaceModeRealDensity_memLp_three n)
  have hreflected : Integrable (fun t : ℝ³ ×
      ℝ³ =>
      τ t.1 * (‖t.1 - normalReflection n t.2‖⁻¹ * ρ t.2))
      ((volume : Measure ℝ³).prod volume) :=
    groundReflectedMixedPair_integrable n hn τ hτ
  apply ((hdirect.sub hreflected).const_mul 2).congr
  filter_upwards [] with t
  dsimp only [Pi.sub_apply, τ, ρ, groundTrialDensity,
    halfSpaceModeRealDensity, halfSpaceModeKernel]
  rw [unitChoquardRepresentative_radial_profile,
    unitChoquardRepresentative_radial_profile]
  simp only [Complex.ofReal_re]
  ring

theorem halfSpaceGround_source_pair_integrable
    (n : ℝ³) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    IntegrableOn (fun t : ℝ³ × ℝ³ =>
      halfSpaceModeKernel n t.1 t.2 *
        halfSpaceGroundSquareFunction n φ t.1 *
          (halfSpaceModeRepresentative n t.2).re)
      (positiveNormalHalfSpace n ×ˢ positiveNormalHalfSpace n)
      ((volume : Measure ℝ³).prod volume) :=
  (groundMixedKernelPair_integrable n hn φ).integrableOn

end StrongCoupling.Pekar

end

section

open MeasureTheory
namespace StrongCoupling.Pekar

theorem halfSpaceGround_source_pair_symmetric
    (n : ℝ³) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    (∫ x in positiveNormalHalfSpace n,
      ∫ y in positiveNormalHalfSpace n,
        halfSpaceModeKernel n x y *
          halfSpaceGroundSquareFunction n φ x *
            (halfSpaceModeRepresentative n y).re) =
      ∫ x in positiveNormalHalfSpace n,
        ∫ y in positiveNormalHalfSpace n,
          halfSpaceModeKernel n x y *
            (halfSpaceModeRepresentative n x).re *
              halfSpaceGroundSquareFunction n φ y := by
  let H := positiveNormalHalfSpace n
  let ν : Measure ℝ³ := volume.restrict H
  let F : ℝ³ × ℝ³ → ℝ :=
    fun t => halfSpaceModeKernel n t.1 t.2 *
      halfSpaceGroundSquareFunction n φ t.1 *
        (halfSpaceModeRepresentative n t.2).re
  have hi : Integrable F (ν.prod ν) := by
    rw [show ν.prod ν =
      ((volume : Measure ℝ³).prod volume).restrict (H ×ˢ H)
      from Measure.prod_restrict H H]
    exact halfSpaceGround_source_pair_integrable n hn φ
  change (∫ x, ∫ y, F (x, y) ∂ν ∂ν) =
    ∫ x, ∫ y,
      halfSpaceModeKernel n x y *
        (halfSpaceModeRepresentative n x).re *
          halfSpaceGroundSquareFunction n φ y ∂ν ∂ν
  calc
    _ = ∫ y, ∫ x, F (x, y) ∂ν ∂ν := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with x
      apply integral_congr_ae
      filter_upwards [] with y
      dsimp only [F]
      rw [halfSpaceModeKernel_symmetric n y x]
      ring

end StrongCoupling.Pekar

end

section

open MeasureTheory
namespace StrongCoupling.Pekar

theorem halfSpaceGround_compact_nonlocal_integrable
    (n : ℝ³) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    IntegrableOn (fun t : ℝ³ × ℝ³ =>
      halfSpaceModeKernel n t.1 t.2 *
        (φ.val.val t.1).re * (φ.val.val t.2).re)
      (positiveNormalHalfSpace n ×ˢ positiveNormalHalfSpace n)
      ((volume : Measure ℝ³).prod volume) := by
  let ρ := oddTestDensity n φ
  have hi : IntegrableOn (quadrantIntegrand n 0 ρ)
      (positiveNormalHalfSpace n ×ˢ positiveNormalHalfSpace n)
      ((volume : Measure ℝ³).prod volume) :=
    (integrable_quadrantIntegrand n 0
      (oddTestDensity_memLp_one n φ)
      (oddTestDensity_memLp_three n φ)).integrableOn
  apply hi.congr
  filter_upwards [ae_restrict_mem
    ((isOpen_affinePositiveHalfSpace n 0).measurableSet.prod
      (isOpen_affinePositiveHalfSpace n 0).measurableSet)] with t ht
  have hoddx := oddTestDensity_odd n hn φ t.1
  have hoddy := oddTestDensity_odd n hn φ t.2
  have hfx := oddRealTest_eq_inside n hn φ ht.1
  have hfy := oddRealTest_eq_inside n hn φ ht.2
  have hs (y : ℝ³) :
      halfSpaceReflection n 0 y = normalReflection n y := by
    rw [halfSpaceReflection_apply]
    simp only [zero_smul, sub_zero, add_zero]
  dsimp only [quadrantIntegrand, ρ]
  rw [hoddx, hoddy, hs]
  dsimp only [oddTestDensity, halfSpaceModeKernel]
  rw [hfx, hfy,
    unitChoquardRepresentative_radial_profile,
    unitChoquardRepresentative_radial_profile]
  simp only [Complex.ofReal_re]
  ring

end StrongCoupling.Pekar

end

section

open MeasureTheory
namespace StrongCoupling.Pekar

private lemma square_eq_mode_mul_ratio_sq
    (n : ℝ³) (φ : HalfSpaceCompactTest n)
    (x : ℝ³) (hx : x ∈ positiveNormalHalfSpace n) :
    halfSpaceGroundSquareFunction n φ x =
      (halfSpaceModeRepresentative n x).re *
        halfSpaceGroundRatioFunction n φ x ^ 2 := by
  have hp : (halfSpaceModeRepresentative n x).re ≠ 0 :=
    (halfSpaceModeRepresentative_pos n hx).ne'
  simp only [halfSpaceGroundSquareFunction,
    halfSpaceGroundRatioFunction, ite_eq_left hx]
  field_simp [hp]

theorem halfSpaceGround_compact_pair_identity
    (n : ℝ³) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    (∫ x in positiveNormalHalfSpace n,
      ∫ y in positiveNormalHalfSpace n,
        halfSpaceModeKernel n x y *
          halfSpaceGroundSquareFunction n φ x *
            (halfSpaceModeRepresentative n y).re) -
      (∫ x in positiveNormalHalfSpace n,
        ∫ y in positiveNormalHalfSpace n,
          halfSpaceModeKernel n x y *
            (φ.val.val x).re * (φ.val.val y).re) =
      (1 / 2 : ℝ) *
        ∫ x in positiveNormalHalfSpace n,
          ∫ y in positiveNormalHalfSpace n,
            halfSpaceModeKernel n x y *
              (halfSpaceModeRepresentative n x).re *
              (halfSpaceModeRepresentative n y).re *
              (halfSpaceGroundRatioFunction n φ x -
                halfSpaceGroundRatioFunction n φ y) ^ 2 := by
  let H := positiveNormalHalfSpace n
  let ν : Measure ℝ³ := volume.restrict H
  let p : ℝ³ → ℝ := fun x =>
    (halfSpaceModeRepresentative n x).re
  let f : ℝ³ → ℝ := fun x => (φ.val.val x).re
  let q := halfSpaceGroundSquareFunction n φ
  let z := halfSpaceGroundRatioFunction n φ
  let A : ℝ³ × ℝ³ → ℝ :=
    fun t => halfSpaceModeKernel n t.1 t.2 * q t.1 * p t.2
  let B : ℝ³ × ℝ³ → ℝ :=
    fun t => halfSpaceModeKernel n t.1 t.2 * p t.1 * q t.2
  let C : ℝ³ × ℝ³ → ℝ :=
    fun t => halfSpaceModeKernel n t.1 t.2 * f t.1 * f t.2
  let D : ℝ³ × ℝ³ → ℝ :=
    fun t => (1 / 2 : ℝ) * halfSpaceModeKernel n t.1 t.2 *
      p t.1 * p t.2 * (z t.1 - z t.2) ^ 2
  have hiA : Integrable A (ν.prod ν) := by
    rw [show ν.prod ν =
      ((volume : Measure ℝ³).prod volume).restrict (H ×ˢ H)
      from Measure.prod_restrict H H]
    exact halfSpaceGround_source_pair_integrable n hn φ
  have hiB : Integrable B (ν.prod ν) := by
    apply hiA.swap.congr
    filter_upwards [] with t
    dsimp only [Function.comp_apply, Prod.swap, A, B]
    rw [halfSpaceModeKernel_symmetric n t.2 t.1]
    ring
  have hiC : Integrable C (ν.prod ν) := by
    rw [show ν.prod ν =
      ((volume : Measure ℝ³).prod volume).restrict (H ×ˢ H)
      from Measure.prod_restrict H H]
    exact halfSpaceGround_compact_nonlocal_integrable n hn φ
  have hDpoint (t : ℝ³ × ℝ³)
      (ht : t ∈ H ×ˢ H) :
      D t = (1 / 2 : ℝ) * (A t + B t) - C t := by
    have hqx := square_eq_mode_mul_ratio_sq n φ t.1 ht.1
    have hqy := square_eq_mode_mul_ratio_sq n φ t.2 ht.2
    have hfx := halfSpaceGroundRatio_mul_mode n φ t.1 ht.1
    have hfy := halfSpaceGroundRatio_mul_mode n φ t.2 ht.2
    dsimp only [D, A, B, C, p, q, f, z]
    rw [hqx, hqy, ← hfx, ← hfy]
    ring
  have hiD : Integrable D (ν.prod ν) := by
    apply (((hiA.add hiB).const_mul (1 / 2 : ℝ)).sub hiC).congr
    rw [show ν.prod ν =
      ((volume : Measure ℝ³).prod volume).restrict (H ×ˢ H)
      from Measure.prod_restrict H H]
    filter_upwards [ae_restrict_mem
      ((isOpen_affinePositiveHalfSpace n 0).measurableSet.prod
        (isOpen_affinePositiveHalfSpace n 0).measurableSet)] with t ht
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    exact (hDpoint t ht).symm
  have hAB : (∫ t, A t ∂(ν.prod ν)) = ∫ t, B t ∂(ν.prod ν) := by
    rw [integral_prod _ hiA, integral_prod _ hiB]
    exact halfSpaceGround_source_pair_symmetric n hn φ
  have hD : (∫ t, D t ∂(ν.prod ν)) =
      (∫ t, A t ∂(ν.prod ν)) - (∫ t, C t ∂(ν.prod ν)) := by
    have he : D =ᵐ[ν.prod ν] fun t => (1 / 2 : ℝ) * (A t + B t) - C t := by
      rw [show ν.prod ν =
        ((volume : Measure ℝ³).prod volume).restrict (H ×ˢ H)
        from Measure.prod_restrict H H]
      filter_upwards [ae_restrict_mem
        ((isOpen_affinePositiveHalfSpace n 0).measurableSet.prod
          (isOpen_affinePositiveHalfSpace n 0).measurableSet)] with t ht
      exact hDpoint t ht
    rw [integral_congr_ae he]
    change (∫ t, (1 / 2 : ℝ) * (A + B) t - C t ∂(ν.prod ν)) = _
    rw [integral_sub ((hiA.add hiB).const_mul _) hiC,
      integral_const_mul]
    simp only [Pi.add_apply]
    rw [integral_add hiA hiB, ← hAB]
    ring
  rw [integral_prod _ hiA, integral_prod _ hiC, integral_prod _ hiD] at hD
  dsimp only [A, C, D, p, f, q, z] at hD
  have hfactor :
      (∫ x, ∫ y,
        (1 / 2 : ℝ) * halfSpaceModeKernel n x y *
          (halfSpaceModeRepresentative n x).re *
          (halfSpaceModeRepresentative n y).re *
          (halfSpaceGroundRatioFunction n φ x -
            halfSpaceGroundRatioFunction n φ y) ^ 2 ∂ν ∂ν) =
        (1 / 2 : ℝ) * ∫ x, ∫ y,
          halfSpaceModeKernel n x y *
            (halfSpaceModeRepresentative n x).re *
            (halfSpaceModeRepresentative n y).re *
            (halfSpaceGroundRatioFunction n φ x -
              halfSpaceGroundRatioFunction n φ y) ^ 2 ∂ν ∂ν := by
    calc
      _ = ∫ x, ∫ y,
          (1 / 2 : ℝ) * (halfSpaceModeKernel n x y *
            (halfSpaceModeRepresentative n x).re *
            (halfSpaceModeRepresentative n y).re *
            (halfSpaceGroundRatioFunction n φ x -
              halfSpaceGroundRatioFunction n φ y) ^ 2) ∂ν ∂ν := by
          apply integral_congr_ae
          filter_upwards [] with x
          apply integral_congr_ae
          filter_upwards [] with y
          ring
      _ = _ := by simp only [integral_const_mul]
  rw [hfactor] at hD
  linarith

end StrongCoupling.Pekar

end

section

open MeasureTheory
namespace StrongCoupling.Pekar

private lemma halfSpaceL2_real_norm_sq
    (n : ℝ³) (u : L²₃)
    (f : ℝ³ → ℝ)
    (hu : u =ᵐ[volume] (fun x => (f x : ℂ))) :
    ‖halfSpaceL2Restriction n u‖ ^ 2 =
      ∫ x in positiveNormalHalfSpace n, f x ^ 2 := by
  rw [halfSpaceL2Restriction_norm_sq]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (s := positiveNormalHalfSpace n) hu] with x hx
  rw [hx]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem oddRealTestExtension_halfSpace_norm_integrals
    (n : ℝ³) (φ : HalfSpaceCompactTest n) :
    let g := RealWeakSpace.toComplex (oddRealTestExtension n φ)
    ‖halfSpaceL2Restriction n (g.val (MultiIndex.zero 1))‖ ^ 2 =
      (∫ x in positiveNormalHalfSpace n,
        oddRealTest n φ x ^ 2) ∧
    (∀ j : Fin 3,
      ‖halfSpaceL2Restriction n (g.val (firstIndex j))‖ ^ 2 =
        ∫ x in positiveNormalHalfSpace n,
          (fderiv ℝ (oddRealTest n φ) x (axis j)) ^ 2) := by
  dsimp only
  constructor
  · exact halfSpaceL2_real_norm_sq n _ _
      (oddRealTestExtension_zeroth_ae n φ)
  · intro j
    exact halfSpaceL2_real_norm_sq n _ _
      (oddRealTestExtension_first_ae n φ j)

end StrongCoupling.Pekar

end
