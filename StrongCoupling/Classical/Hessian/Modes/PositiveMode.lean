module

public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Hessian.Modes.Equation
public import StrongCoupling.Classical.Hessian.Modes.Kernel

/-!
# The positive half-space mode

Test the linearized equation inside the half-space. The smooth odd mode is
strictly positive there and belongs to the zero-boundary form domain.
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

private lemma halfSpaceMode_kernel_integral
    (n : ℝ³) (x : ℝ³) :
    (∫ y in positiveNormalHalfSpace n,
      halfSpaceModeKernel n x y *
        (halfSpaceModeRepresentative n y).re) =
      2 * unitChoquardRadialProfile ‖x‖ *
        ∫ y in positiveNormalHalfSpace n,
          (‖x - y‖⁻¹ - ‖x - normalReflection n y‖⁻¹) *
            halfSpaceModeRealDensity n y := by
  calc
    (∫ y in positiveNormalHalfSpace n,
      halfSpaceModeKernel n x y *
        (halfSpaceModeRepresentative n y).re) =
      ∫ y in positiveNormalHalfSpace n,
        (2 * unitChoquardRadialProfile ‖x‖) *
          ((‖x - y‖⁻¹ - ‖x - normalReflection n y‖⁻¹) *
            halfSpaceModeRealDensity n y) := by
        apply setIntegral_congr_fun (isOpen_affinePositiveHalfSpace n 0).measurableSet
        intro y _
        unfold halfSpaceModeKernel halfSpaceModeRealDensity
        dsimp only
        rw [unitChoquardRepresentative_radial_profile, Complex.ofReal_re]
        ring
    _ = _ := by rw [integral_const_mul]

/-- The exact equation with the reflected Coulomb kernel. -/
theorem halfSpaceMode_halfSpace_equation
    (n : ℝ³) (hn : ‖n‖ = 1)
    (x : ℝ³) (_hx : x ∈ positiveNormalHalfSpace n) :
    -spatialClassicalLaplacian (halfSpaceModeRepresentative n) x +
        ((1 : ℂ) - unitChoquardPotential x) *
          halfSpaceModeRepresentative n x -
        ((∫ y in positiveNormalHalfSpace n,
          halfSpaceModeKernel n x y *
            (halfSpaceModeRepresentative n y).re : ℝ) : ℂ) = 0 := by
  have he := halfSpaceMode_classical_equation n x
  rw [halfSpaceMode_coulomb_halfSpace n hn x,
    unitChoquardRepresentative_radial_profile] at he
  have hK := halfSpaceMode_kernel_integral n x
  have hKC := congrArg (fun t : ℝ => (t : ℂ)) hK
  push_cast at hKC
  linear_combination he - hKC

end StrongCoupling.Pekar

end

section

open MeasureTheory Set
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

private lemma halfSpaceMode_half_source_eq
    (n : ℝ³) (hn : ‖n‖ = 1)
    (x : ℝ³) (hx : x ∈ positiveNormalHalfSpace n) :
    unitChoquardPotential x * halfSpaceModeRepresentative n x +
        (2 : ℂ) * (unitLinearizedCoulomb (halfSpaceModeSobolev n) x *
          unitChoquardRepresentative x) =
      unitChoquardPotential x * halfSpaceModeRepresentative n x +
        ((∫ y in positiveNormalHalfSpace n,
          halfSpaceModeKernel n x y *
            (halfSpaceModeRepresentative n y).re : ℝ) : ℂ) := by
  have hc := halfSpaceMode_classical_equation n x
  have hh := halfSpaceMode_halfSpace_equation n hn x hx
  linear_combination hh - hc

/-- The distributional equation for the linearized operator against tests supported
inside the open half-space. -/
theorem halfSpaceMode_halfSpace_weak_equation
    (n : ℝ³) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    ⟪ellipticTestOperator 1 (ofTest 2 φ.val),
      (halfSpaceModeSobolev n).val (MultiIndex.zero 1)⟫_ℂ =
      ∫ x in positiveNormalHalfSpace n, star (φ.val.val x) *
        (unitChoquardPotential x * halfSpaceModeRepresentative n x +
          ((∫ y in positiveNormalHalfSpace n,
            halfSpaceModeKernel n x y *
              (halfSpaceModeRepresentative n y).re : ℝ) : ℂ)) := by
  let h := halfSpaceModeSobolev n
  let F : ℝ³ → ℂ := fun x =>
    unitChoquardPotential x * halfSpaceModeRepresentative n x +
      ((∫ y in positiveNormalHalfSpace n,
        halfSpaceModeKernel n x y *
          (halfSpaceModeRepresentative n y).re : ℝ) : ℂ)
  have hw := halfSpaceMode_normal_weak_equation n φ.val
  have hrev : ⟪ellipticTestOperator 1 (ofTest 2 φ.val),
      h.val (MultiIndex.zero 1)⟫_ℂ =
      ⟪Test.toLp 2 φ.val, unitLinearizedSource h⟫_ℂ := by
    calc
      _ = star ⟪h.val (MultiIndex.zero 1),
          ellipticTestOperator 1 (ofTest 2 φ.val)⟫_ℂ :=
        (inner_conj_symm _ _).symm
      _ = star ⟪unitLinearizedSource h,
          Test.toLp 2 φ.val⟫_ℂ := congrArg star hw
      _ = _ := inner_conj_symm _ _
  rw [hrev, L2.inner_def]
  simp only [RCLike.inner_apply']
  rw [← integral_indicator (isOpen_affinePositiveHalfSpace n 0).measurableSet]
  apply integral_congr_ae
  filter_upwards [Test.toLp_ae 2 φ.val,
    unitLinearizedSource_ae h,
    halfSpaceModeSobolev_zeroth_ae n] with x hφ hs hp
  by_cases hx : x ∈ positiveNormalHalfSpace n
  · rw [Set.indicator_of_mem hx, hφ, hs, hp]
    change star (φ.val.val x) *
      (unitChoquardPotential x * halfSpaceModeRepresentative n x +
        (2 : ℂ) * (unitLinearizedCoulomb h x *
          unitChoquardRepresentative x)) = star (φ.val.val x) * F x
    rw [halfSpaceMode_half_source_eq n hn x hx]
  · have hz : φ.val.val x = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hsup
      exact hx (φ.property hsup)
    rw [Set.indicator_of_notMem hx, hφ, hz]
    simp

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace StrongCoupling.Pekar

/-- The translation mode `p = −∂ₙQ` is odd, positive on its half-space, smooth and in
H¹₀ there. It solves the reflected linearized equation against every interior test. -/
theorem halfSpaceMode_properties
    (n : ℝ³) (hn : ‖n‖ = 1) :
    (∀ x : ℝ³,
      halfSpaceModeRepresentative n (normalReflection n x) =
        -halfSpaceModeRepresentative n x) ∧
    (∀ x ∈ positiveNormalHalfSpace n,
      0 < (halfSpaceModeRepresentative n x).re ∧
        halfSpaceModeRepresentative n x ≠ 0) ∧
    ContDiff ℝ ∞ (halfSpaceModeRepresentative n) ∧
    halfSpaceSobolevRestriction n (halfSpaceModeSobolev n) ∈
      halfSpaceZeroBoundaryGraph n ∧
    (∀ φ : HalfSpaceCompactTest n,
      ⟪ellipticTestOperator 1 (ofTest 2 φ.val),
        (halfSpaceModeSobolev n).val (MultiIndex.zero 1)⟫_ℂ =
        ∫ x in positiveNormalHalfSpace n, star (φ.val.val x) *
          (unitChoquardPotential x * halfSpaceModeRepresentative n x +
            ((∫ y in positiveNormalHalfSpace n,
              halfSpaceModeKernel n x y *
                (halfSpaceModeRepresentative n y).re : ℝ) : ℂ))) := by
  refine ⟨halfSpaceModeRepresentative_odd n hn, ?_,
    halfSpaceModeRepresentative_contDiff n,
    halfSpaceModeSobolev_mem_zeroBoundary n hn,
    halfSpaceMode_halfSpace_weak_equation n hn⟩
  intro x hx
  have hp := halfSpaceModeRepresentative_pos n hx
  exact ⟨hp, fun h => by have := congrArg Complex.re h; simp at this; linarith⟩

end StrongCoupling.Pekar

end
