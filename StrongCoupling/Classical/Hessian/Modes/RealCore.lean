module

public import StrongCoupling.Analysis.Sobolev.FirstOrder
public import StrongCoupling.Analysis.Sobolev.OddGraph
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Hessian.Modes.Ratios

/-!
# Real approximation on a half-space

Projection onto real parts preserves compact tests. This yields approximation in
the real zero-boundary space.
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

def halfSpaceRealCoordinateProjection (n : ℝ³) :
    Lp ℂ 2 ((volume : Measure ℝ³).restrict
      (positiveNormalHalfSpace n)) →L[ℝ]
    Lp ℂ 2 ((volume : Measure ℝ³).restrict
      (positiveNormalHalfSpace n)) :=
  (Complex.ofRealCLM.comp Complex.reCLM).compLpL 2
    ((volume : Measure ℝ³).restrict (positiveNormalHalfSpace n))

def halfSpaceRealProjection (n : ℝ³) :
    HalfSpaceSobolevAmbient n →L[ℝ] HalfSpaceSobolevAmbient n :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun β : MultiIndex 1 =>
      (halfSpaceRealCoordinateProjection n).comp
        (PiLp.proj (𝕜 := ℝ) 2
          (fun _ : MultiIndex 1 =>
            Lp ℂ 2 ((volume : Measure ℝ³).restrict
              (positiveNormalHalfSpace n))) β)))

@[simp] theorem halfSpaceRealProjection_apply
    (n : ℝ³) (v : HalfSpaceSobolevAmbient n)
    (β : MultiIndex 1) :
    halfSpaceRealProjection n v β = halfSpaceRealCoordinateProjection n (v β) := rfl

theorem halfSpaceRealProjection_coordinate_ae
    (n : ℝ³) (v : HalfSpaceSobolevAmbient n)
    (β : MultiIndex 1) :
    (halfSpaceRealProjection n v β) =ᵐ[
      (volume : Measure ℝ³).restrict
        (positiveNormalHalfSpace n)]
      (fun x => (((v β x).re : ℝ) : ℂ)) := by
  rw [halfSpaceRealProjection_apply]
  exact (Complex.ofRealCLM.comp Complex.reCLM).coeFn_compLpL (v β)

end StrongCoupling.Pekar

end

section

open MeasureTheory Set
open scoped ContDiff
namespace StrongCoupling.Pekar

def realHalfSpaceTest (n : ℝ³)
    (φ : HalfSpaceCompactTest n) : HalfSpaceCompactTest n :=
  ⟨realHalfSpaceTestFunction n φ, by
    change tsupport (Complex.ofReal ∘ Complex.re ∘ φ.val.val) ⊆
      positiveNormalHalfSpace n
    exact (tsupport_comp_subset (by simp : Complex.ofReal (0 : ℝ) = 0) _).trans
      ((tsupport_comp_subset (by simp : Complex.re (0 : ℂ) = 0) _).trans
        φ.property)⟩

@[simp] theorem realHalfSpaceTest_apply
    (n : ℝ³) (φ : HalfSpaceCompactTest n)
    (x : ℝ³) :
    (realHalfSpaceTest n φ).val.val x =
      ((φ.val.val x).re : ℂ) := rfl

private theorem realCompactTest_coordinate_derivative
    (n : ℝ³) (φ : HalfSpaceCompactTest n)
    (j : Fin 3) (x : ℝ³) :
    (((Test.coordinateDerivative j φ.val).val x).re : ℂ) =
      (Test.coordinateDerivative j
        (realHalfSpaceTest n φ).val).val x := by
  rw [Test.coordinateDerivative_apply,
    Test.coordinateDerivative_apply]
  have hd := Complex.reCLM.hasFDerivAt.comp x
    φ.val.val.differentiableAt.hasFDerivAt
  change HasFDerivAt (fun y : ℝ³ => (φ.val.val y).re)
    (Complex.reCLM.comp (fderiv ℝ φ.val.val x)) x at hd
  have he := congrArg (fun L : ℝ³ →L[ℝ] ℝ =>
    L (axis j)) hd.fderiv
  change fderiv ℝ (fun y => (φ.val.val y).re) x (axis j) =
    (fderiv ℝ φ.val.val x (axis j)).re at he
  rw [show (realHalfSpaceTest n φ).val.val =
      (fun y => ((φ.val.val y).re : ℂ)) from funext fun _ => rfl]
  have hd' := Complex.ofRealCLM.hasFDerivAt.comp x
    (((Complex.reCLM.contDiff.comp (φ.val.val.smooth (⊤ : ℕ∞))).differentiable
      (by simp)) x).hasFDerivAt
  change HasFDerivAt (fun y : ℝ³ => ((φ.val.val y).re : ℂ))
    (Complex.ofRealCLM.comp (fderiv ℝ (fun y => (φ.val.val y).re) x)) x at hd'
  rw [hd'.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  exact congrArg (fun r : ℝ => (r : ℂ)) he.symm

private theorem realCompactTest_derivative_coordinate
    (n : ℝ³) (φ : HalfSpaceCompactTest n)
    (β : MultiIndex 1) (x : ℝ³) :
    (((testDerivative β φ.val).val x).re : ℂ) =
      (testDerivative β (realHalfSpaceTest n φ).val).val x := by
  obtain ⟨o, rfl⟩ := firstOrderIndexMap_surjective β
  cases o with
  | none =>
      simp only [firstOrderIndexMap, testDerivative_zero]
      exact (realHalfSpaceTest_apply n φ x).symm
  | some j =>
      simp only [firstOrderIndexMap]
      simp only [testDerivative_firstIndex]
      exact realCompactTest_coordinate_derivative n φ j x

theorem halfSpaceRealProjection_compactCore
    (n : ℝ³) (φ : HalfSpaceCompactTest n) :
    halfSpaceRealProjection n
      (halfSpaceSobolevRestriction n (ofTest 1 φ.val)) =
      halfSpaceSobolevRestriction n
        (ofTest 1 (realHalfSpaceTest n φ).val) := by
  ext β : 1
  apply Lp.ext
  let ψ := (realHalfSpaceTest n φ).val
  have hp := halfSpaceRealProjection_coordinate_ae n
    (halfSpaceSobolevRestriction n (ofTest 1 φ.val)) β
  have hr₀ := LpToLpRestrictCLM_coeFn ℂ (positiveNormalHalfSpace n)
    ((ofTest 1 φ.val).val β)
  have hr₁ := LpToLpRestrictCLM_coeFn ℂ (positiveNormalHalfSpace n)
    ((ofTest 1 ψ).val β)
  have hd₀ := ae_restrict_of_ae (s := positiveNormalHalfSpace n)
    (Test.toLp_ae 2 (testDerivative β φ.val))
  have hd₁ := ae_restrict_of_ae (s := positiveNormalHalfSpace n)
    (Test.toLp_ae 2 (testDerivative β ψ))
  filter_upwards [hp, hr₀, hr₁, hd₀, hd₁] with x hp hr₀ hr₁ hd₀ hd₁
  change (halfSpaceRealProjection n
    (halfSpaceSobolevRestriction n (ofTest 1 φ.val)) β) x =
      (halfSpaceSobolevRestriction n (ofTest 1 ψ) β) x
  rw [hp, halfSpaceSobolevRestriction_apply,
    halfSpaceSobolevRestriction_apply]
  rw [hr₀, hr₁]
  change (ofTest 1 φ.val).val β x =
    (testDerivative β φ.val).val x at hd₀
  change (ofTest 1 ψ).val β x =
    (testDerivative β ψ).val x at hd₁
  rw [hd₀, hd₁]
  exact realCompactTest_derivative_coordinate n φ β x

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped Topology
namespace StrongCoupling.Pekar

abbrev HalfSpaceRealZeroBoundarySpace (n : ℝ³) :=
  {v : HalfSpaceZeroBoundarySpace n //
    halfSpaceRealProjection n v.val = v.val}

theorem exists_halfSpaceRealCore_approximation
    (n : ℝ³) (v : HalfSpaceRealZeroBoundarySpace n) :
    ∃ φ : ℕ → HalfSpaceCompactTest n,
      (∀ k x, ((φ k).val.val x).im = 0) ∧
      Tendsto (fun k => halfSpaceSobolevRestriction n
        (ofTest 1 (φ k).val)) atTop (𝓝 v.val.val) := by
  obtain ⟨ψ, hψ⟩ := exists_halfSpaceCore_approximation n v.val
  let φ : ℕ → HalfSpaceCompactTest n := fun k =>
    realHalfSpaceTest n (ψ k)
  refine ⟨φ, ?_, ?_⟩
  · intro k x
    rw [show φ k = realHalfSpaceTest n (ψ k) from rfl,
      realHalfSpaceTest_apply]
    simp
  · have hp := ((halfSpaceRealProjection n).continuous.tendsto v.val.val).comp hψ
    have hv : halfSpaceRealProjection n v.val.val = v.val.val := v.property
    have hfun : (halfSpaceRealProjection n ∘
        fun k => halfSpaceSobolevRestriction n
          (ofTest 1 (ψ k).val)) =
        (fun k => halfSpaceSobolevRestriction n
          (ofTest 1 (φ k).val)) := by
      funext k
      exact halfSpaceRealProjection_compactCore n (ψ k)
    rw [hfun, hv] at hp
    exact hp

end StrongCoupling.Pekar

end
