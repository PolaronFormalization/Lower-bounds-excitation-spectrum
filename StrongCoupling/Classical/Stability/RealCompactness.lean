module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Compactness
public import StrongCoupling.Analysis.Compactness.Local
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Modulus
public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Classical.Functional.FieldEnergy

/-!
# Local compactness of real tangent vectors
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz StrongCoupling.Pekar StrongCoupling.Analysis.Compactness

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace StrongCoupling.Pekar

local instance instRealCompactnessRealInnerProductSpace : InnerProductSpace ℝ (WeakSpace 1) :=
  InnerProductSpace.complexToReal

private def realTangentInclusion : RealWeakSpace 1 →L[ℝ] WeakSpace 1 :=
  LinearMap.mkContinuous
    { toFun := RealWeakSpace.toComplex
      map_add' _ _ := Subtype.ext rfl
      map_smul' _ _ := Subtype.ext rfl } 1 (by
        intro x
        change ‖x‖ ≤ 1 * ‖x‖
        rw [one_mul])

private lemma real_inner_eq_re (x y : WeakSpace 1) :
    ⟪x,y⟫_ℝ = (⟪x,y⟫_ℂ).re := by
  have hr := norm_add_sq_real x y
  have hc := norm_add_sq (𝕜 := ℂ) x y
  change ‖x+y‖^2 = ‖x‖^2 + 2 * (⟪x,y⟫_ℂ).re + ‖y‖^2 at hc
  linarith

private lemma complex_inner_from_real (x y : WeakSpace 1) :
    ⟪x,y⟫_ℂ = (⟪x,y⟫_ℝ : ℂ) - Complex.I * (⟪x,Complex.I • y⟫_ℝ : ℂ) := by
  have hi : (⟪x,Complex.I • y⟫_ℂ).re = -(⟪x,y⟫_ℂ).im := by
    calc
      _ = (Complex.I * ⟪x,y⟫_ℂ).re := by
        apply congrArg Complex.re
        with_unfolding_all exact (inner_smul_right (𝕜 := ℂ) x y Complex.I)
      _ = _ := by simp
  rw [real_inner_eq_re,real_inner_eq_re,hi]
  apply Complex.ext <;> simp

/-- Weak convergence of real H¹ tangents passes to the complex H¹
carrier without changing their real limit. -/
theorem realTangent_toComplex_weak
    (v : ℕ → RealWeakSpace 1) (g : RealWeakSpace 1)
    (hw : ∀ y : RealWeakSpace 1,
      Tendsto (fun n => ⟪v n,y⟫_ℝ) atTop (𝓝 ⟪g,y⟫_ℝ)) :
    ∀ y : WeakSpace 1,
      Tendsto (fun n => ⟪RealWeakSpace.toComplex (v n),y⟫_ℂ) atTop
        (𝓝 ⟪RealWeakSpace.toComplex g,y⟫_ℂ) := by
  intro y
  have hr := realTangentInclusion.tendsto_inner_map_of_weak hw y
  have hi := realTangentInclusion.tendsto_inner_map_of_weak hw (Complex.I • y)
  have hr' := Complex.continuous_ofReal.continuousAt.tendsto.comp hr
  have hi' := Complex.continuous_ofReal.continuousAt.tendsto.comp hi
  have hh := hr'.sub (hi'.const_mul Complex.I)
  simp only [Function.comp_apply, ← complex_inner_from_real] at hh
  with_unfolding_all exact hh

/-- The real weak subsequence and its local L² convergence share the
same real H¹ limit. This is the subsequence used in tangent coercivity. -/
theorem realTangent_exists_weak_local_subsequence
    (v : ℕ → RealWeakSpace 1) {B : ℝ} (hb : ∀ n, ‖v n‖ ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g : RealWeakSpace 1, ‖g‖ ≤ B ∧
      (∀ y : WeakSpace 1,
        Tendsto (fun n => ⟪RealWeakSpace.toComplex (v (σ n)),y⟫_ℂ) atTop
          (𝓝 ⟪RealWeakSpace.toComplex g,y⟫_ℂ)) ∧
      (∀ β : MultiIndex 1, ∀ y : L²₃,
        Tendsto (fun n => ⟪(v (σ n)).val β,y⟫_ℂ) atTop (𝓝 ⟪g.val β,y⟫_ℂ)) ∧
      (∀ s : Set ℝ³, Bornology.IsBounded s →
        Tendsto (fun n => LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 s
          ((v (σ n)).val (MultiIndex.zero 1))) atTop
          (𝓝 (LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 s
            (g.val (MultiIndex.zero 1))))) := by
  obtain ⟨σ,hσ,g,hg,hw,_⟩ := RealWeakSpace.exists_weak_subsequence 1 v hb
  have hc := realTangent_toComplex_weak (fun n => v (σ n)) g hw
  refine ⟨σ,hσ,g,hg,hc,?_,?_⟩
  · intro β y
    exact (coordinate 1 β).tendsto_inner_map_of_weak hc y
  · intro s hs
    apply tendsto_restriction_of_tendsto_cubeRestriction ?_ hs
    intro a b hab
    exact tendsto_cubeRestriction_of_weak
      (fun n => RealWeakSpace.toComplex (v (σ n)))
      (RealWeakSpace.toComplex g) (fun n => hb (σ n)) hc a b hab

end StrongCoupling.Pekar

end
