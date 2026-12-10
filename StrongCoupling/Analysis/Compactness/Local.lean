module

public import StrongCoupling.Analysis.Compactness.TotalBoundedness
public import StrongCoupling.Analysis.Compactness.SobolevWeak
public import StrongCoupling.Analysis.Compactness.WeakMaps
public import StrongCoupling.Analysis.Compactness.Restriction

/-!
# Local Rellich compactness on ℝ³

Every bounded H¹ sequence admits a single subsequence converging weakly in H¹ and
strongly in L² on every bounded set. Weak convergence identifies all restricted limits,
so no second extraction is needed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

open StrongCoupling.Analysis.Compactness

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
namespace StrongCoupling.Analysis.Sobolev

/-- Weak H¹ convergence and boundedness imply strong convergence on each cube. -/
theorem tendsto_cubeRestriction_of_weak
    (u : ℕ → WeakSpace 1) (g : WeakSpace 1) {B : ℝ}
    (hB : ∀ n, ‖u n‖ ≤ B)
    (hweak : ∀ y : WeakSpace 1,
      Tendsto (fun n => ⟪u n, y⟫_ℂ) atTop (𝓝 ⟪g, y⟫_ℂ))
    (a b : ℝ) (hab : a < b) :
    Tendsto (fun n => cubeRestriction a b ((u n).val (MultiIndex.zero 1)))
      atTop (𝓝 (cubeRestriction a b (g.val (MultiIndex.zero 1)))) := by
  have hBpos : 0 ≤ B := (norm_nonneg (u 0)).trans (hB 0)
  let L := (cubeRestriction a b).comp (coordinate 1 (MultiIndex.zero 1))
  have hpre : TotallyBounded (range (fun n => L (u n))) := by
    apply TotallyBounded.subset ?_
      (totallyBounded_cubeRestriction_sobolevBall a b B hab hBpos)
    rintro _ ⟨n, rfl⟩
    refine ⟨u n, ?_, rfl⟩
    simpa only [Metric.mem_closedBall, dist_zero_right] using hB n
  exact L.tendsto_map_of_weak_of_totallyBounded hweak hpre

/-- A single weak H¹ subsequence has componentwise weak convergence and
strong zeroth-coordinate convergence on every cube, retaining its norm bounds. -/
theorem WeakSpace.exists_weak_local_subsequence
    (u : ℕ → WeakSpace 1) {B : ℝ} (hB : ∀ n, ‖u n‖ ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g : WeakSpace 1, ‖g‖ ≤ B ∧
      (∀ y : WeakSpace 1,
        Tendsto (fun n => ⟪u (σ n), y⟫_ℂ) atTop (𝓝 ⟪g, y⟫_ℂ)) ∧
      ‖g‖ ≤ liminf (fun n => ‖u (σ n)‖) atTop ∧
      (∀ β : MultiIndex 1, ∀ v : L²₃,
        Tendsto (fun n => ⟪(u (σ n)).val β, v⟫_ℂ) atTop (𝓝 ⟪g.val β, v⟫_ℂ)) ∧
      (∀ a b : ℝ, a < b →
        Tendsto (fun n => cubeRestriction a b ((u (σ n)).val (MultiIndex.zero 1)))
          atTop (𝓝 (cubeRestriction a b (g.val (MultiIndex.zero 1))))) := by
  obtain ⟨σ, hσ, g, hg, hweak, hliminf⟩ := WeakSpace.exists_weak_subsequence 1 u hB
  refine ⟨σ, hσ, g, hg, hweak, hliminf, ?_, ?_⟩
  · intro β v
    exact (coordinate 1 β).tendsto_inner_map_of_weak hweak v
  · intro a b hab
    exact tendsto_cubeRestriction_of_weak (fun n => u (σ n)) g
      (fun n => hB (σ n)) hweak a b hab

/-- The same weak subsequence converges strongly on every bounded set, with no
boundary regularity or extra measurable-set assumption on that set. -/
theorem WeakSpace.exists_weak_boundedSet_subsequence
    (u : ℕ → WeakSpace 1) {B : ℝ} (hB : ∀ n, ‖u n‖ ≤ B) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g : WeakSpace 1, ‖g‖ ≤ B ∧
      (∀ y : WeakSpace 1,
        Tendsto (fun n => ⟪u (σ n), y⟫_ℂ) atTop (𝓝 ⟪g, y⟫_ℂ)) ∧
      ‖g‖ ≤ liminf (fun n => ‖u (σ n)‖) atTop ∧
      (∀ β : MultiIndex 1, ∀ v : L²₃,
        Tendsto (fun n => ⟪(u (σ n)).val β, v⟫_ℂ) atTop (𝓝 ⟪g.val β, v⟫_ℂ)) ∧
      (∀ s : Set ℝ³, Bornology.IsBounded s →
        Tendsto (fun n => LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 s
          ((u (σ n)).val (MultiIndex.zero 1))) atTop
          (𝓝 (LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 s
            (g.val (MultiIndex.zero 1))))) := by
  obtain ⟨σ, hσ, g, hg, hweak, hliminf, hcoord, hlocal⟩ :=
    WeakSpace.exists_weak_local_subsequence u hB
  refine ⟨σ, hσ, g, hg, hweak, hliminf, hcoord, ?_⟩
  intro s hs
  exact tendsto_restriction_of_tendsto_cubeRestriction hlocal hs

end StrongCoupling.Analysis.Sobolev
