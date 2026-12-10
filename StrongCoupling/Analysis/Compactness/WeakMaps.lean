module

public import StrongCoupling.Analysis.Compactness.Hilbert
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Sequences
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Bounded maps on weakly convergent sequences

The adjoint transports weak convergence. When the image sequence has totally bounded
range, its only possible cluster point is the image of the weak limit, so convergence
holds in norm.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace
namespace ContinuousLinearMap

variable {𝕜 H K : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]

theorem tendsto_inner_map_of_weak (L : H →L[𝕜] K) {u : ℕ → H} {x : H}
    (hweak : ∀ y : H, Tendsto (fun n => ⟪u n, y⟫_𝕜) atTop (𝓝 ⟪x, y⟫_𝕜)) :
    ∀ z : K, Tendsto (fun n => ⟪L (u n), z⟫_𝕜) atTop (𝓝 ⟪L x, z⟫_𝕜) := by
  intro z
  simpa only [L.adjoint_inner_right] using hweak (L.adjoint z)

theorem eq_map_of_weak_and_tendsto (L : H →L[𝕜] K) {u : ℕ → H}
    {x : H} {y : K}
    (hweak : ∀ z : H, Tendsto (fun n => ⟪u n, z⟫_𝕜) atTop (𝓝 ⟪x, z⟫_𝕜))
    (hstrong : Tendsto (fun n => L (u n)) atTop (𝓝 y)) : y = L x := by
  apply ext_inner_right 𝕜
  intro z
  have hs : Tendsto (fun n => ⟪L (u n), z⟫_𝕜) atTop (𝓝 ⟪y, z⟫_𝕜) :=
    hstrong.inner tendsto_const_nhds
  exact tendsto_nhds_unique hs (L.tendsto_inner_map_of_weak hweak z)

theorem tendsto_map_of_weak_of_totallyBounded (L : H →L[𝕜] K) {u : ℕ → H}
    {x : H}
    (hweak : ∀ z : H, Tendsto (fun n => ⟪u n, z⟫_𝕜) atTop (𝓝 ⟪x, z⟫_𝕜))
    (hpre : TotallyBounded (range (fun n => L (u n)))) :
    Tendsto (fun n => L (u n)) atTop (𝓝 (L x)) := by
  have hc : IsCompact (closure (range (fun n => L (u n)))) :=
    isCompact_iff_totallyBounded_isComplete.mpr
      ⟨hpre.closure, isClosed_closure.isComplete⟩
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨y, _, ms, hms, hlim⟩ := hc.tendsto_subseq (fun n =>
    (subset_closure (mem_range_self (ns n)) :
      L (u (ns n)) ∈ closure (range (fun n => L (u n)))))
  have hw : ∀ z : H,
      Tendsto (fun n => ⟪u (ns (ms n)), z⟫_𝕜) atTop (𝓝 ⟪x, z⟫_𝕜) := by
    intro z
    exact ((hweak z).comp hns).comp hms.tendsto_atTop
  have hs : Tendsto (fun n => L (u (ns (ms n)))) atTop (𝓝 y) := hlim
  have hy : y = L x := L.eq_map_of_weak_and_tendsto hw hs
  refine ⟨ms, ?_⟩
  simpa only [hy] using hs

end ContinuousLinearMap
