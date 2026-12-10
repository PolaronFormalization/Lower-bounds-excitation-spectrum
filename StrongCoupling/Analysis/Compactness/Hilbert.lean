module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.Order.LiminfLimsup

/-!
# Weak sequential compactness in a Hilbert space

A bounded sequence lies in a separable closed subspace. Weak compactness there and
orthogonal projection give a subsequence weakly convergent against every vector of the
ambient Hilbert space. The norm is lower semicontinuous along this subsequence.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace

namespace InnerProductSpace

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H]

/-- Weak convergence gives lower semicontinuity of the norm for a bounded
sequence. The bound makes the real-valued `liminf` well-defined. -/
theorem norm_le_liminf_of_weak {u : ℕ → H} {x : H} {C : ℝ}
    (hC : ∀ n, ‖u n‖ ≤ C)
    (hweak : ∀ y, Tendsto (fun n => ⟪u n, y⟫_𝕜) atTop (𝓝 ⟪x, y⟫_𝕜)) :
    ‖x‖ ≤ liminf (fun n => ‖u n‖) atTop := by
  have hcob : atTop.IsCoboundedUnder (· ≥ ·) (fun n => ‖u n‖) :=
    isCoboundedUnder_ge_of_le atTop hC
  have hbounded : atTop.IsBoundedUnder (· ≥ ·) (fun n => ‖u n‖) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall (fun n : ℕ => norm_nonneg (u n)))
  by_cases hx : x = 0
  · rw [hx, norm_zero]
    exact le_liminf_of_le hcob (Eventually.of_forall (fun n => norm_nonneg (u n)))
  · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hlim : Tendsto (fun n => RCLike.re ⟪u n, x⟫_𝕜 / ‖x‖) atTop (𝓝 ‖x‖) := by
      have h := ((RCLike.continuous_re.tendsto _).comp (hweak x)).div_const ‖x‖
      simpa only [Function.comp_apply, inner_self_eq_norm_sq, sq,
        mul_div_cancel_right₀ _ hxn.ne'] using h
    have hle : ∀ n, RCLike.re ⟪u n, x⟫_𝕜 / ‖x‖ ≤ ‖u n‖ := by
      intro n
      apply (div_le_iff₀ hxn).mpr
      exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    apply (le_liminf_iff hcob hbounded).mpr
    intro b hb
    filter_upwards [(tendsto_order.mp hlim).1 b hb] with n hn
    exact hn.trans_le (hle n)

variable [CompleteSpace H]

/-- The separable case follows from sequential Banach--Alaoglu and Riesz
representation, preserving the first-slot conjugate-linear convention. -/
theorem exists_weak_subsequence_of_bounded_of_separable [TopologicalSpace.SeparableSpace H]
    (u : ℕ → H) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ x : H, ‖x‖ ≤ C ∧
      ∀ y : H, Tendsto (fun n => ⟪u (σ n), y⟫_𝕜) atTop (𝓝 ⟪x, y⟫_𝕜) := by
  let z : ℕ → WeakDual 𝕜 H := fun n =>
    StrongDual.toWeakDual ((InnerProductSpace.toDual 𝕜 H) (u n))
  have hz : ∀ n, z n ∈ WeakDual.toStrongDual ⁻¹'
      Metric.closedBall (0 : StrongDual 𝕜 H) C := by
    intro n
    simpa [z, Metric.mem_closedBall, dist_eq_norm] using hC n
  obtain ⟨l, hl, σ, hσ, hlim⟩ :=
    (WeakDual.isSeqCompact_closedBall 𝕜 H (0 : StrongDual 𝕜 H) C) hz
  let x : H := (InnerProductSpace.toDual 𝕜 H).symm (WeakDual.toStrongDual l)
  refine ⟨σ, hσ, x, ?_, ?_⟩
  · have hn : ‖WeakDual.toStrongDual l‖ ≤ C := by simpa using hl
    simpa [x] using hn
  · intro y
    have h := ((WeakDual.eval_continuous y).tendsto l).comp hlim
    change Tendsto (fun n => ⟪u (σ n), y⟫_𝕜) atTop (𝓝 (l y)) at h
    simpa only [x, toDual_symm_apply, WeakDual.toStrongDual_apply] using h

/-- Every bounded sequence in a complete real or complex Hilbert space has
a weakly convergent strictly increasing subsequence. Its limit satisfies
the uniform bound and the sharp lower-semicontinuity inequality. -/
theorem exists_weak_subsequence_of_bounded
    (u : ℕ → H) {C : ℝ} (hC : ∀ n, ‖u n‖ ≤ C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ x : H, ‖x‖ ≤ C ∧
      (∀ y : H, Tendsto (fun n => ⟪u (σ n), y⟫_𝕜) atTop (𝓝 ⟪x, y⟫_𝕜)) ∧
      ‖x‖ ≤ liminf (fun n => ‖u (σ n)‖) atTop := by
  let M := (Submodule.span 𝕜 (Set.range u)).topologicalClosure
  have hsep : TopologicalSpace.IsSeparable (M : Set H) := by
    simpa only [M, Submodule.topologicalClosure_coe] using
      ((Set.countable_range u).isSeparable.span (R := 𝕜)).closure
  let : TopologicalSpace.SeparableSpace M := hsep.separableSpace
  let v : ℕ → M := fun n => ⟨u n,
    (Submodule.le_topologicalClosure _) (Submodule.subset_span (Set.mem_range_self n))⟩
  obtain ⟨σ, hσ, x, hx, hweak⟩ :=
    exists_weak_subsequence_of_bounded_of_separable (𝕜 := 𝕜) v hC
  have hweak' : ∀ y : H,
      Tendsto (fun n => ⟪u (σ n), y⟫_𝕜) atTop (𝓝 ⟪(x : H), y⟫_𝕜) := by
    intro y
    simpa only [v, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] using
      hweak (M.orthogonalProjectionOnto y)
  exact ⟨σ, hσ, (x : H), hx, hweak',
    norm_le_liminf_of_weak (fun n => hC (σ n)) hweak'⟩

end InnerProductSpace
