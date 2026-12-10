module

public import MathPhys.Analysis.Operators.NonrealBounds
public import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Surjectivity of nonreal self-adjoint shifts

A closed operator has a complete graph as a subspace of the product
Banach space. The nonreal shift is bounded below on this graph, so its
range is closed. For a self-adjoint operator the orthogonal complement
of that range is the kernel of the conjugate shift, which is zero.
Consequently every nonreal shift is bijective on the exact operator domain.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The shifted action as a bounded map from the actual closed graph carrier. -/
def graphShift (A : H →ₗ.[ℂ] H) (z : ℂ) : A.graph →L[ℂ] H :=
  (ContinuousLinearMap.snd ℂ H H).comp A.graph.subtypeL -
    z • ((ContinuousLinearMap.fst ℂ H H).comp A.graph.subtypeL)

@[simp] theorem graphShift_apply (A : H →ₗ.[ℂ] H) (z : ℂ) (v : A.graph) :
    A.graphShift z v = (v : H × H).2 - z • (v : H × H).1 := rfl

theorem graphShift_bound_below (A : H →ₗ.[ℂ] H) (hs : A.IsFormalAdjoint A)
    (z : ℂ) (hz : z.im ≠ 0) (v : A.graph) :
    ‖v‖ ≤ (1 + (1 + ‖z‖) * |z.im|⁻¹) * ‖A.graphShift z v‖ := by
  obtain ⟨u, hu, ha⟩ := A.mem_graph_iff.mp v.property
  have hI := A.shift_inverse_bound hs z hz u
  rw [shift_apply, hu, ha] at hI
  have hA : ‖(v : H × H).2‖ ≤ ‖A.graphShift z v‖ + ‖z‖ * ‖(v : H × H).1‖ := by
    calc
      _ = ‖A.graphShift z v + z • (v : H × H).1‖ := by rw [graphShift_apply, sub_add_cancel]
      _ ≤ ‖A.graphShift z v‖ + ‖z • (v : H × H).1‖ := norm_add_le _ _
      _ = _ := by rw [norm_smul]
  have hg : ‖v‖ ≤ ‖(v : H × H).1‖ + ‖(v : H × H).2‖ := by
    change max ‖(v : H × H).1‖ ‖(v : H × H).2‖ ≤ _
    exact max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))
  have hm := mul_le_mul_of_nonneg_left hI (show 0 ≤ 1 + ‖z‖ by positivity)
  change (1 + ‖z‖) * ‖(v : H × H).1‖ ≤
    (1 + ‖z‖) * (|z.im|⁻¹ * ‖A.graphShift z v‖) at hm
  nlinarith

theorem graphShift_range (A : H →ₗ.[ℂ] H) (z : ℂ) :
    (A.graphShift z).range = (A.shift z).toFun.range := by
  ext y
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨u, hu, ha⟩ := A.mem_graph_iff.mp v.property
    refine ⟨u, ?_⟩
    change A u - z • (u : H) = (v : H × H).2 - z • (v : H × H).1
    rw [hu, ha]
  · rintro ⟨u, rfl⟩
    exact ⟨⟨((u : H), A u), A.mem_graph u⟩, rfl⟩

variable [CompleteSpace H]

theorem shift_range_isClosed (A : H →ₗ.[ℂ] H) (hA : A.IsClosed)
    (hs : A.IsFormalAdjoint A) (z : ℂ) (hz : z.im ≠ 0) :
    _root_.IsClosed ((A.shift z).toFun.range : Set H) := by
  let : CompleteSpace A.graph := hA.isComplete.completeSpace_coe
  have hK : 0 ≤ 1 + (1 + ‖z‖) * |z.im|⁻¹ := by positivity
  have ha : AntilipschitzWith ⟨1 + (1 + ‖z‖) * |z.im|⁻¹, hK⟩ (A.graphShift z) :=
    (A.graphShift z).antilipschitz_of_bound (A.graphShift_bound_below hs z hz)
  rw [← A.graphShift_range z]
  exact ha.isClosed_range (A.graphShift z).uniformContinuous

/-- A self-adjoint operator minus any nonreal parameter is onto. -/
theorem shift_surjective_of_nonreal (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (z : ℂ) (hz : z.im ≠ 0) : Function.Surjective (A.shift z) := by
  have hs : A.IsFormalAdjoint A := by
    simpa only [isSelfAdjoint_def.mp hA] using LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
  have hzc : ((starRingEnd ℂ) z).im ≠ 0 := by
    simpa only [Complex.conj_im, neg_ne_zero] using hz
  have ho : (A.shift z).toFun.rangeᗮ = ⊥ := by
    rw [range_orthogonal (A.shift z) hA.dense_domain, A.shift_adjoint hA.dense_domain z,
      isSelfAdjoint_def.mp hA]
    exact A.shift_ker_eq_bot hs _ hzc
  have hd := (A.shift z).toFun.range.topologicalClosure_eq_top_iff.mpr ho
  have hc := A.shift_range_isClosed hA.isClosed hs z hz
  rw [hc.submodule_topologicalClosure_eq] at hd
  exact LinearMap.range_eq_top.mp hd

theorem shift_bijective_of_nonreal (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (z : ℂ) (hz : z.im ≠ 0) : Function.Bijective (A.shift z) := by
  have hs : A.IsFormalAdjoint A := by
    simpa only [isSelfAdjoint_def.mp hA] using LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
  exact ⟨(A.shift z).ker_eq_bot.mp (A.shift_ker_eq_bot hs z hz),
    A.shift_surjective_of_nonreal hA z hz⟩

end LinearPMap
