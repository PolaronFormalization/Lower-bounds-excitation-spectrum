module

public import MathPhys.Analysis.Operators.NonrealRange
public import Mathlib.Topology.Algebra.Module.LinearPMap

/-!
# Symmetric closures and the deficiency criterion

A dense symmetric operator is closable, and its closure is again dense
and symmetric. If its full adjoint has no nonzero eigenvector with a
nonreal eigenvalue, the closure is self-adjoint. Closedness of nonreal
ranges and orthogonality supply the surjectivity in the range criterion.
-/

@[expose] public section

noncomputable section

open scoped Topology InnerProductSpace

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem symmetric_isClosable (A : H →ₗ.[ℂ] H) (hd : Dense (A.domain : Set H))
    (hs : A.IsFormalAdjoint A) : A.IsClosable :=
  (LinearPMap.adjoint_isClosed hd).isClosable.leIsClosable
    (LinearPMap.IsFormalAdjoint.le_adjoint hd hs)

omit [CompleteSpace H] in
theorem closure_dense (A : H →ₗ.[ℂ] H) (hd : Dense (A.domain : Set H)) :
    Dense (A.closure.domain : Set H) := hd.mono A.le_closure.1

/-- Closing a densely defined closable operator does not change its full adjoint. -/
theorem adjoint_closure_eq (A : H →ₗ.[ℂ] H) (hd : Dense (A.domain : Set H))
    (hc : A.IsClosable) : A.closure.adjoint = A.adjoint := by
  apply le_antisymm (adjoint_le_of_le hd (A.closure_dense hd) A.le_closure)
  apply LinearPMap.IsFormalAdjoint.le_adjoint (A.closure_dense hd)
  intro u v
  have he : _root_.closure (A.graph : Set (H × H)) ⊆
      {p | ⟪p.2,(v : H)⟫_ℂ = ⟪p.1,A.adjoint v⟫_ℂ} := by
    apply closure_minimal
    · intro p hp
      obtain ⟨w,hw⟩ := A.mem_graph_iff'.mp hp
      rw [← hw]
      exact A.adjoint_pairing hd w v
    · exact isClosed_eq (continuous_snd.inner continuous_const)
        (continuous_fst.inner continuous_const)
  apply he (a := ((u : H),A.closure u))
  change ((u : H),A.closure u) ∈ A.graph.topologicalClosure
  rw [hc.graph_closure_eq_closure_graph]
  exact A.closure.mem_graph u

omit [CompleteSpace H] in
/-- The symmetric pairing persists on the entire topological graph closure. -/
theorem symmetric_graph_closure (A : H →ₗ.[ℂ] H) (hs : A.IsFormalAdjoint A) :
    ∀ p ∈ _root_.closure (A.graph : Set (H × H)), ∀ q ∈ _root_.closure (A.graph : Set (H × H)),
      ⟪p.2,q.1⟫_ℂ = ⟪p.1,q.2⟫_ℂ := by
  apply eqOn_closure₂'
  · intro p hp q hq
    obtain ⟨u,hu⟩ := A.mem_graph_iff'.mp hp
    obtain ⟨v,hv⟩ := A.mem_graph_iff'.mp hq
    rw [← hu,← hv]
    exact hs u v
  · intro p
    exact continuous_const.inner continuous_fst
  · intro q
    exact continuous_snd.inner continuous_const
  · intro p
    exact continuous_const.inner continuous_snd
  · intro q
    exact continuous_fst.inner continuous_const

theorem closure_symmetric (A : H →ₗ.[ℂ] H) (hd : Dense (A.domain : Set H))
    (hs : A.IsFormalAdjoint A) : A.closure.IsFormalAdjoint A.closure := by
  have hc := A.symmetric_isClosable hd hs
  intro u v
  apply A.symmetric_graph_closure hs ((u : H),A.closure u) ?_ ((v : H),A.closure v) ?_
  · change ((u : H),A.closure u) ∈ A.graph.topologicalClosure
    rw [hc.graph_closure_eq_closure_graph]
    exact A.closure.mem_graph u
  · change ((v : H),A.closure v) ∈ A.graph.topologicalClosure
    rw [hc.graph_closure_eq_closure_graph]
    exact A.closure.mem_graph v

/-- A closed symmetric operator without nonreal adjoint eigenvectors is self-adjoint. -/
theorem isSelfAdjoint_of_adjoint_eigenvectors (A : H →ₗ.[ℂ] H)
    (hd : Dense (A.domain : Set H)) (hs : A.IsFormalAdjoint A) (hc : A.IsClosed)
    (he : ∀ (z : ℂ), z.im ≠ 0 → ∀ u : A.adjoint.domain,
      A.adjoint u = z • (u : H) → (u : H) = 0) : IsSelfAdjoint A := by
  have hr (z : ℂ) (hz : z.im ≠ 0) : Function.Surjective (A.shift z) := by
    have ho : (A.shift z).toFun.rangeᗮ = ⊥ := by
      rw [range_orthogonal (A.shift z) hd,A.shift_adjoint hd z]
      apply le_antisymm _ bot_le
      intro u hu
      obtain ⟨v,hv,hzero⟩ := (A.adjoint.shift ((starRingEnd ℂ) z)).mem_ker_iff.mp hu
      have hvzero := he ((starRingEnd ℂ) z) (by simpa using hz) v
        (sub_eq_zero.mp hzero)
      change u = 0
      exact hv.trans hvzero
    have hdense := (A.shift z).toFun.range.topologicalClosure_eq_top_iff.mpr ho
    rw [(A.shift_range_isClosed hc hs z hz).submodule_topologicalClosure_eq] at hdense
    exact LinearMap.range_eq_top.mp hdense
  apply A.isSelfAdjoint_of_imaginary_ranges hd hs (t := 1) zero_lt_one
  · exact hr _ (by simp)
  · exact hr _ (by simp)

/-- Essential self-adjointness from the exact adjoint deficiency equations. -/
theorem closure_isSelfAdjoint_of_adjoint_eigenvectors (A : H →ₗ.[ℂ] H)
    (hd : Dense (A.domain : Set H)) (hs : A.IsFormalAdjoint A)
    (he : ∀ (z : ℂ), z.im ≠ 0 → ∀ u : A.adjoint.domain,
      A.adjoint u = z • (u : H) → (u : H) = 0) : IsSelfAdjoint A.closure := by
  have hd' := A.closure_dense hd
  apply A.closure.isSelfAdjoint_of_adjoint_eigenvectors hd' (A.closure_symmetric hd hs)
    (A.symmetric_isClosable hd hs).closure_isClosed
  intro z hz u hu
  have hi := LinearPMap.adjoint_le_of_le hd hd' A.le_closure
  obtain ⟨v,hv,ha⟩ := LinearPMap.exists_of_le hi u
  have heq : A.adjoint v = z • (v : H) := by
    rw [← ha,hu,← hv]
  exact hv.trans (he z hz v heq)

end LinearPMap
