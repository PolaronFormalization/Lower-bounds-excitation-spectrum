module

public import MathPhys.Analysis.Operators.Truncation
public import MathPhys.Analysis.Operators.Adjoint

/-!
# Maximal Hilbert direct sums of operators

The direct-sum graph consists exactly of two square-summable vectors
whose coordinates lie in the component graphs. This retains both the
component domains and global square summability of the output. Density
and self-adjointness pass from the component operators to their direct sum.
-/

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace lp

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)]
  [∀ n, InnerProductSpace ℂ (E n)]

/-- The actual coordinate graph, with square summability required on both sides. -/
def directSumGraph (A : ∀ n, E n →ₗ.[ℂ] E n) : Submodule ℂ (lp E 2 × lp E 2) where
  carrier := {p | ∀ n, (p.1 n,p.2 n) ∈ (A n).graph}
  zero_mem' := fun n => (A n).graph.zero_mem
  add_mem' := by
    intro u v hu hv n
    exact (A n).graph.add_mem (hu n) (hv n)
  smul_mem' := by
    intro c u hu n
    exact (A n).graph.smul_mem c (hu n)

theorem directSumGraph_unique (A : ∀ n, E n →ₗ.[ℂ] E n)
    (p : lp E 2 × lp E 2) (hp : p ∈ directSumGraph A) (hz : p.1 = 0) : p.2 = 0 := by
  change ∀ n, (p.1 n,p.2 n) ∈ (A n).graph at hp
  apply lp.ext
  funext n
  have h := (A n).mem_graph_snd_inj (hp n) ((A n).mem_graph 0) (by rw [hz]; rfl)
  exact h.trans (A n).map_zero

/-- The maximal Hilbert direct sum of partial linear operators. -/
def directSum (A : ∀ n, E n →ₗ.[ℂ] E n) : lp E 2 →ₗ.[ℂ] lp E 2 :=
  (directSumGraph A).toLinearPMap

theorem directSum_graph_iff (A : ∀ n, E n →ₗ.[ℂ] E n) (u v : lp E 2) :
    (u,v) ∈ (directSum A).graph ↔ ∀ n, (u n,v n) ∈ (A n).graph := by
  rw [directSum,Submodule.toLinearPMap_graph_eq _ (directSumGraph_unique A)]
  rfl

theorem directSum_domain_iff (A : ∀ n, E n →ₗ.[ℂ] E n) (u : lp E 2) :
    u ∈ (directSum A).domain ↔ ∃ v : lp E 2, ∀ n, (u n,v n) ∈ (A n).graph := by
  constructor
  · intro hu
    exact ⟨directSum A ⟨u,hu⟩,(directSum_graph_iff A u _).mp ((directSum A).mem_graph ⟨u,hu⟩)⟩
  · rintro ⟨v,hv⟩
    exact (directSum A).mem_domain_of_mem_graph ((directSum_graph_iff A u v).mpr hv)

/-- A direct-sum domain vector determines an actual input for every component. -/
def directSumInput (A : ∀ n, E n →ₗ.[ℂ] E n) (u : (directSum A).domain) (n : ℕ) :
    (A n).domain :=
  ⟨(u : lp E 2) n,(A n).mem_domain_of_mem_graph
    ((directSum_graph_iff A u (directSum A u)).mp ((directSum A).mem_graph u) n)⟩

theorem directSum_apply (A : ∀ n, E n →ₗ.[ℂ] E n) (u : (directSum A).domain) (n : ℕ) :
    directSum A u n = A n (directSumInput A u n) :=
  (A n).mem_graph_snd_inj
    ((directSum_graph_iff A u (directSum A u)).mp ((directSum A).mem_graph u) n)
    ((A n).mem_graph (directSumInput A u n)) rfl

theorem directSum_single_graph (A : ∀ n, E n →ₗ.[ℂ] E n) (n : ℕ) (u : (A n).domain) :
    (lp.single 2 n (u : E n),lp.single 2 n (A n u)) ∈ (directSum A).graph := by
  rw [directSum_graph_iff]
  intro j
  by_cases hj : j = n
  · subst j
    simpa only [lp.single_apply_self] using (A n).mem_graph u
  · simp only [lp.single_apply_ne _ _ _ hj]
    exact (A j).graph.zero_mem

theorem directSum_dense (A : ∀ n, E n →ₗ.[ℂ] E n)
    (hd : ∀ n, Dense ((A n).domain : Set (E n))) : Dense ((directSum A).domain : Set (lp E 2)) := by
  let R := (directSum A).domain.topologicalClosure
  have hs (n : ℕ) (u : E n) : lp.single 2 n u ∈ R := by
    have hc : IsClosed {v : E n | lp.single 2 n v ∈ R} :=
      (directSum A).domain.isClosed_topologicalClosure.preimage
        (lp.singleContinuousLinearMap ℂ E 2 n).continuous
    have hr : ((A n).domain : Set (E n)) ⊆ {v : E n | lp.single 2 n v ∈ R} := by
      intro v hv
      exact (directSum A).domain.le_topologicalClosure
        ((directSum A).mem_domain_of_mem_graph (directSum_single_graph A n ⟨v,hv⟩))
    exact closure_minimal hr hc (hd n u)
  intro u
  have ht (n : ℕ) : truncation E n u ∈ R := by
    rw [truncation_sum]
    exact R.sum_mem (fun j _ => hs j (u j))
  exact (directSum A).domain.isClosed_topologicalClosure.mem_of_tendsto
    (truncation_tendsto E u) (Eventually.of_forall ht)

theorem directSum_symmetric (A : ∀ n, E n →ₗ.[ℂ] E n)
    (hA : ∀ n, (A n).IsFormalAdjoint (A n)) :
    (directSum A).IsFormalAdjoint (directSum A) := by
  intro u v
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  rw [directSum_apply,directSum_apply]
  exact hA n (directSumInput A u n) (directSumInput A v n)

variable [∀ n, CompleteSpace (E n)]

/-- Testing against single-sector domain vectors identifies every coordinate of the adjoint. -/
theorem directSum_adjoint_graph (A : ∀ n, E n →ₗ.[ℂ] E n)
    (hd : ∀ n, Dense ((A n).domain : Set (E n))) (u : (directSum A).adjoint.domain) (n : ℕ) :
    ((u : lp E 2) n,(directSum A).adjoint u n) ∈ (A n).adjoint.graph := by
  have hp (v : (A n).domain) :
      ⟪A n v,(u : lp E 2) n⟫_ℂ = ⟪(v : E n),(directSum A).adjoint u n⟫_ℂ := by
    have hg := directSum_single_graph A n v
    obtain ⟨w,hw,ha⟩ := (directSum A).mem_graph_iff.mp hg
    have h := LinearPMap.adjoint_pairing (directSum A) (directSum_dense A hd) w u
    rw [hw,ha,lp.inner_single_left,lp.inner_single_left] at h
    exact h
  have hu := LinearPMap.mem_adjoint_domain_of_pairing (A n) hp
  exact (A n).adjoint.mem_graph_iff.mpr
    ⟨⟨(u : lp E 2) n,hu⟩,rfl,LinearPMap.adjoint_apply_of_pairing (A n) (hd n) _ hp⟩

/-- The maximal direct sum of self-adjoint operators is self-adjoint. -/
theorem directSum_isSelfAdjoint (A : ∀ n, E n →ₗ.[ℂ] E n) (hA : ∀ n, IsSelfAdjoint (A n)) :
    IsSelfAdjoint (directSum A) := by
  have hd := directSum_dense A (fun n => (hA n).dense_domain)
  have hs : (directSum A).IsFormalAdjoint (directSum A) := by
    apply directSum_symmetric
    intro n
    simpa only [LinearPMap.isSelfAdjoint_def.mp (hA n)] using
      LinearPMap.adjoint_isFormalAdjoint (hA n).dense_domain
  apply LinearPMap.isSelfAdjoint_def.mpr
  apply le_antisymm _ (LinearPMap.IsFormalAdjoint.le_adjoint hd hs)
  apply LinearPMap.le_of_le_graph
  intro p hp
  obtain ⟨u,hu⟩ := (directSum A).adjoint.mem_graph_iff'.mp hp
  rw [← hu]
  apply (directSum_graph_iff A _ _).mpr
  intro n
  have h := directSum_adjoint_graph A (fun n => (hA n).dense_domain) u n
  rwa [LinearPMap.isSelfAdjoint_def.mp (hA n)] at h

end lp
