module

public import MathPhys.Analysis.Operators.Adjoint
public import Mathlib.Topology.Sequences

/-!
# Cores of partially defined operators

We use Mathlib's `LinearPMap.HasCore`: the closure of the restricted operator
is the original operator. For a closed operator this is equivalent to
density of the restricted graph in the full graph. The product topology
controls both the vector and its image. No completeness of the domain
with its ambient norm is assumed.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- For a closed operator, a core recovers the complete graph by closure. -/
theorem HasCore.graph_closure {A : H →ₗ.[ℂ] H} {C : Submodule ℂ H}
    (h : A.HasCore C) (hA : A.IsClosed) :
    _root_.closure ((A.domRestrict C).graph : Set (H × H)) = (A.graph : Set (H × H)) := by
  have he := (hA.isClosable.leIsClosable
    (show A.domRestrict C ≤ A from domRestrict_le)).graph_closure_eq_closure_graph
  rw [h.closure_eq] at he
  exact congrArg (fun S : Submodule ℂ (H × H) => (S : Set (H × H))) he

theorem hasCore_iff_graph_closure (A : H →ₗ.[ℂ] H) (C : Submodule ℂ H)
    (hA : A.IsClosed) :
    A.HasCore C ↔ C ≤ A.domain ∧
      _root_.closure ((A.domRestrict C).graph : Set (H × H)) = (A.graph : Set (H × H)) := by
  constructor
  · intro h
    exact ⟨h.le_domain, h.graph_closure hA⟩
  · rintro ⟨hC, h⟩
    refine ⟨hC, LinearPMap.eq_of_eq_graph ?_⟩
    rw [← (hA.isClosable.leIsClosable
      (show A.domRestrict C ≤ A from domRestrict_le)).graph_closure_eq_closure_graph]
    exact SetLike.coe_injective h

/-- Every point of the graph admits approximation by core vectors and their images. -/
theorem HasCore.approximation {A : H →ₗ.[ℂ] H} {C : Submodule ℂ H}
    (h : A.HasCore C) (hA : A.IsClosed) (u : A.domain) :
    ∃ v : ℕ → A.domain, (∀ n, (v n : H) ∈ C) ∧
      Tendsto (fun n => (v n : H)) atTop (𝓝 (u : H)) ∧
      Tendsto (fun n => A (v n)) atTop (𝓝 (A u)) := by
  have hm : ((u : H), A u) ∈ _root_.closure ((A.domRestrict C).graph : Set (H × H)) := by
    rw [h.graph_closure hA]
    exact A.mem_graph u
  obtain ⟨p, hp, ht⟩ := mem_closure_iff_seq_limit.mp hm
  choose w hw hAw using fun n => (A.domRestrict C).mem_graph_iff.mp (hp n)
  let v (n : ℕ) : A.domain := ⟨(w n : H), (w n).property.2⟩
  have hv (n : ℕ) : ((v n : H), A (v n)) = p n := by
    apply Prod.ext (hw n)
    exact (show A.domRestrict C (w n) = A (v n) from
      LinearPMap.domRestrict_apply rfl).symm.trans (hAw n)
  refine ⟨v, fun n => (w n).property.1, ?_, ?_⟩
  · simpa only [← funext hv, Function.comp_def] using
      (continuous_fst.tendsto ((u : H), A u)).comp ht
  · simpa only [← funext hv, Function.comp_def] using
      (continuous_snd.tendsto ((u : H), A u)).comp ht

/-- Approximation in both graph coordinates proves that a domain subspace is a core. -/
theorem hasCore_of_approximation (A : H →ₗ.[ℂ] H) (hA : A.IsClosed) (C : Submodule ℂ H)
    (hC : C ≤ A.domain)
    (h : ∀ u : A.domain, ∃ v : ℕ → A.domain, (∀ n, (v n : H) ∈ C) ∧
      Tendsto (fun n => (v n : H)) atTop (𝓝 (u : H)) ∧
      Tendsto (fun n => A (v n)) atTop (𝓝 (A u))) : A.HasCore C := by
  apply (hasCore_iff_graph_closure A C hA).mpr
  refine ⟨hC, Set.Subset.antisymm
    (closure_minimal (LinearPMap.le_graph_of_le LinearPMap.domRestrict_le) hA) ?_⟩
  intro p hp
  obtain ⟨u, hu⟩ := A.mem_graph_iff'.mp hp
  obtain ⟨v, hv, hv₁, hv₂⟩ := h u
  rw [← hu]
  apply mem_closure_of_tendsto (hv₁.prodMk_nhds hv₂)
  exact Eventually.of_forall (fun n => (A.domRestrict C).mem_graph_iff.mpr
    ⟨⟨(v n : H), hv n, (v n).property⟩, rfl,
      LinearPMap.domRestrict_apply rfl⟩)

/-- Enlarging a core within the domain preserves graph density. -/
theorem HasCore.mono {A : H →ₗ.[ℂ] H} {C D : Submodule ℂ H}
    (h : A.HasCore C) (hA : A.IsClosed) (hCD : C ≤ D) (hD : D ≤ A.domain) : A.HasCore D := by
  apply hasCore_of_approximation A hA D hD
  intro u
  obtain ⟨v, hv, hv₁, hv₂⟩ := h.approximation hA u
  exact ⟨v, fun n => hCD (hv n), hv₁, hv₂⟩

end LinearPMap
