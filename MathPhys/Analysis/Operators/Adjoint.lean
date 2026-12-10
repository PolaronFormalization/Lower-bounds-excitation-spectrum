module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-!
# Adjoints of unbounded operators

We use Mathlib's partially defined linear maps and adjoint. The adjoint
is characterized by the Hilbert-space pairing; operator inclusion is
reversed by taking adjoints of densely defined operators.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace LinearPMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- A representing vector for the adjoint pairing yields domain membership. -/
theorem mem_adjoint_domain_of_pairing (A : E →ₗ.[ℂ] F) {y : F} {v : E}
    (h : ∀ u : A.domain, ⟪A u, y⟫_ℂ = ⟪(u : E), v⟫_ℂ) :
    y ∈ A.adjoint.domain := by
  refine LinearPMap.mem_adjoint_domain_of_exists y ⟨v, fun u => ?_⟩
  rw [← inner_conj_symm v (u : E), ← inner_conj_symm y (A u), h u]

/-- A densely defined operator's adjoint acts by the representing vector. -/
theorem adjoint_apply_of_pairing (A : E →ₗ.[ℂ] F) (hA : Dense (A.domain : Set E))
    (y : A.adjoint.domain) {v : E}
    (h : ∀ u : A.domain, ⟪A u, (y : F)⟫_ℂ = ⟪(u : E), v⟫_ℂ) :
    A.adjoint y = v := by
  apply LinearPMap.adjoint_apply_eq hA
  intro u
  rw [← inner_conj_symm v (u : E), ← inner_conj_symm (y : F) (A u), h u]

/-- The adjoint identity on the full operator and adjoint domains. -/
theorem adjoint_pairing (A : E →ₗ.[ℂ] F) (hA : Dense (A.domain : Set E))
    (u : A.domain) (v : A.adjoint.domain) :
    ⟪A u, (v : F)⟫_ℂ = ⟪(u : E), A.adjoint v⟫_ℂ :=
  (LinearPMap.adjoint_isFormalAdjoint hA).symm u v

/-- Inclusion of densely defined operators reverses under adjoints. -/
theorem adjoint_le_of_le {A B : E →ₗ.[ℂ] F}
    (hA : Dense (A.domain : Set E)) (hB : Dense (B.domain : Set E))
    (h : A ≤ B) : B.adjoint ≤ A.adjoint := by
  apply LinearPMap.IsFormalAdjoint.le_adjoint hA
  intro u v
  obtain ⟨w, hw, hval⟩ := LinearPMap.exists_of_le h u
  rw [hval, hw]
  exact B.adjoint_pairing hB w v

/-- The graph of the adjoint is exactly the set of representing pairs. -/
theorem adjoint_graph_iff (A : E →ₗ.[ℂ] F) (hA : Dense (A.domain : Set E))
    (p : F × E) :
    p ∈ A.adjoint.graph ↔ ∀ u : A.domain, ⟪A u, p.1⟫_ℂ = ⟪(u : E), p.2⟫_ℂ := by
  constructor
  · intro hp
    obtain ⟨v, hv⟩ := A.adjoint.mem_graph_iff'.mp hp
    rw [← hv]
    exact fun u => A.adjoint_pairing hA u v
  · intro hp
    have hv := A.mem_adjoint_domain_of_pairing hp
    exact A.adjoint.mem_graph_iff.mpr
      ⟨⟨p.1, hv⟩, rfl, A.adjoint_apply_of_pairing hA ⟨p.1, hv⟩ hp⟩

end LinearPMap
