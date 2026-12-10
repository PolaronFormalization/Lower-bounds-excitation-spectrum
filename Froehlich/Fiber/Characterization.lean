module

public import Froehlich.Fiber.CutoffLimit

/-!
# A cutoff characterization of the interacting Hamiltonian

The operator can be reviewed without its auxiliary ultraviolet split.
Its complete graph is determined by the limit of the physical cutoff
forms on the free energy domain. This is equivalent to the constructed
operator, rather than a separate operator carrying an assumed limit.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology InnerProductSpace NNReal

namespace Froehlich.Fiber

/-- The complete graph is determined by the original ultraviolet-cutoff forms. -/
theorem hamiltonian_graph_iff_limit (α : ℝ≥0) (P : Fock.Momentum) (x y : Fock.Space) :
    (x, y) ∈ (hamiltonian α P).graph ↔
      ∃ u : EnergySpace P, energyEmbedding P u = x ∧
        ∀ v : EnergySpace P,
          Tendsto (fun Λ : ℝ => freeForm P v u + cutoffInteraction α Λ P v u)
            atTop (𝓝 ⟪energyEmbedding P v, y⟫_ℂ) := by
  rw [hamiltonian_graph_iff]
  apply exists_congr
  intro u
  apply and_congr_right
  intro _
  apply forall_congr'
  intro v
  have h := (cutoffInteraction_tendsto α P v u).const_add (freeForm P v u)
  constructor
  · intro he
    rwa [he] at h
  · intro he
    exact tendsto_nhds_unique h he

/-- The full graph expressed directly through ordinary creation-plus-annihilation fields. -/
theorem hamiltonian_graph_iff_field_limit (α : ℝ≥0) (P : Fock.Momentum) (x y : Fock.Space) :
    (x, y) ∈ (hamiltonian α P).graph ↔
      ∃ u : EnergySpace P, energyEmbedding P u = x ∧
        ∀ v : EnergySpace P,
          Tendsto (fun Λ : ℝ => freeForm P v u +
            ⟪energyEmbedding P v, Fock.field (cutoffL2 α Λ) (numberInput P u)⟫_ℂ)
            atTop (𝓝 ⟪energyEmbedding P v, y⟫_ℂ) := by
  simpa only [cutoffInteraction_apply] using hamiltonian_graph_iff_limit α P x y

/-- Exact domain membership, expressed solely through the original cutoff fields. -/
theorem hamiltonian_domain_iff_limit (α : ℝ≥0) (P : Fock.Momentum) (x : Fock.Space) :
    x ∈ (hamiltonian α P).domain ↔
      ∃ y : Fock.Space, ∃ u : EnergySpace P, energyEmbedding P u = x ∧
        ∀ v : EnergySpace P,
          Tendsto (fun Λ : ℝ => freeForm P v u + cutoffInteraction α Λ P v u)
            atTop (𝓝 ⟪energyEmbedding P v, y⟫_ℂ) := by
  rw [LinearPMap.mem_domain_iff]
  exact exists_congr (fun y => hamiltonian_graph_iff_limit α P x y)

end Froehlich.Fiber
