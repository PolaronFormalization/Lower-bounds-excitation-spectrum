module

public import Froehlich.Full.Cutoff

/-!
# Physical characterizations of the full Hamiltonian

The full operator is characterized on the independently constructed
momentum-space free-energy domain. Its complete weak graph can be read either
from the singular form or directly from the limit of the original
momentum-space ultraviolet cutoff pairings. No fiber coordinates or
auxiliary momentum split enter these statements.

For finite cutoff the form pairs the embedded vector with the actual
creation-plus-annihilation action in electron momentum.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace NNReal

namespace Froehlich.Full

/-- The complete momentum-space weak graph of the singular full Hamiltonian. -/
theorem hamiltonian_graph_iff_form (α : ℝ≥0) (x y : ParticleField.Space) :
    (x, y) ∈ (hamiltonian α).graph ↔
      ∃ u : ParticleField.EnergySpace, ParticleField.Momentum.energyEmbedding u = x ∧
        ∀ v : ParticleField.EnergySpace,
          ParticleField.Momentum.freeForm v u + interaction α v u =
            ⟪ParticleField.Momentum.energyEmbedding v, y⟫_ℂ := by
  simpa only [hamiltonian, form_embedding, form_apply] using
    (form α).associatedOperator_isAssociatedWith x y

/-- Domain membership means that the momentum-space form has a representing Hilbert vector. -/
theorem hamiltonian_domain_iff_form (α : ℝ≥0) (x : ParticleField.Space) :
    x ∈ (hamiltonian α).domain ↔
      ∃ y : ParticleField.Space, ∃ u : ParticleField.EnergySpace,
        ParticleField.Momentum.energyEmbedding u = x ∧
          ∀ v : ParticleField.EnergySpace,
            ParticleField.Momentum.freeForm v u + interaction α v u =
              ⟪ParticleField.Momentum.energyEmbedding v, y⟫_ℂ := by
  rw [LinearPMap.mem_domain_iff]
  exact exists_congr (fun y => hamiltonian_graph_iff_form α x y)

/-- The entire momentum-space graph is determined by the original ultraviolet cutoff forms. -/
theorem hamiltonian_graph_iff_limit (α : ℝ≥0) (x y : ParticleField.Space) :
    (x, y) ∈ (hamiltonian α).graph ↔
      ∃ u : ParticleField.EnergySpace, ParticleField.Momentum.energyEmbedding u = x ∧
        ∀ v : ParticleField.EnergySpace,
          Tendsto (fun Λ : ℝ => ParticleField.Momentum.freeForm v u + cutoffInteraction α Λ v u)
            atTop (𝓝 ⟪ParticleField.Momentum.energyEmbedding v, y⟫_ℂ) := by
  rw [hamiltonian_graph_iff_form]
  apply exists_congr
  intro u
  apply and_congr_right
  intro _
  apply forall_congr'
  intro v
  have h := (cutoffInteraction_tendsto α v u).const_add (ParticleField.Momentum.freeForm v u)
  constructor
  · intro he
    rwa [he] at h
  · intro he
    exact tendsto_nhds_unique h he

/-- Exact momentum-space domain membership through convergence of the original cutoff pairings. -/
theorem hamiltonian_domain_iff_limit (α : ℝ≥0) (x : ParticleField.Space) :
    x ∈ (hamiltonian α).domain ↔
      ∃ y : ParticleField.Space, ∃ u : ParticleField.EnergySpace,
        ParticleField.Momentum.energyEmbedding u = x ∧
          ∀ v : ParticleField.EnergySpace,
            Tendsto (fun Λ : ℝ => ParticleField.Momentum.freeForm v u + cutoffInteraction α Λ v u)
              atTop (𝓝 ⟪ParticleField.Momentum.energyEmbedding v, y⟫_ℂ) := by
  rw [LinearPMap.mem_domain_iff]
  exact exists_congr (fun y => hamiltonian_graph_iff_limit α x y)

/-- The full cutoff graph on the independent momentum-space free-energy domain. -/
theorem cutoffHamiltonian_graph_iff_form (α : ℝ≥0) (Λ : ℝ) (x y : ParticleField.Space) :
    (x, y) ∈ (cutoffHamiltonian α Λ).graph ↔
      ∃ u : ParticleField.EnergySpace, ParticleField.Momentum.energyEmbedding u = x ∧
        ∀ v : ParticleField.EnergySpace,
          ParticleField.Momentum.freeForm v u + cutoffInteraction α Λ v u =
            ⟪ParticleField.Momentum.energyEmbedding v, y⟫_ℂ := by
  simpa only [cutoffHamiltonian, cutoffForm_embedding, cutoffForm_apply] using
    (cutoffForm α Λ).associatedOperator_isAssociatedWith x y

theorem cutoffHamiltonian_domain_iff_form (α : ℝ≥0) (Λ : ℝ) (x : ParticleField.Space) :
    x ∈ (cutoffHamiltonian α Λ).domain ↔
      ∃ y : ParticleField.Space, ∃ u : ParticleField.EnergySpace,
        ParticleField.Momentum.energyEmbedding u = x ∧
          ∀ v : ParticleField.EnergySpace,
            ParticleField.Momentum.freeForm v u + cutoffInteraction α Λ v u =
              ⟪ParticleField.Momentum.energyEmbedding v, y⟫_ℂ := by
  rw [LinearPMap.mem_domain_iff]
  exact exists_congr (fun y => cutoffHamiltonian_graph_iff_form α Λ x y)

/-- The complete graph written directly with creation-plus-annihilation cutoff fields. -/
theorem hamiltonian_graph_iff_field_limit (α : ℝ≥0) (x y : ParticleField.Space) :
    (x, y) ∈ (hamiltonian α).graph ↔
      ∃ u : ParticleField.EnergySpace,
        ParticleField.Momentum.energyEmbedding u = x ∧
          ∀ v : ParticleField.EnergySpace,
            Tendsto (fun Λ : ℝ => ParticleField.Momentum.freeForm v u +
              ⟪ParticleField.Momentum.energyEmbedding v, cutoffField α Λ u⟫_ℂ)
              atTop (𝓝 ⟪ParticleField.Momentum.energyEmbedding v, y⟫_ℂ) := by
  simpa only [cutoffInteraction_apply] using hamiltonian_graph_iff_limit α x y

end Froehlich.Full
