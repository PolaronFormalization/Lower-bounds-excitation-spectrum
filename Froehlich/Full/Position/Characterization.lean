module

public import Froehlich.Full.Position.Cutoff

/-!
# Physical characterizations of the full Hamiltonian

The full operator is characterized on the independently constructed
physical free-energy domain. Its complete weak graph can be read either
from the singular form or directly from the limit of the original
position-space ultraviolet cutoff pairings. No fiber coordinates or
auxiliary momentum split enter these statements.

For finite cutoff the weak graph is also written as the literal integral
of the position-dependent creation-plus-annihilation field.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace NNReal

namespace Froehlich.Full.Position

/-- The complete physical weak graph of the singular full Hamiltonian. -/
theorem hamiltonian_graph_iff_form (α : ℝ≥0) (x y : ParticleField.Space) :
    (x, y) ∈ (hamiltonian α).graph ↔
      ∃ u : ParticleField.EnergySpace, ParticleField.energyEmbedding u = x ∧
        ∀ v : ParticleField.EnergySpace,
          ParticleField.freeForm v u + interaction α v u =
            ⟪ParticleField.energyEmbedding v, y⟫_ℂ := by
  simpa only [hamiltonian, form_embedding, form_apply] using
    (form α).associatedOperator_isAssociatedWith x y

/-- Domain membership means that the physical form has a representing Hilbert vector. -/
theorem hamiltonian_domain_iff_form (α : ℝ≥0) (x : ParticleField.Space) :
    x ∈ (hamiltonian α).domain ↔
      ∃ y : ParticleField.Space, ∃ u : ParticleField.EnergySpace,
        ParticleField.energyEmbedding u = x ∧
          ∀ v : ParticleField.EnergySpace,
            ParticleField.freeForm v u + interaction α v u =
              ⟪ParticleField.energyEmbedding v, y⟫_ℂ := by
  rw [LinearPMap.mem_domain_iff]
  exact exists_congr (fun y => hamiltonian_graph_iff_form α x y)

/-- The entire physical graph is determined by the original ultraviolet cutoff forms. -/
theorem hamiltonian_graph_iff_limit (α : ℝ≥0) (x y : ParticleField.Space) :
    (x, y) ∈ (hamiltonian α).graph ↔
      ∃ u : ParticleField.EnergySpace, ParticleField.energyEmbedding u = x ∧
        ∀ v : ParticleField.EnergySpace,
          Tendsto (fun Λ : ℝ => ParticleField.freeForm v u + cutoffInteraction α Λ v u)
            atTop (𝓝 ⟪ParticleField.energyEmbedding v, y⟫_ℂ) := by
  rw [hamiltonian_graph_iff_form]
  apply exists_congr
  intro u
  apply and_congr_right
  intro _
  apply forall_congr'
  intro v
  have h := (cutoffInteraction_tendsto α v u).const_add (ParticleField.freeForm v u)
  constructor
  · intro he
    rwa [he] at h
  · intro he
    exact tendsto_nhds_unique h he

/-- Exact physical domain membership through convergence of the original cutoff pairings. -/
theorem hamiltonian_domain_iff_limit (α : ℝ≥0) (x : ParticleField.Space) :
    x ∈ (hamiltonian α).domain ↔
      ∃ y : ParticleField.Space, ∃ u : ParticleField.EnergySpace,
        ParticleField.energyEmbedding u = x ∧
          ∀ v : ParticleField.EnergySpace,
            Tendsto (fun Λ : ℝ => ParticleField.freeForm v u + cutoffInteraction α Λ v u)
              atTop (𝓝 ⟪ParticleField.energyEmbedding v, y⟫_ℂ) := by
  rw [LinearPMap.mem_domain_iff]
  exact exists_congr (fun y => hamiltonian_graph_iff_limit α x y)

/-- The full cutoff graph on the independent physical free-energy domain. -/
theorem cutoffHamiltonian_graph_iff_form (α : ℝ≥0) (Λ : ℝ) (x y : ParticleField.Space) :
    (x, y) ∈ (cutoffHamiltonian α Λ).graph ↔
      ∃ u : ParticleField.EnergySpace, ParticleField.energyEmbedding u = x ∧
        ∀ v : ParticleField.EnergySpace,
          ParticleField.freeForm v u + cutoffInteraction α Λ v u =
            ⟪ParticleField.energyEmbedding v, y⟫_ℂ := by
  simpa only [cutoffHamiltonian, cutoffForm_embedding, cutoffForm_apply] using
    (cutoffForm α Λ).associatedOperator_isAssociatedWith x y

theorem cutoffHamiltonian_domain_iff_form (α : ℝ≥0) (Λ : ℝ) (x : ParticleField.Space) :
    x ∈ (cutoffHamiltonian α Λ).domain ↔
      ∃ y : ParticleField.Space, ∃ u : ParticleField.EnergySpace,
        ParticleField.energyEmbedding u = x ∧
          ∀ v : ParticleField.EnergySpace,
            ParticleField.freeForm v u + cutoffInteraction α Λ v u =
              ⟪ParticleField.energyEmbedding v, y⟫_ℂ := by
  rw [LinearPMap.mem_domain_iff]
  exact exists_congr (fun y => cutoffHamiltonian_graph_iff_form α Λ x y)

/-- The cutoff graph with the literal position-dependent ordinary field integral. -/
theorem cutoffHamiltonian_graph_iff_integral (α : ℝ≥0) (Λ : ℝ) (x y : ParticleField.Space) :
    (x, y) ∈ (cutoffHamiltonian α Λ).graph ↔
      ∃ u : ParticleField.EnergySpace, ParticleField.energyEmbedding u = x ∧
        ∀ v : ParticleField.EnergySpace,
          ParticleField.freeForm v u +
            (∫ z, ⟪ParticleField.energyEmbedding v z,
              Fock.field (ParticleField.smearing (cutoffL2 α Λ) z)
                (ParticleField.numberInput u z)⟫_ℂ) =
                  ⟪ParticleField.energyEmbedding v, y⟫_ℂ := by
  simp only [cutoffHamiltonian_graph_iff_form, cutoffInteraction_apply]

end Froehlich.Full.Position
