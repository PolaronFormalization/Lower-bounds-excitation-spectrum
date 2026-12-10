module

public import Froehlich.Full.Position.Hamiltonian
public import Froehlich.Full.Position.Form
public import MathPhys.QFT.ParticleField.Free

/-!
# The physical full Hamiltonian at zero coupling

Every actual position-space cutoff field vanishes at zero coupling.
Uniqueness of its ultraviolet limit makes the physical singular
interaction zero as well. The full form is therefore the independently
constructed free form, and uniqueness of the associated operator gives
the exact free Hamiltonian, including its maximal operator domain.
The proof uses the physical construction directly and does not use LLP.
-/

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace Froehlich.Full.Position

@[simp] theorem cutoffInteraction_zero (Λ : ℝ) : cutoffInteraction 0 Λ = 0 := by
  ext u v
  change cutoffInteraction 0 Λ u v = 0
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  simpa only [cutoffL2_zero, norm_zero, mul_zero, zero_mul] using
    cutoffInteraction_bound 0 Λ u v

/-- The independently constructed physical ultraviolet limit vanishes at zero coupling. -/
@[simp] theorem interaction_zero : interaction 0 = 0 := by
  ext u v
  change interaction 0 u v = 0
  apply tendsto_nhds_unique (cutoffInteraction_tendsto 0 u v)
  simp only [cutoffInteraction_zero, LinearMap.zero_apply]
  exact tendsto_const_nhds

@[simp] theorem form_zero_form : (form 0).form = ParticleField.freeForm := by
  ext u v
  simp only [form_apply, interaction_zero, LinearMap.zero_apply, add_zero]

/-- Zero coupling recovers the independent maximal physical operator `p²+N`. -/
@[simp] theorem hamiltonian_zero : hamiltonian 0 = ParticleField.freeHamiltonian := by
  apply MathPhys.CoerciveForm.associated_unique (q := ParticleField.freeEnergyForm.toCoerciveForm)
  · intro x y
    change (x, y) ∈ (form 0).associatedOperator.graph ↔
      ∃ u : ParticleField.EnergySpace, ParticleField.energyEmbedding u = x ∧
        ∀ v, ParticleField.freeForm v u = ⟪ParticleField.energyEmbedding v, y⟫_ℂ
    simpa only [form_embedding, form_apply, interaction_zero, LinearMap.zero_apply, add_zero] using
      (form 0).associatedOperator_isAssociatedWith x y
  · exact ParticleField.freeEnergyForm.toCoerciveForm.associatedOperator_isAssociatedWith

end Froehlich.Full.Position
