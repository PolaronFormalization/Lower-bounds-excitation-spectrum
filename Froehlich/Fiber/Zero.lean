module

public import Froehlich.Fiber.Free
public import Froehlich.Fiber.Hamiltonian
public import Froehlich.Interaction.Zero

/-!
# The fiber Hamiltonian at zero coupling

At zero coupling the singular interaction vanishes, and the total form
equals the free form on the same physical energy domain. Uniqueness of
the associated operator identifies the interacting construction with
the maximal free multiplication operator, even though their auxiliary
coercive shifts differ.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Froehlich.Fiber

@[simp] theorem interaction_zero (P : Fock.Momentum) : interaction 0 P = 0 := by
  rw [interaction_eq_splitForm]
  exact Interaction.form_zero (kineticEnergy P)

/-- Zero coupling recovers the full maximal free operator, including its domain. -/
@[simp] theorem hamiltonian_zero (P : Fock.Momentum) : hamiltonian 0 P = freeHamiltonian P := by
  apply MathPhys.CoerciveForm.associated_unique (q := (freeEnergyForm P).toCoerciveForm)
  · intro x y
    change (x, y) ∈ (hamiltonian 0 P).graph ↔
      ∃ u : EnergySpace P, energyEmbedding P u = x ∧
        ∀ v, freeForm P v u = ⟪energyEmbedding P v, y⟫_ℂ
    simpa only [interaction_zero, LinearMap.zero_apply, add_zero] using
      hamiltonian_graph_iff 0 P x y
  · exact (freeEnergyForm P).toCoerciveForm.associatedOperator_isAssociatedWith

end Froehlich.Fiber
