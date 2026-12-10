module

public import Froehlich.DirectIntegral.Gross.Operator
public import Froehlich.DirectIntegral.Gross.Form

/-!
# The integrated dressed form and the full free domain

The actual fiber graph pairing integrates to the global weak equation on
the entire free operator domain. The explicit global sum is self-adjoint
by its proved relative bound, so the representation theorem identifies
it with the integrated form operator. This establishes equality of the
complete global domains, including square-integrability of the actions.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace Froehlich.DirectIntegral.Gross

/-- The normalized energy coordinate of an actual global free-domain vector. -/
def graphEnergyInput (u : DirectIntegral.freeHamiltonian.domain) : ParticleField.Space :=
  DirectIntegral.embedding.adjoint (graphCoordinates u)

theorem graphEnergyInput_embedding (u : DirectIntegral.freeHamiltonian.domain) :
    DirectIntegral.embedding (graphEnergyInput u) = (u : ParticleField.Space) :=
  DirectIntegral.energyForm.graphCoordinates_embedding u

theorem graphEnergyInput_ae (u : DirectIntegral.freeHamiltonian.domain) :
    graphEnergyInput u =ᵐ[volume] fun P => (Fiber.energyEmbedding P).adjoint (graphCoordinates u P) := by
  have h := DirectIntegral.embeddingField.adjoint.toL2_apply (graphCoordinates u)
  rw [← DirectIntegral.embeddingField.toL2_adjoint] at h
  exact h

/-- The literal integrated form represents the global explicit operator action. -/
theorem form_graph_pairing (α : ℝ≥0) (u : ParticleField.Space) (v : DirectIntegral.freeHamiltonian.domain) :
    (form α).form u (graphEnergyInput v) =
      ⟪DirectIntegral.embedding u, hamiltonian α v⟫_ℂ := by
  rw [form_integral, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [graphEnergyInput_ae v, DirectIntegral.embedding_ae u, dressingRestriction_ae α v,
    Lp.coeFn_add (DirectIntegral.freeHamiltonian v) (dressingRestriction α v), graphCoordinates_input_ae v]
    with P he hJ hB hsum hv
  change (Fiber.Gross.form α P).form (u P) (graphEnergyInput v P) =
    ⟪DirectIntegral.embedding u P, (DirectIntegral.freeHamiltonian v + dressingRestriction α v) P⟫_ℂ
  rw [he, hJ, hsum, Pi.add_apply, hB]
  have h := Fiber.Gross.form_graph_pairing α P (u P) (graphCoordinates v P)
  rw [hv.2] at h
  exact h

/-- The complete associated operator equals the explicit sum on the full free domain. -/
theorem form_associatedOperator (α : ℝ≥0) :
    (form α).associatedOperator = hamiltonian α := by
  symm
  apply (form α).associatedOperator_eq_of_form_identity _ (hamiltonian_isSelfAdjoint α)
  intro u
  change DirectIntegral.freeHamiltonian.domain at u
  refine ⟨graphEnergyInput u, ?_, ?_⟩
  · rw [form_embedding]
    exact graphEnergyInput_embedding u
  · intro v
    rw [form_embedding]
    exact form_graph_pairing α v u

theorem form_domain (α : ℝ≥0) :
    (form α).associatedOperator.domain = DirectIntegral.freeHamiltonian.domain := by
  rw [form_associatedOperator, hamiltonian_domain]

end Froehlich.DirectIntegral.Gross
