module

public import Froehlich.Full.Position.Form
public import MathPhys.Analysis.Forms.Equivalence
public import MathPhys.Analysis.Spectral.Unitary

/-!
# The full Fröhlich Hamiltonian in particle position

The full operator is associated with the independently constructed
position-space form: physical kinetic energy plus the ultraviolet limit
of the position-dependent field. Self-adjointness and the lower bound
follow from that form construction.

Equality of the physical and integrated fiber forms then proves the LLP
decomposition. This identifies the complete operator graphs and domains,
including the square-integrability of the fiber action. The LLP transform
is the physical Fourier transform after `exp(i x · Pf)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace Froehlich.Full.Position

/-- The interacting Hamiltonian on the particle-position Hilbert space. -/
def hamiltonian (α : ℝ≥0) : ParticleField.Space →ₗ.[ℂ] ParticleField.Space :=
  (form α).associatedOperator

theorem hamiltonian_isSelfAdjoint (α : ℝ≥0) : IsSelfAdjoint (hamiltonian α) :=
  (form α).associatedOperator_isSelfAdjoint

theorem hamiltonian_isClosed (α : ℝ≥0) : (hamiltonian α).IsClosed :=
  (form α).associatedOperator_isClosed

/-- The full Hamiltonian decomposes into the concrete interacting fibers. -/
theorem llp_hamiltonian (α : ℝ≥0) :
    (hamiltonian α).unitaryConj ParticleField.llp = DirectIntegral.hamiltonian α := by
  rw [← DirectIntegral.form_associatedOperator]
  exact (form α).associatedOperator_unitaryConj_eq (DirectIntegral.form α)
    Decomposition.energyLLP.toLinearEquiv ParticleField.llp
    (fun u => Decomposition.energyLLP_embedding u) (fun u v => (form_llp α u v).symm)

/-- Inverse LLP transport agrees with the independently defined full operator. -/
theorem hamiltonian_eq_llp (α : ℝ≥0) :
    hamiltonian α = (DirectIntegral.hamiltonian α).unitaryConj ParticleField.llp.symm := by
  rw [← llp_hamiltonian, LinearPMap.unitaryConj_symm]

/-- The exact full graph in the total momentum representation. -/
theorem hamiltonian_graph_iff (α : ℝ≥0) (u v : ParticleField.Space) :
    (u, v) ∈ (hamiltonian α).graph ↔
      ∀ᵐ P ∂volume, ((ParticleField.llp u) P, (ParticleField.llp v) P) ∈
        (Fiber.hamiltonian α P).graph := by
  rw [hamiltonian_eq_llp, LinearPMap.unitaryConj_graph_iff]
  exact DirectIntegral.hamiltonian_graph_iff α _ _

/-- Operator-domain membership is transported by the actual LLP unitary. -/
theorem hamiltonian_domain (α : ℝ≥0) :
    (hamiltonian α).domain =
      (DirectIntegral.hamiltonian α).domain.comap ParticleField.llp.toLinearMap := by
  rw [hamiltonian_eq_llp]
  rfl

/-- The fiber action of the transformed vector must have a global L² representative. -/
theorem hamiltonian_domain_iff (α : ℝ≥0) (u : ParticleField.Space) :
    u ∈ (hamiltonian α).domain ↔
      ∃ v : ParticleField.Space, ∀ᵐ P ∂volume,
        ((ParticleField.llp u) P, v P) ∈ (Fiber.hamiltonian α P).graph := by
  rw [hamiltonian_domain]
  change ParticleField.llp u ∈ (DirectIntegral.hamiltonian α).domain ↔ _
  exact DirectIntegral.hamiltonian_domain_iff α _

/-- The action of the full operator agrees with the fiber action almost everywhere. -/
theorem hamiltonian_ae (α : ℝ≥0) (u : (hamiltonian α).domain) :
    ∀ᵐ P ∂volume,
      ((ParticleField.llp (u : ParticleField.Space)) P,
        (ParticleField.llp (hamiltonian α u)) P) ∈ (Fiber.hamiltonian α P).graph :=
  (hamiltonian_graph_iff α _ _).mp ((hamiltonian α).mem_graph u)

theorem hamiltonian_lower_bound (α : ℝ≥0) (u : (hamiltonian α).domain) :
    -(Interaction.remainder α + 1) * ‖(u : ParticleField.Space)‖ ^ 2 ≤
      (⟪(u : ParticleField.Space), hamiltonian α u⟫_ℂ).re :=
  (form α).associatedOperator_lower_bound u

/-- The bounded resolvent constructed from the physical full form. -/
def resolvent (α : ℝ≥0) : ParticleField.Space →L[ℂ] ParticleField.Space :=
  (form α).resolvent

theorem isResolvent (α : ℝ≥0) :
    (hamiltonian α).IsResolvent
      (-((Interaction.remainder α + 1 : ℝ) : ℂ)) (resolvent α) :=
  (form α).isResolvent

/-- The physical resolvent equals the LLP transport of the fiber resolvents. -/
theorem resolvent_eq_llp (α : ℝ≥0) :
    resolvent α = (DirectIntegral.resolvent α).unitaryConj ParticleField.llp.symm := by
  apply (isResolvent α).unique
  rw [hamiltonian_eq_llp]
  exact (DirectIntegral.isResolvent α).unitaryConj ParticleField.llp.symm

end Froehlich.Full.Position
