module

public import Froehlich.Coupling.FullForm
public import Froehlich.Full.Hamiltonian
public import MathPhys.Analysis.Spectral.Unitary

/-!
# Signed full momentum Hamiltonians

The operator is associated with the independently defined signed
electron-momentum form. Equality of the momentum forms under pointwise
phonon parity proves equivalence to the canonical model at `α=g²`.
The comparison identifies entire graphs, operator domains and resolvents.
It uses the actual signed coefficient and its ultraviolet limit.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Froehlich.Signed.Full

def unitary (g : ℝ) : ParticleField.Space ≃ₗᵢ[ℂ] ParticleField.Space :=
  if 0 ≤ g then LinearIsometryEquiv.refl ℂ ParticleField.Space else ParticleField.parity

def energyUnitary (g : ℝ) : ParticleField.EnergySpace ≃ₗᵢ[ℂ] ParticleField.EnergySpace :=
  if 0 ≤ g then LinearIsometryEquiv.refl ℂ _ else ParticleField.parityEnergy

@[simp] theorem unitary_symm (g : ℝ) : (unitary g).symm = unitary g := by
  by_cases hg : 0 ≤ g
  · simp only [unitary, ite_eq_left hg]
    rfl
  · simp [unitary, hg]

theorem embedding_unitary (g : ℝ) (u : ParticleField.EnergySpace) :
    ParticleField.Momentum.energyEmbedding (energyUnitary g u) = unitary g (ParticleField.Momentum.energyEmbedding u) := by
  by_cases hg : 0 ≤ g
  · simp [energyUnitary, unitary, hg]
  · simpa only [energyUnitary, unitary, ite_eq_right hg] using ParticleField.Momentum.energyEmbedding_parity u

theorem form_unitary (g : ℝ) (u v : ParticleField.EnergySpace) :
    (form g).form (energyUnitary g u) (energyUnitary g v) =
      (Froehlich.Full.form (coupling g)).form u v := by
  rw [form_apply, Froehlich.Full.form_apply]
  by_cases hg : 0 ≤ g
  · simp [energyUnitary, hg, interaction, couplingSign]
  · simp only [energyUnitary, ParticleField.Momentum.freeForm_parity,
      interaction, LinearMap.smul_apply, smul_eq_mul, couplingSign, ite_eq_right hg,
      Complex.ofReal_neg, Complex.ofReal_one, Froehlich.Full.interaction_parity]
    ring

def hamiltonian (g : ℝ) : ParticleField.Space →ₗ.[ℂ] ParticleField.Space := (form g).associatedOperator

theorem hamiltonian_isSelfAdjoint (g : ℝ) : IsSelfAdjoint (hamiltonian g) :=
  (form g).associatedOperator_isSelfAdjoint

theorem hamiltonian_isClosed (g : ℝ) : (hamiltonian g).IsClosed :=
  (form g).associatedOperator_isClosed

theorem hamiltonian_graph_iff (g : ℝ) (x y : ParticleField.Space) :
    (x, y) ∈ (hamiltonian g).graph ↔
      ∃ u : ParticleField.EnergySpace, ParticleField.Momentum.energyEmbedding u = x ∧
        ∀ v, ParticleField.Momentum.freeForm v u + interaction g v u =
          ⟪ParticleField.Momentum.energyEmbedding v, y⟫_ℂ :=
  (form g).associatedOperator_isAssociatedWith x y

/-- Operator equivalence follows from the actual physical signed form. -/
theorem hamiltonian_eq (g : ℝ) :
    hamiltonian g = (Froehlich.Full.hamiltonian (coupling g)).unitaryConj (unitary g) :=
  ((Froehlich.Full.form (coupling g)).associatedOperator_unitaryConj_eq (form g)
    (energyUnitary g).toLinearEquiv (unitary g) (embedding_unitary g) (form_unitary g)).symm

theorem hamiltonian_domain (g : ℝ) :
    (hamiltonian g).domain =
      (Froehlich.Full.hamiltonian (coupling g)).domain.map (unitary g).toLinearMap := by
  rw [hamiltonian_eq, LinearPMap.unitaryConj_domain]

theorem hamiltonian_graph_unitary (g : ℝ) (x y : ParticleField.Space) :
    (x, y) ∈ (hamiltonian g).graph ↔
      (unitary g x, unitary g y) ∈ (Froehlich.Full.hamiltonian (coupling g)).graph := by
  rw [hamiltonian_eq, LinearPMap.unitaryConj_graph_iff, unitary_symm]

theorem hamiltonian_lower_bound (g : ℝ) (u : (hamiltonian g).domain) :
    -(Interaction.remainder (coupling g) + 1) * ‖(u : ParticleField.Space)‖ ^ 2 ≤
      (⟪(u : ParticleField.Space), hamiltonian g u⟫_ℂ).re :=
  (form g).associatedOperator_lower_bound u

def resolvent (g : ℝ) : ParticleField.Space →L[ℂ] ParticleField.Space := (form g).resolvent

theorem isResolvent (g : ℝ) :
    (hamiltonian g).IsResolvent (-(Interaction.remainder (coupling g) + 1 : ℝ) : ℂ)
      (resolvent g) := (form g).isResolvent

theorem resolvent_eq (g : ℝ) :
    resolvent g = (Froehlich.Full.resolvent (coupling g)).unitaryConj (unitary g) := by
  apply (isResolvent g).unique
  rw [hamiltonian_eq]
  exact (Froehlich.Full.isResolvent (coupling g)).unitaryConj (unitary g)

end Froehlich.Signed.Full
