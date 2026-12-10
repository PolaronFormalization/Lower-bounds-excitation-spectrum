module

public import Froehlich.Coupling.FiberForm
public import MathPhys.Analysis.Forms.Equivalence
public import MathPhys.Analysis.Spectral.Unitary

/-!
# Signed fiber Hamiltonians and their coupling equivalence

The signed Hamiltonian is associated with the actual signed ultraviolet
form. The identity for nonnegative `g`, and phonon parity for negative
`g`, identify it with the canonical Hamiltonian at `α=g²`. Equality of
the forms proves equality of the complete operators, including domains
and bounded resolvents; the conjugation is a theorem, not a definition.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Froehlich.Signed.Fiber

def unitary (g : ℝ) : Fock.Space ≃ₗᵢ[ℂ] Fock.Space :=
  if 0 ≤ g then LinearIsometryEquiv.refl ℂ Fock.Space else Fock.parity

def energyUnitary (g : ℝ) (P : Fock.Momentum) :
    Froehlich.Fiber.EnergySpace P ≃ₗᵢ[ℂ] Froehlich.Fiber.EnergySpace P :=
  if 0 ≤ g then LinearIsometryEquiv.refl ℂ _ else Froehlich.Fiber.parityEnergy P

@[simp] theorem unitary_symm (g : ℝ) : (unitary g).symm = unitary g := by
  by_cases hg : 0 ≤ g
  · simp only [unitary, ite_eq_left hg]
    rfl
  · simp [unitary, hg]

theorem embedding_unitary (g : ℝ) (P : Fock.Momentum) (u : Froehlich.Fiber.EnergySpace P) :
    Froehlich.Fiber.energyEmbedding P (energyUnitary g P u) =
      unitary g (Froehlich.Fiber.energyEmbedding P u) := by
  by_cases hg : 0 ≤ g
  · simp [energyUnitary, unitary, hg]
  · simpa only [energyUnitary, unitary, ite_eq_right hg] using Froehlich.Fiber.energyEmbedding_parity P u

/-- Equality of the actual signed and canonical forms under parity or identity. -/
theorem form_unitary (g : ℝ) (P : Fock.Momentum) (u v : Froehlich.Fiber.EnergySpace P) :
    (form g P).form (energyUnitary g P u) (energyUnitary g P v) =
      (Froehlich.Fiber.form (coupling g) P).form u v := by
  rw [form_apply, Froehlich.Fiber.form_apply]
  by_cases hg : 0 ≤ g
  · simp [energyUnitary, hg, interaction, couplingSign]
  · simp only [energyUnitary, Froehlich.Fiber.freeForm_parity,
      interaction, LinearMap.smul_apply, smul_eq_mul, couplingSign, ite_eq_right hg,
      Complex.ofReal_neg, Complex.ofReal_one, Froehlich.Fiber.interaction_parity]
    ring

def hamiltonian (g : ℝ) (P : Fock.Momentum) : Fock.Space →ₗ.[ℂ] Fock.Space :=
  (form g P).associatedOperator

theorem hamiltonian_isSelfAdjoint (g : ℝ) (P : Fock.Momentum) : IsSelfAdjoint (hamiltonian g P) :=
  (form g P).associatedOperator_isSelfAdjoint

theorem hamiltonian_isClosed (g : ℝ) (P : Fock.Momentum) : (hamiltonian g P).IsClosed :=
  (form g P).associatedOperator_isClosed

theorem hamiltonian_graph_iff (g : ℝ) (P : Fock.Momentum) (x y : Fock.Space) :
    (x, y) ∈ (hamiltonian g P).graph ↔
      ∃ u : Froehlich.Fiber.EnergySpace P, Froehlich.Fiber.energyEmbedding P u = x ∧
        ∀ v, Froehlich.Fiber.freeForm P v u + interaction g P v u =
          ⟪Froehlich.Fiber.energyEmbedding P v, y⟫_ℂ :=
  (form g P).associatedOperator_isAssociatedWith x y

/-- The signed model is unitarily equivalent to the canonical model at `α=g²`. -/
theorem hamiltonian_eq (g : ℝ) (P : Fock.Momentum) :
    hamiltonian g P = (Froehlich.Fiber.hamiltonian (coupling g) P).unitaryConj (unitary g) :=
  ((Froehlich.Fiber.form (coupling g) P).associatedOperator_unitaryConj_eq (form g P)
    (energyUnitary g P).toLinearEquiv (unitary g) (embedding_unitary g P) (form_unitary g P)).symm

theorem hamiltonian_domain (g : ℝ) (P : Fock.Momentum) :
    (hamiltonian g P).domain =
      (Froehlich.Fiber.hamiltonian (coupling g) P).domain.map (unitary g).toLinearMap := by
  rw [hamiltonian_eq, LinearPMap.unitaryConj_domain]

theorem hamiltonian_graph_unitary (g : ℝ) (P : Fock.Momentum) (x y : Fock.Space) :
    (x, y) ∈ (hamiltonian g P).graph ↔
      (unitary g x, unitary g y) ∈ (Froehlich.Fiber.hamiltonian (coupling g) P).graph := by
  rw [hamiltonian_eq, LinearPMap.unitaryConj_graph_iff, unitary_symm]

theorem hamiltonian_lower_bound (g : ℝ) (P : Fock.Momentum) (u : (hamiltonian g P).domain) :
    -(Interaction.remainder (coupling g) + 1) * ‖(u : Fock.Space)‖ ^ 2 ≤
      (⟪(u : Fock.Space), hamiltonian g P u⟫_ℂ).re :=
  (form g P).associatedOperator_lower_bound u

def resolvent (g : ℝ) (P : Fock.Momentum) : Fock.Space →L[ℂ] Fock.Space := (form g P).resolvent

theorem isResolvent (g : ℝ) (P : Fock.Momentum) :
    (hamiltonian g P).IsResolvent (-(Interaction.remainder (coupling g) + 1 : ℝ) : ℂ)
      (resolvent g P) := (form g P).isResolvent

theorem resolvent_eq (g : ℝ) (P : Fock.Momentum) :
    resolvent g P = (Froehlich.Fiber.resolvent (coupling g) P).unitaryConj (unitary g) := by
  apply (isResolvent g P).unique
  rw [hamiltonian_eq]
  exact (Froehlich.Fiber.isResolvent (coupling g) P).unitaryConj (unitary g)

end Froehlich.Signed.Fiber
