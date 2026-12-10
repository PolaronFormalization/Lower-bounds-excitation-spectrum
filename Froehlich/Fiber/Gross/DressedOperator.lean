module

public import Froehlich.Fiber.Gross.DressedPairing
public import Froehlich.Fiber.Gross.DressedBounds
public import MathPhys.Analysis.Operators.KatoRellich

/-!
# The dressed fiber operator has the full free domain

For a sufficiently large dressing cutoff, the explicit symmetric graph
perturbation has relative bound below one. Kato–Rellich therefore gives
a self-adjoint operator on exactly `D(H₀(P))`. The proved form pairing
identifies it with the independently constructed closed dressed form,
so this result identifies the complete operator domain and action.
-/

@[expose] public section

noncomputable section

open scoped NNReal InnerProductSpace

namespace Froehlich.Fiber.Gross

/-- The explicit Gross operator sum, on the entire free operator domain. -/
def dressingOperator (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (P : Fock.Momentum) :
    Fock.Space →ₗ.[ℂ] Fock.Space :=
  (freeHamiltonian P).perturb (dressingRestriction α K hK P)

@[simp] theorem dressingOperator_domain (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (P : Fock.Momentum) :
    (dressingOperator α K hK P).domain = (freeHamiltonian P).domain := rfl

@[simp] theorem dressingOperator_apply (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (P : Fock.Momentum)
    (u : (freeHamiltonian P).domain) :
    dressingOperator α K hK P u = freeHamiltonian P u + dressingRestriction α K hK P u := rfl

theorem dressingOperator_isSelfAdjoint (α : ℝ≥0) (K : ℝ) (hK : 0 < K)
    (hsmall : dressingGraphError α K < 1 / 2) (P : Fock.Momentum) :
    IsSelfAdjoint (dressingOperator α K hK P) := by
  apply (freeHamiltonian P).perturb_isSelfAdjoint (freeHamiltonian_isSelfAdjoint P)
    (dressingRestriction α K hK P) (dressingRestriction_symmetric α K hK P)
    (a := 1 / 4 + dressingGraphError α K) (b := dressingRemainder α K (1 / 4))
  · have h := dressingGraphError_nonneg α hK
    positivity
  · linarith
  · exact dressingRemainder_nonneg α hK (by norm_num)
  · exact dressingRestriction_relative_bound α K hK P (by norm_num)

/-- The form-associated operator is exactly the explicit self-adjoint sum on the free domain. -/
theorem closedDressing_associatedOperator (α : ℝ≥0) (K : ℝ) (hK : 0 < K)
    (hsmall : dressingGraphError α K < 1 / 2) (P : Fock.Momentum)
    (hg : Fock.KineticEnergy.dressingSize (Froehlich.Gross.momentumCoefficient α K hK) ≤ 1 / 4) :
    ((kineticEnergy P).closedDressing (cutoffL2 α K) (Froehlich.Gross.momentumCoefficient α K hK)
      (Froehlich.Gross.energyShift α K) hg).associatedOperator = dressingOperator α K hK P := by
  symm
  apply MathPhys.CoerciveForm.associatedOperator_eq_of_form_identity _ _
    (dressingOperator_isSelfAdjoint α K hK hsmall P)
  intro u
  change (freeHamiltonian P).domain at u
  refine ⟨graphEnergyInput P (graphCoordinates P u), ?_, ?_⟩
  · change energyEmbedding P (graphEnergyInput P (graphCoordinates P u)) = (u : Fock.Space)
    rw [graphEnergyInput_embedding, graphCoordinates_apply, graphEmbedding_right]
  · intro v
    rw [Fock.KineticEnergy.closedDressing_form]
    have h := dressingForm_graph_pairing α K hK P v (graphCoordinates P u)
    rw [graphInput_coordinates] at h
    exact h

theorem closedDressing_domain (α : ℝ≥0) (K : ℝ) (hK : 0 < K)
    (hsmall : dressingGraphError α K < 1 / 2) (P : Fock.Momentum)
    (hg : Fock.KineticEnergy.dressingSize (Froehlich.Gross.momentumCoefficient α K hK) ≤ 1 / 4) :
    ((kineticEnergy P).closedDressing (cutoffL2 α K) (Froehlich.Gross.momentumCoefficient α K hK)
      (Froehlich.Gross.energyShift α K) hg).associatedOperator.domain = (freeHamiltonian P).domain := by
  rw [closedDressing_associatedOperator α K hK hsmall P hg]
  rfl

end Froehlich.Fiber.Gross
