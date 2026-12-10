module

public import Froehlich.Fiber.Core
public import Froehlich.Fiber.Gross.Hamiltonian
public import MathPhys.Analysis.Operators.CorePerturbation
public import MathPhys.Analysis.Operators.CoreUnitary

/-!
# Operator cores in the Gross representation

The dressed Hamiltonian and the free Hamiltonian have the same cores by
their proved relative bound. In particular, finite-particle vectors in
the maximal free domain form a dressed core. Applying the inverse Gross
unitary gives a core of the independently constructed singular Hamiltonian.
-/

@[expose] public section

noncomputable section

open scoped NNReal

namespace Froehlich.Fiber.Gross

/-- The free and dressed operators have exactly the same cores. -/
theorem hamiltonian_hasCore_iff (α : ℝ≥0) (P : Fock.Momentum) (C : Submodule ℂ Fock.Space) :
    (hamiltonian α P).HasCore C ↔ (freeHamiltonian P).HasCore C := by
  rw [hamiltonian_eq_sum]
  apply LinearPMap.hasCore_perturb_iff (freeHamiltonian P) (freeHamiltonian_isClosed P)
    (dressingRestriction α (cutoff α) (cutoff_pos α) P)
    (dressingOperator_isSelfAdjoint α (cutoff α) (cutoff_pos α) (cutoff_graph_small α) P).isClosed
    (a := 1 / 4 + dressingGraphError α (cutoff α))
    (b := dressingRemainder α (cutoff α) (1 / 4))
  · linarith [cutoff_graph_small α]
  · exact dressingRemainder_nonneg α (cutoff_pos α) (by norm_num)
  · exact dressingRestriction_relative_bound α (cutoff α) (cutoff_pos α) P (by norm_num)

theorem hamiltonian_hasCore (α : ℝ≥0) (P : Fock.Momentum) :
    (hamiltonian α P).HasCore (freeCore P) :=
  (hamiltonian_hasCore_iff α P (freeCore P)).mpr (freeHamiltonian_hasCore P)

/-- The inverse Gross image of the finite-sector free operator core. -/
def core (α : ℝ≥0) (P : Fock.Momentum) : Submodule ℂ Fock.Space :=
  (freeCore P).map (transform α).symm.toLinearMap

/-- The explicit transported subspace determines the entire original interacting graph. -/
theorem interacting_hasCore (α : ℝ≥0) (P : Fock.Momentum) :
    (Froehlich.Fiber.hamiltonian α P).HasCore (core α P) := by
  have hc := (hamiltonian_hasCore α P).unitaryConj (hamiltonian_isSelfAdjoint α P).isClosed
    (transform α).symm
  rw [← transform_hamiltonian, LinearPMap.unitaryConj_symm] at hc
  exact hc

end Froehlich.Fiber.Gross
