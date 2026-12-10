module

public import Froehlich.DirectIntegral.Gross.Representation
public import MathPhys.Analysis.Operators.CorePerturbation

/-!
# Cores of the integrated dressed operator

The uniform relative bound makes the free and dressed total-momentum
operators have exactly the same graph cores.
-/

@[expose] public section

noncomputable section

open scoped NNReal

namespace Froehlich.DirectIntegral.Gross

theorem hamiltonian_hasCore_iff (α : ℝ≥0) (C : Submodule ℂ ParticleField.Space) :
    (hamiltonian α).HasCore C ↔ DirectIntegral.freeHamiltonian.HasCore C := by
  apply LinearPMap.hasCore_perturb_iff DirectIntegral.freeHamiltonian
    DirectIntegral.freeHamiltonian_isSelfAdjoint.isClosed (dressingRestriction α)
    (hamiltonian_isSelfAdjoint α).isClosed
    (a := 1 / 4 + Fiber.Gross.dressingGraphError α (Fiber.Gross.cutoff α))
    (b := Fiber.Gross.dressingRemainder α (Fiber.Gross.cutoff α) (1 / 4))
  · linarith [Fiber.Gross.cutoff_graph_small α]
  · exact Fiber.Gross.dressingRemainder_nonneg α (Fiber.Gross.cutoff_pos α) (by norm_num)
  · exact dressingRestriction_relative_bound α (by norm_num)

end Froehlich.DirectIntegral.Gross
