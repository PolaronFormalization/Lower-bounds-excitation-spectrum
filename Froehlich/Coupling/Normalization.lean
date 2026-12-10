module

public import Froehlich.Coupling.Spectrum
public import Froehlich.Fiber.Zero
public import Froehlich.Full.Zero

/-!
# Nonnegative and zero signed coupling

For `g≥0`, the signed model equals the canonical model at `α=g²`
without a change of coordinates. At `g=0`, this is the independently
constructed maximal free Hamiltonian. These are equalities of entire
unbounded operators, so their domains agree as well.
-/

@[expose] public section

noncomputable section

namespace Froehlich.Signed.Fiber

theorem hamiltonian_of_nonneg (g : ℝ) (hg : 0 ≤ g) (P : Fock.Momentum) :
    hamiltonian g P = Froehlich.Fiber.hamiltonian (coupling g) P := by
  apply LinearPMap.eq_of_eq_graph
  apply Submodule.ext
  intro p
  rw [hamiltonian_graph_unitary]
  simp [unitary, hg]

@[simp] theorem hamiltonian_zero (P : Fock.Momentum) :
    hamiltonian 0 P = Froehlich.Fiber.freeHamiltonian P := by
  rw [hamiltonian_of_nonneg 0 le_rfl, coupling_zero, Froehlich.Fiber.hamiltonian_zero]

end Froehlich.Signed.Fiber

namespace Froehlich.Signed.Full

theorem hamiltonian_of_nonneg (g : ℝ) (hg : 0 ≤ g) :
    hamiltonian g = Froehlich.Full.hamiltonian (coupling g) := by
  apply LinearPMap.eq_of_eq_graph
  apply Submodule.ext
  intro p
  rw [hamiltonian_graph_unitary]
  simp [unitary, hg]

@[simp] theorem hamiltonian_zero : hamiltonian 0 = ParticleField.Momentum.freeHamiltonian := by
  rw [hamiltonian_of_nonneg 0 le_rfl, coupling_zero, Froehlich.Full.hamiltonian_zero]

end Froehlich.Signed.Full
