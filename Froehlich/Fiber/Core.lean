module

public import Froehlich.Fiber.Free
public import MathPhys.QFT.Fock.FiniteParticle
public import MathPhys.Analysis.Operators.Core

/-!
# A finite-sector core for the free fiber Hamiltonian

Particle-number truncation preserves the maximal free graph and truncates
its action by the same projection. Both graph coordinates converge. Thus
finite-particle vectors that belong to the free operator domain form a
core. The domain condition retains the required momentum integrability
inside each surviving sector.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Froehlich.Fiber

/-- The finite-particle part of the actual maximal free operator domain. -/
def freeCore (P : Fock.Momentum) : Submodule ℂ Fock.Space :=
  Fock.finiteParticle ⊓ (freeHamiltonian P).domain

theorem freeHamiltonian_cutoff_graph (P : Fock.Momentum) (m : ℕ)
    (u : (freeHamiltonian P).domain) :
    (Fock.cutoff m u, Fock.cutoff m (freeHamiltonian P u)) ∈ (freeHamiltonian P).graph := by
  apply (freeHamiltonian_graph_iff P _ _).mpr
  intro n
  by_cases hn : n ≤ m
  · simpa only [Fock.cutoff_apply, ite_eq_left hn] using freeHamiltonian_ae P u n
  · have hz := (freeHamiltonian_graph_iff P 0 0).mp
      (show (0, 0) ∈ (freeHamiltonian P).graph from Submodule.zero_mem _) n
    simpa only [Fock.cutoff_apply, ite_eq_right hn, lp.coeFn_zero, Pi.zero_apply] using hz

theorem cutoff_mem_freeDomain (P : Fock.Momentum) (m : ℕ) (u : (freeHamiltonian P).domain) :
    Fock.cutoff m u ∈ (freeHamiltonian P).domain :=
  (freeHamiltonian P).mem_domain_of_mem_graph (freeHamiltonian_cutoff_graph P m u)

theorem freeHamiltonian_cutoff (P : Fock.Momentum) (m : ℕ) (u : (freeHamiltonian P).domain) :
    freeHamiltonian P ⟨Fock.cutoff m u, cutoff_mem_freeDomain P m u⟩ =
      Fock.cutoff m (freeHamiltonian P u) :=
  (freeHamiltonian P).mem_graph_snd_inj
    ((freeHamiltonian P).mem_graph ⟨Fock.cutoff m u, cutoff_mem_freeDomain P m u⟩)
    (freeHamiltonian_cutoff_graph P m u) rfl

/-- Finite-sector vectors in the maximal free domain determine the whole free graph. -/
theorem freeHamiltonian_hasCore (P : Fock.Momentum) : (freeHamiltonian P).HasCore (freeCore P) := by
  apply LinearPMap.hasCore_of_approximation _ (freeHamiltonian_isClosed P) _ inf_le_right
  intro u
  refine ⟨fun m => ⟨Fock.cutoff m u, cutoff_mem_freeDomain P m u⟩,
    fun m => ⟨Fock.cutoff_mem_finiteParticle m u, cutoff_mem_freeDomain P m u⟩,
    Fock.cutoff_tendsto u, ?_⟩
  simpa only [freeHamiltonian_cutoff] using Fock.cutoff_tendsto (freeHamiltonian P u)

end Froehlich.Fiber
