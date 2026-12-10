module

public import MathPhys.QFT.ParticleField.Free
public import MathPhys.QFT.ParticleField.FiniteParticle
public import MathPhys.Analysis.Operators.Core

/-!
# A finite-sector core of the physical free Hamiltonian

Particle-number cutoffs preserve the maximal graph of `p²+N` and commute
with its action. Therefore finite-particle vectors in the actual free
operator domain form a core. The particle-momentum integrability required
by the free domain remains part of this subspace.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace ParticleField

/-- The finite-particle subspace intersected with the full free operator domain. -/
def freeCore : Submodule ℂ Space := finiteParticle ⊓ freeHamiltonian.domain

theorem freeHamiltonian_cutoff_graph (m : ℕ) (u : freeHamiltonian.domain) :
    (cutoff m u, cutoff m (freeHamiltonian u)) ∈ freeHamiltonian.graph := by
  apply (freeHamiltonian_graph_iff _ _).mpr
  rw [physicalFourier_cutoff, physicalFourier_cutoff]
  filter_upwards [(freeHamiltonian_graph_iff _ _).mp (freeHamiltonian.mem_graph u),
    cutoff_ae m (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space u),
    cutoff_ae m (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space (freeHamiltonian u))]
    with p hp hu hv
  intro n
  rw [hu, hv, Fock.cutoff_apply, Fock.cutoff_apply]
  by_cases hn : n ≤ m
  · simpa only [ite_eq_left hn] using hp n
  · simp only [ite_eq_right hn, smul_zero]

theorem cutoff_mem_freeDomain (m : ℕ) (u : freeHamiltonian.domain) :
    cutoff m u ∈ freeHamiltonian.domain :=
  freeHamiltonian.mem_domain_of_mem_graph (freeHamiltonian_cutoff_graph m u)

theorem freeHamiltonian_cutoff (m : ℕ) (u : freeHamiltonian.domain) :
    freeHamiltonian ⟨cutoff m u, cutoff_mem_freeDomain m u⟩ = cutoff m (freeHamiltonian u) :=
  freeHamiltonian.mem_graph_snd_inj
    (freeHamiltonian.mem_graph ⟨cutoff m u, cutoff_mem_freeDomain m u⟩)
    (freeHamiltonian_cutoff_graph m u) rfl

/-- Finite-sector vectors in the physical free domain determine the entire free graph. -/
theorem freeHamiltonian_hasCore : freeHamiltonian.HasCore freeCore := by
  apply LinearPMap.hasCore_of_approximation _ freeHamiltonian_isClosed _ inf_le_right
  intro u
  refine ⟨fun m => ⟨cutoff m u, cutoff_mem_freeDomain m u⟩,
    fun m => ⟨cutoff_mem_finiteParticle m u, cutoff_mem_freeDomain m u⟩,
    cutoff_tendsto u, ?_⟩
  simpa only [freeHamiltonian_cutoff] using cutoff_tendsto (freeHamiltonian u)

end ParticleField
