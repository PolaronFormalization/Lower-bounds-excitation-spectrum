module

public import Froehlich.Full.Gross.Hamiltonian
public import Froehlich.Full.Position.Gross.Core
public import MathPhys.QFT.ParticleField.Momentum.Core

/-!
# Cores in electron momentum

The dressed Hamiltonian has exactly the same graph cores as the maximal
free operator. In particular its finite-particle free-domain subspace is
a core. The inverse Gross image of this concrete core determines the
entire interacting Hamiltonian, including graph closure.
-/

@[expose] public section

noncomputable section

open scoped NNReal

namespace Froehlich.Full.Gross

open ParticleField (Space EnergySpace)
open ParticleField.Momentum

/-- The free and dressed operators have exactly the same graph cores. -/
theorem hamiltonian_hasCore_iff (α : ℝ≥0) (C : Submodule ℂ Space) :
    (hamiltonian α).HasCore C ↔ freeHamiltonian.HasCore C := by
  let D := C.map (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm.toLinearMap
  have hD : D.map (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).toLinearMap = C := by
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      change (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space) ((MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm z) ∈ C
      rw [(MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).apply_symm_apply]
      exact hz
    · intro hx
      exact ⟨(MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm x, ⟨x, hx, rfl⟩, (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).apply_symm_apply x⟩
  rw [hamiltonian, freeHamiltonian_eq_fourier, ← hD]
  rw [LinearPMap.hasCore_unitaryConj_iff _
      (Position.Gross.hamiltonian_isSelfAdjoint α).isClosed,
    LinearPMap.hasCore_unitaryConj_iff _ ParticleField.freeHamiltonian_isClosed]
  exact Position.Gross.hamiltonian_hasCore_iff α D

theorem hamiltonian_hasCore (α : ℝ≥0) :
    (hamiltonian α).HasCore ParticleField.Momentum.freeCore :=
  (hamiltonian_hasCore_iff α _).mpr ParticleField.Momentum.freeHamiltonian_hasCore

/-- Inverse Gross image of the finite-particle part of the actual free domain. -/
def core (α : ℝ≥0) : Submodule ℂ Space :=
  ParticleField.Momentum.freeCore.map (transform α).symm.toLinearMap

/-- This concrete subspace determines the full singular graph. -/
theorem interacting_hasCore (α : ℝ≥0) :
    (Froehlich.Full.hamiltonian α).HasCore (core α) := by
  have hc := (hamiltonian_hasCore α).unitaryConj (hamiltonian_isClosed α)
    (transform α).symm
  rw [← transform_hamiltonian, LinearPMap.unitaryConj_symm] at hc
  exact hc

end Froehlich.Full.Gross
