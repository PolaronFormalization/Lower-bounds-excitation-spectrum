module

public import Froehlich.Coupling.Position
public import Froehlich.Full.Position.Zero
public import MathPhys.Analysis.Spectral.Unitary

/-!
# Signed coupling in the position realization

The position realization retains the exact signed-coupling consequences:
complete spectra, resolvent sets, eigenvalues and ground energy agree
with the canonical position operator at `α=g²`. Nonnegative `g` gives
operator equality, and zero coupling gives the independent free operator.
-/

@[expose] public section

noncomputable section

namespace Froehlich.Signed.Full.Position

theorem complexSpectrum_eq (g : ℝ) :
    (hamiltonian g).complexSpectrum = (Froehlich.Full.Position.hamiltonian (coupling g)).complexSpectrum := by
  rw [hamiltonian_eq, LinearPMap.complexSpectrum_unitaryConj]

theorem realSpectrum_eq (g : ℝ) :
    (hamiltonian g).realSpectrum = (Froehlich.Full.Position.hamiltonian (coupling g)).realSpectrum := by
  rw [hamiltonian_eq, LinearPMap.realSpectrum_unitaryConj]

theorem complexResolventSet_eq (g : ℝ) :
    (hamiltonian g).complexResolventSet =
      (Froehlich.Full.Position.hamiltonian (coupling g)).complexResolventSet := by
  rw [hamiltonian_eq, LinearPMap.complexResolventSet_unitaryConj]

theorem realResolventSet_eq (g : ℝ) :
    (hamiltonian g).realResolventSet =
      (Froehlich.Full.Position.hamiltonian (coupling g)).realResolventSet := by
  rw [hamiltonian_eq, LinearPMap.realResolventSet_unitaryConj]

theorem hasEigenvalue_iff (g E : ℝ) :
    (hamiltonian g).HasEigenvalue E ↔ (Froehlich.Full.Position.hamiltonian (coupling g)).HasEigenvalue E := by
  rw [hamiltonian_eq, LinearPMap.hasEigenvalue_unitaryConj_iff]

theorem groundEnergy_eq (g : ℝ) :
    (hamiltonian g).groundEnergy = (Froehlich.Full.Position.hamiltonian (coupling g)).groundEnergy := by
  rw [hamiltonian_eq, LinearPMap.groundEnergy_unitaryConj]

theorem realSpectrum_neg (g : ℝ) :
    (hamiltonian (-g)).realSpectrum = (hamiltonian g).realSpectrum := by
  rw [realSpectrum_eq, realSpectrum_eq, coupling_neg]

theorem hasEigenvalue_neg_iff (g E : ℝ) :
    (hamiltonian (-g)).HasEigenvalue E ↔ (hamiltonian g).HasEigenvalue E := by
  rw [hasEigenvalue_iff, hasEigenvalue_iff, coupling_neg]

theorem groundEnergy_neg (g : ℝ) :
    (hamiltonian (-g)).groundEnergy = (hamiltonian g).groundEnergy := by
  rw [groundEnergy_eq, groundEnergy_eq, coupling_neg]

end Froehlich.Signed.Full.Position

namespace Froehlich.Signed.Full.Position

theorem hamiltonian_of_nonneg (g : ℝ) (hg : 0 ≤ g) :
    hamiltonian g = Froehlich.Full.Position.hamiltonian (coupling g) := by
  apply LinearPMap.eq_of_eq_graph
  apply Submodule.ext
  intro p
  rw [hamiltonian_graph_unitary]
  simp [unitary, hg]

@[simp] theorem hamiltonian_zero : hamiltonian 0 = ParticleField.freeHamiltonian := by
  rw [hamiltonian_of_nonneg 0 le_rfl, coupling_zero, Froehlich.Full.Position.hamiltonian_zero]

end Froehlich.Signed.Full.Position
