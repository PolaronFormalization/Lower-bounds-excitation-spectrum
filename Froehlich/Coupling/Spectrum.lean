module

public import Froehlich.Coupling.Fiber
public import Froehlich.Coupling.Full

/-!
# Spectral consequences of the signed coupling convention

The operator equivalences at `α=g²` preserve the complete real and complex
spectra, their resolvent sets, genuine operator-domain eigenvalues, and
the infimum of the real spectrum. In particular these quantities are
unchanged when the real interaction coefficient changes sign.
-/

@[expose] public section

noncomputable section

namespace Froehlich.Signed.Fiber

theorem complexSpectrum_eq (g : ℝ) (P : Fock.Momentum) :
    (hamiltonian g P).complexSpectrum =
      (Froehlich.Fiber.hamiltonian (coupling g) P).complexSpectrum := by
  rw [hamiltonian_eq, LinearPMap.complexSpectrum_unitaryConj]

theorem realSpectrum_eq (g : ℝ) (P : Fock.Momentum) :
    (hamiltonian g P).realSpectrum =
      (Froehlich.Fiber.hamiltonian (coupling g) P).realSpectrum := by
  rw [hamiltonian_eq, LinearPMap.realSpectrum_unitaryConj]

theorem complexResolventSet_eq (g : ℝ) (P : Fock.Momentum) :
    (hamiltonian g P).complexResolventSet =
      (Froehlich.Fiber.hamiltonian (coupling g) P).complexResolventSet := by
  rw [hamiltonian_eq, LinearPMap.complexResolventSet_unitaryConj]

theorem realResolventSet_eq (g : ℝ) (P : Fock.Momentum) :
    (hamiltonian g P).realResolventSet =
      (Froehlich.Fiber.hamiltonian (coupling g) P).realResolventSet := by
  rw [hamiltonian_eq, LinearPMap.realResolventSet_unitaryConj]

theorem hasEigenvalue_iff (g E : ℝ) (P : Fock.Momentum) :
    (hamiltonian g P).HasEigenvalue E ↔
      (Froehlich.Fiber.hamiltonian (coupling g) P).HasEigenvalue E := by
  rw [hamiltonian_eq, LinearPMap.hasEigenvalue_unitaryConj_iff]

theorem groundEnergy_eq (g : ℝ) (P : Fock.Momentum) :
    (hamiltonian g P).groundEnergy =
      (Froehlich.Fiber.hamiltonian (coupling g) P).groundEnergy := by
  rw [hamiltonian_eq, LinearPMap.groundEnergy_unitaryConj]

theorem realSpectrum_neg (g : ℝ) (P : Fock.Momentum) :
    (hamiltonian (-g) P).realSpectrum = (hamiltonian g P).realSpectrum := by
  rw [realSpectrum_eq, realSpectrum_eq, coupling_neg]

theorem hasEigenvalue_neg_iff (g E : ℝ) (P : Fock.Momentum) :
    (hamiltonian (-g) P).HasEigenvalue E ↔ (hamiltonian g P).HasEigenvalue E := by
  rw [hasEigenvalue_iff, hasEigenvalue_iff, coupling_neg]

theorem groundEnergy_neg (g : ℝ) (P : Fock.Momentum) :
    (hamiltonian (-g) P).groundEnergy = (hamiltonian g P).groundEnergy := by
  rw [groundEnergy_eq, groundEnergy_eq, coupling_neg]

end Froehlich.Signed.Fiber

namespace Froehlich.Signed.Full

theorem complexSpectrum_eq (g : ℝ) :
    (hamiltonian g).complexSpectrum = (Froehlich.Full.hamiltonian (coupling g)).complexSpectrum := by
  rw [hamiltonian_eq, LinearPMap.complexSpectrum_unitaryConj]

theorem realSpectrum_eq (g : ℝ) :
    (hamiltonian g).realSpectrum = (Froehlich.Full.hamiltonian (coupling g)).realSpectrum := by
  rw [hamiltonian_eq, LinearPMap.realSpectrum_unitaryConj]

theorem complexResolventSet_eq (g : ℝ) :
    (hamiltonian g).complexResolventSet =
      (Froehlich.Full.hamiltonian (coupling g)).complexResolventSet := by
  rw [hamiltonian_eq, LinearPMap.complexResolventSet_unitaryConj]

theorem realResolventSet_eq (g : ℝ) :
    (hamiltonian g).realResolventSet =
      (Froehlich.Full.hamiltonian (coupling g)).realResolventSet := by
  rw [hamiltonian_eq, LinearPMap.realResolventSet_unitaryConj]

theorem hasEigenvalue_iff (g E : ℝ) :
    (hamiltonian g).HasEigenvalue E ↔ (Froehlich.Full.hamiltonian (coupling g)).HasEigenvalue E := by
  rw [hamiltonian_eq, LinearPMap.hasEigenvalue_unitaryConj_iff]

theorem groundEnergy_eq (g : ℝ) :
    (hamiltonian g).groundEnergy = (Froehlich.Full.hamiltonian (coupling g)).groundEnergy := by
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

end Froehlich.Signed.Full
