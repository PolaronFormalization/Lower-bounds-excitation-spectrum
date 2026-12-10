module

public import Froehlich.Fiber.Hamiltonian
public import MathPhys.Analysis.Spectral.LowerBound

/-!
# Basic spectral bounds for the interacting fibers

Self-adjointness confines the complex spectrum to the real axis. The
proved uniform quadratic lower bound is also a bound for every spectral
point, and every smaller real parameter admits a genuine bounded
two-sided resolvent. No ground-state existence is assumed or asserted.
-/

@[expose] public section

open scoped NNReal

namespace Froehlich.Fiber

theorem complexSpectrum_eq_real (α : ℝ≥0) (P : Fock.Momentum) :
    (hamiltonian α P).complexSpectrum =
      Complex.ofReal '' (hamiltonian α P).realSpectrum :=
  (hamiltonian α P).complexSpectrum_eq_image (hamiltonian_isSelfAdjoint α P)

theorem below_mem_resolventSet (α : ℝ≥0) (P : Fock.Momentum) {e : ℝ}
    (he : e < -(Interaction.remainder α + 1)) :
    e ∈ (hamiltonian α P).realResolventSet :=
  (hamiltonian α P).below_mem_resolventSet (hamiltonian_isSelfAdjoint α P)
    (hamiltonian_lower_bound α P) he

theorem realSpectrum_lower_bound (α : ℝ≥0) (P : Fock.Momentum) {e : ℝ}
    (he : e ∈ (hamiltonian α P).realSpectrum) : -(Interaction.remainder α + 1) ≤ e :=
  (hamiltonian α P).realSpectrum_lower_bound (hamiltonian_isSelfAdjoint α P)
    (hamiltonian_lower_bound α P) he

theorem realSpectrum_bddBelow (α : ℝ≥0) (P : Fock.Momentum) :
    BddBelow (hamiltonian α P).realSpectrum :=
  (hamiltonian α P).realSpectrum_bddBelow (hamiltonian_isSelfAdjoint α P)
    (hamiltonian_lower_bound α P)

end Froehlich.Fiber
