module

public import Froehlich.Full.Position.Hamiltonian
public import MathPhys.Analysis.Spectral.LowerBound

/-!
# Basic spectral bounds for the physical Hamiltonian

The independently defined full Hamiltonian has real spectrum, bounded
below by the proved uniform energy bound. Below that bound the actual
physical operator has a bounded two-sided resolvent. These conclusions
use its proved self-adjointness and quadratic estimate.
-/

@[expose] public section

open scoped NNReal

namespace Froehlich.Full.Position

theorem complexSpectrum_eq_real (α : ℝ≥0) :
    (hamiltonian α).complexSpectrum = Complex.ofReal '' (hamiltonian α).realSpectrum :=
  (hamiltonian α).complexSpectrum_eq_image (hamiltonian_isSelfAdjoint α)

theorem below_mem_resolventSet (α : ℝ≥0) {e : ℝ}
    (he : e < -(Interaction.remainder α + 1)) : e ∈ (hamiltonian α).realResolventSet :=
  (hamiltonian α).below_mem_resolventSet (hamiltonian_isSelfAdjoint α)
    (hamiltonian_lower_bound α) he

theorem realSpectrum_lower_bound (α : ℝ≥0) {e : ℝ}
    (he : e ∈ (hamiltonian α).realSpectrum) : -(Interaction.remainder α + 1) ≤ e :=
  (hamiltonian α).realSpectrum_lower_bound (hamiltonian_isSelfAdjoint α)
    (hamiltonian_lower_bound α) he

theorem realSpectrum_bddBelow (α : ℝ≥0) : BddBelow (hamiltonian α).realSpectrum :=
  (hamiltonian α).realSpectrum_bddBelow (hamiltonian_isSelfAdjoint α) (hamiltonian_lower_bound α)

end Froehlich.Full.Position
