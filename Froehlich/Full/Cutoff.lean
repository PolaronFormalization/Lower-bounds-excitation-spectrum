module

public import Froehlich.Full.Hamiltonian

/-!
# Full Hamiltonians with ultraviolet cutoff

The full finite-cutoff Hamiltonian is associated with the free momentum
form plus the ordinary creation-and-annihilation field. Its operator sum
and exact free domain are proved in `Full.CutoffDomain`.
-/

@[expose] public section

noncomputable section

open scoped NNReal

namespace Froehlich.Full

open ParticleField (Space EnergySpace)
open ParticleField.Momentum

/-- The full cutoff Hamiltonian in electron momentum. -/
def cutoffHamiltonian (α : ℝ≥0) (Λ : ℝ) : Space →ₗ.[ℂ] Space :=
  (cutoffForm α Λ).associatedOperator

theorem cutoffHamiltonian_isSelfAdjoint (α : ℝ≥0) (Λ : ℝ) :
    IsSelfAdjoint (cutoffHamiltonian α Λ) :=
  (cutoffForm α Λ).associatedOperator_isSelfAdjoint

theorem cutoffHamiltonian_isClosed (α : ℝ≥0) (Λ : ℝ) :
    (cutoffHamiltonian α Λ).IsClosed :=
  (cutoffForm α Λ).associatedOperator_isClosed

/-- The cutoff resolvent at the same spectral parameter as the singular operator. -/
def cutoffResolvent (α : ℝ≥0) (Λ : ℝ) : Space →L[ℂ] Space :=
  (cutoffForm α Λ).resolvent

theorem cutoff_isResolvent (α : ℝ≥0) (Λ : ℝ) :
    (cutoffHamiltonian α Λ).IsResolvent
      (-((Interaction.remainder α + 1 : ℝ) : ℂ)) (cutoffResolvent α Λ) :=
  (cutoffForm α Λ).isResolvent

end Froehlich.Full
