module

public import MathPhys.QFT.Fock.NumberCoordinates
public import MathPhys.QFT.Fock.NumberGraph

/-!
# Number cutoffs in the exact graph domains

Finite-particle truncations lie in the number operator domain. On a
number-root input they also converge in the full shifted root norm,
because truncation commutes with the sector weights. These complete
coordinates are the domain topology used to pass field identities to limits.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Fock

/-- A finite-particle truncation viewed in the maximal number domain. -/
def cutoffNumberInput (R : ℕ) (u : Space) : number.domain :=
  ⟨cutoff R u,finiteParticle_le_number_domain (cutoff_mem_finiteParticle R u)⟩

@[simp] theorem cutoffNumberInput_coe (R : ℕ) (u : Space) :
    (cutoffNumberInput R u : Space) = cutoff R u := rfl

/-- Number-root input for the same finite-particle vector. -/
def cutoffRoot (R : ℕ) (u : Space) : NumberRoot := numberRootInput (cutoffNumberInput R u)

@[simp] theorem cutoffRoot_coe (R : ℕ) (u : Space) :
    (cutoffRoot R u : Space) = cutoff R u := numberRootInput_coe _

theorem numberRootCoordinates_cutoff (R : ℕ) (u : NumberRoot) :
    numberRootCoordinates (cutoffRoot R u) = cutoff R (numberRootCoordinates u) := by
  apply lp.ext
  funext n
  change shiftedNumberPower (1 / 2) (shiftedRootInput (cutoffRoot R u)) n = _
  rw [shiftedRoot_apply,shiftedRootInput_coe,cutoffRoot_coe,cutoff_apply,cutoff_apply]
  change (Real.sqrt (n+1 : ℕ) : ℂ) • (if n ≤ R then (u : Space) n else 0) =
    if n ≤ R then shiftedNumberPower (1 / 2) (shiftedRootInput u) n else 0
  rw [shiftedRoot_apply]
  split_ifs <;> simp only [shiftedRootInput_coe,smul_zero]

theorem cutoffRoot_coordinates_tendsto (u : NumberRoot) :
    Tendsto (fun R => numberRootCoordinates (cutoffRoot R u)) atTop
      (𝓝 (numberRootCoordinates u)) := by
  simp_rw [numberRootCoordinates_cutoff]
  exact cutoff_tendsto _

end Fock
