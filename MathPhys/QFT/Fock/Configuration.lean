module

public import MathPhys.Analysis.Measure.L2
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Bosonic configurations

We use momentum coordinates in three-dimensional Euclidean space, with
Lebesgue measure. The `n`-particle configuration space is the `n`-fold
product of this space, without specifying any interaction.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace Fock

/-- Three-dimensional one-particle momentum space. -/
abbrev Momentum := EuclideanSpace ℝ (Fin 3)

/-- Momentum configurations of `n` bosons. -/
abbrev Configuration (n : ℕ) := Fin n → Momentum

/-- Product Lebesgue measure on the configuration space. -/
def sectorMeasure (n : ℕ) : Measure (Configuration n) :=
  Measure.pi (fun _ : Fin n => (volume : Measure Momentum))

instance (n : ℕ) : SigmaFinite (sectorMeasure n) := by
  unfold sectorMeasure
  infer_instance

/-- The one-particle Hilbert space. -/
abbrev OneParticleSpace := MathPhys.L2 Momentum ℂ volume

/-- The full, not yet symmetrized, square-integrable `n`-particle sector. -/
abbrev AmbientSector (n : ℕ) := MathPhys.L2 (Configuration n) ℂ (sectorMeasure n)

end Fock
