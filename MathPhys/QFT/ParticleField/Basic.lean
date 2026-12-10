module

public import MathPhys.QFT.Fock.Basic

/-!
# Particle-field Hilbert spaces

The full Hilbert space consists of square-integrable Fock-valued functions
of the particle position. The sector representation instead takes the
Hilbert direct sum of the sector-valued L² spaces. This file defines both
spaces; it does not assert their unitary equivalence without proof.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace ParticleField

/-- The physical Hilbert space of a particle and a bosonic field. -/
abbrev Space : Type := MathPhys.L2 Fock.Momentum Fock.Space volume

/-- The full-space `n`-boson sector. -/
abbrev Sector (n : ℕ) : Type := MathPhys.L2 Fock.Momentum (Fock.Sector n) volume

/-- The Hilbert direct sum of the full-space sectors. -/
abbrev SectorSum : Type := lp Sector 2

end ParticleField
