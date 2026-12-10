module

public import MathPhys.QFT.Fock.Sectors
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Tactic.NormNum

/-!
# Bosonic Fock space

The Fock space is the Hilbert direct sum of the symmetric particle sectors.
The squared norm and inner product are the sums of their sectorwise counterparts.
The vacuum sector is scalar and the positive sectors have the inherited
L² normalization; no factorial is placed in the direct-sum norm.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace ENNReal

namespace Fock

/-- Bosonic Fock space over the three-dimensional one-particle momentum space. -/
abbrev Space : Type := lp Sector 2

/-- The inner product is the sum of sector inner products. -/
theorem inner_eq_tsum (u v : Space) : ⟪u, v⟫_ℂ = ∑' n, ⟪u n, v n⟫_ℂ :=
  lp.inner_eq_tsum u v

/-- The square norm is the sum of the squared sector norms. -/
theorem norm_sq_eq_tsum (u : Space) : ‖u‖ ^ 2 = ∑' n, ‖u n‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (show 0 < (2 : ℝ≥0∞).toReal by norm_num) u
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

end Fock
