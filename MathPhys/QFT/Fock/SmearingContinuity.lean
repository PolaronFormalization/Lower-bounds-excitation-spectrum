module

public import MathPhys.QFT.Fock.EnergyFieldLinearity

/-!
# Norm continuity in field coefficients

On a kinetic-energy domain, creation and annihilation depend Lipschitz
continuously on the one-particle coefficient in operator norm. The
number estimates give Lipschitz constant one in normalized energy
coordinates. These bounds also apply to the pure number form domain.
-/

@[expose] public section

noncomputable section

namespace Fock.KineticEnergy

variable {Q ι : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [Fintype ι]
variable (d : KineticEnergy Q ι)

theorem creationMap_coefficient_norm (f : OneParticleSpace) : ‖d.creationMap f‖ ≤ ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro u
  exact (d.creationMap_bound f u).trans
    (mul_le_mul_of_nonneg_left (d.shiftedRoot_norm_le u) (norm_nonneg _))

theorem annihilationMap_coefficient_norm (f : OneParticleSpace) : ‖d.annihilationMap f‖ ≤ ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro u
  exact (d.annihilationMap_bound f u).trans
    (mul_le_mul_of_nonneg_left ((d.numberRoot_norm_le u).trans (d.shiftedRoot_norm_le u))
      (norm_nonneg _))

theorem creationMap_coefficient_lipschitz : LipschitzWith 1 d.creationMap := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← d.creationMap_sub]
  exact d.creationMap_coefficient_norm (f - g)

theorem annihilationMap_coefficient_lipschitz : LipschitzWith 1 d.annihilationMap := by
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← d.annihilationMap_sub]
  exact d.annihilationMap_coefficient_norm (f - g)

end Fock.KineticEnergy
