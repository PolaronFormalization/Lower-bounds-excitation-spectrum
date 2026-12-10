module

public import Froehlich.Fiber.WeightContinuity

/-!
# Continuous fiber actions in common energy coordinates

Every fiber energy space is a named copy of the same Fock space. In these
common coordinates the physical embedding, shifted momentum components
and square-root number action vary in operator norm with the total
momentum. Uniform coefficient estimates lift first to each particle
sector and then to the full Hilbert sum.
-/

@[expose] public section

noncomputable section

namespace Froehlich.Fiber

theorem sectorEnergyEmbedding_sub_norm_le (P Q : Fock.Momentum) (n : ℕ) :
    ‖sectorEnergyEmbedding P n - sectorEnergyEmbedding Q n‖ ≤ ‖P - Q‖ :=
  Fock.sectorMultiplier_sub_norm_le n _ _ _ _ _ _ _ _ (norm_nonneg _)
    (reciprocalWeight_sub_le P Q n)

theorem energyEmbedding_sub_norm_le (P Q : Fock.Momentum) :
    ‖(show Fock.Space →L[ℂ] Fock.Space from energyEmbedding P) -
      (show Fock.Space →L[ℂ] Fock.Space from energyEmbedding Q)‖ ≤ ‖P - Q‖ := by
  change ‖lp.diagonalMap (sectorEnergyEmbedding P) zero_le_one (sectorEnergyEmbedding_norm P) -
    lp.diagonalMap (sectorEnergyEmbedding Q) zero_le_one (sectorEnergyEmbedding_norm Q)‖ ≤ ‖P - Q‖
  exact lp.diagonalMap_sub_norm_le _ _ _ _ _ _ (norm_nonneg _)
    (sectorEnergyEmbedding_sub_norm_le P Q)

theorem energyEmbedding_lipschitz :
    LipschitzWith (β := Fock.Space →L[ℂ] Fock.Space) 1 energyEmbedding := by
  apply LipschitzWith.of_dist_le_mul
  intro P Q
  exact (dist_eq_norm
    (show Fock.Space →L[ℂ] Fock.Space from energyEmbedding P)
    (show Fock.Space →L[ℂ] Fock.Space from energyEmbedding Q)).trans_le
      (by simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using energyEmbedding_sub_norm_le P Q)

theorem energyEmbedding_continuous :
    Continuous (Y := Fock.Space →L[ℂ] Fock.Space) energyEmbedding :=
  energyEmbedding_lipschitz.continuous

theorem kineticSector_sub_norm_le (P Q : Fock.Momentum) (j : Fin 3) (n : ℕ) :
    ‖kineticSector P j n - kineticSector Q j n‖ ≤ 2 * ‖P - Q‖ := by
  apply Fock.sectorMultiplier_sub_norm_le n _ _ _ _ _ _ _ _ (by positivity)
  intro k
  simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using
    kineticRatio_sub_le P Q j n k

theorem kinetic_sub_norm_le (P Q : Fock.Momentum) (j : Fin 3) :
    ‖(show Fock.Space →L[ℂ] Fock.Space from kinetic P j) -
      (show Fock.Space →L[ℂ] Fock.Space from kinetic Q j)‖ ≤ 2 * ‖P - Q‖ := by
  change ‖lp.diagonalMap (kineticSector P j) zero_le_one (kineticSector_norm P j) -
    lp.diagonalMap (kineticSector Q j) zero_le_one (kineticSector_norm Q j)‖ ≤ 2 * ‖P - Q‖
  exact lp.diagonalMap_sub_norm_le _ _ _ _ _ _ (by positivity)
    (kineticSector_sub_norm_le P Q j)

theorem kinetic_lipschitz (j : Fin 3) :
    LipschitzWith (β := Fock.Space →L[ℂ] Fock.Space) 2 (fun P => kinetic P j) := by
  apply LipschitzWith.of_dist_le_mul
  intro P Q
  exact (dist_eq_norm
    (show Fock.Space →L[ℂ] Fock.Space from kinetic P j)
    (show Fock.Space →L[ℂ] Fock.Space from kinetic Q j)).trans_le
      (by simpa only [dist_eq_norm, NNReal.coe_ofNat] using kinetic_sub_norm_le P Q j)

theorem kinetic_continuous (j : Fin 3) :
    Continuous (Y := Fock.Space →L[ℂ] Fock.Space) (fun P => kinetic P j) :=
  (kinetic_lipschitz j).continuous

theorem numberSector_sub_norm_le (P Q : Fock.Momentum) (n : ℕ) :
    ‖numberSector P n - numberSector Q n‖ ≤ ‖P - Q‖ := by
  apply Fock.sectorMultiplier_sub_norm_le n _ _ _ _ _ _ _ _ (norm_nonneg _)
  intro k
  simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using
    numberRatio_sub_le P Q n k

theorem numberAction_sub_norm_le (P Q : Fock.Momentum) :
    ‖(show Fock.Space →L[ℂ] Fock.Space from numberAction P) -
      (show Fock.Space →L[ℂ] Fock.Space from numberAction Q)‖ ≤ ‖P - Q‖ := by
  change ‖lp.diagonalMap (numberSector P) zero_le_one (numberSector_norm P) -
    lp.diagonalMap (numberSector Q) zero_le_one (numberSector_norm Q)‖ ≤ ‖P - Q‖
  exact lp.diagonalMap_sub_norm_le _ _ _ _ _ _ (norm_nonneg _)
    (numberSector_sub_norm_le P Q)

theorem numberAction_lipschitz :
    LipschitzWith (β := Fock.Space →L[ℂ] Fock.Space) 1 numberAction := by
  apply LipschitzWith.of_dist_le_mul
  intro P Q
  exact (dist_eq_norm
    (show Fock.Space →L[ℂ] Fock.Space from numberAction P)
    (show Fock.Space →L[ℂ] Fock.Space from numberAction Q)).trans_le
      (by simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using numberAction_sub_norm_le P Q)

theorem numberAction_continuous :
    Continuous (Y := Fock.Space →L[ℂ] Fock.Space) numberAction :=
  numberAction_lipschitz.continuous

end Froehlich.Fiber
