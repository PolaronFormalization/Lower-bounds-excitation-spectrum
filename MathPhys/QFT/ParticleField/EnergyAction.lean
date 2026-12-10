module

public import MathPhys.QFT.ParticleField.Energy
public import MathPhys.QFT.Fock.NumberRoot

/-!
# Physical momentum and number actions on the energy domain

The bounded maps from normalized energy coordinates are inverse Fourier
transforms of `pⱼ / √(1 + ‖p‖² + n)` and
`√n / √(1 + ‖p‖² + n)`. Their Fourier representatives are literal
multipliers. The reciprocal embedding belongs to the exact square-root
number domain in every momentum fiber.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace ParticleField

def momentumAction (j : Fin 3) : EnergySpace →L[ℂ] Space :=
  (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((momentumField j).toL2.comp energyCoordinates.toLinearIsometry.toContinuousLinearMap)

def numberAction : EnergySpace →L[ℂ] Space :=
  (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm.toLinearIsometry.toContinuousLinearMap.comp
    (numberField.toL2.comp energyCoordinates.toLinearIsometry.toContinuousLinearMap)

theorem momentumAction_norm (j : Fin 3) (u : EnergySpace) :
    ‖momentumAction j u‖ = ‖(momentumField j).toL2 (energyCoordinates u)‖ :=
  (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm.norm_map _

theorem numberAction_norm (u : EnergySpace) :
    ‖numberAction u‖ = ‖numberField.toL2 (energyCoordinates u)‖ :=
  (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm.norm_map _

theorem energyEmbedding_norm (u : EnergySpace) :
    ‖energyEmbedding u‖ = ‖reciprocalField.toL2 (energyCoordinates u)‖ :=
  (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm.norm_map _

theorem numberAction_norm_le (u : EnergySpace) : ‖numberAction u‖ ≤ ‖u‖ := by
  rw [numberAction_norm]
  have h := numberField.toL2.le_of_opNorm_le numberField.toL2_norm_le (energyCoordinates u)
  simpa only [show numberField.bound = 1 from rfl, one_mul, energyCoordinates.norm_map] using h

theorem momentumAction_norm_le (j : Fin 3) (u : EnergySpace) : ‖momentumAction j u‖ ≤ ‖u‖ := by
  rw [momentumAction_norm]
  have h := (momentumField j).toL2.le_of_opNorm_le (momentumField j).toL2_norm_le (energyCoordinates u)
  simpa only [show (momentumField j).bound = 1 from rfl, one_mul, energyCoordinates.norm_map] using h

theorem fourier_momentumAction (j : Fin 3) (u : EnergySpace) :
    MathPhys.L2.physicalFourier Fock.Momentum Fock.Space (momentumAction j u) =
      (momentumField j).toL2 (energyCoordinates u) :=
  (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).apply_symm_apply _

theorem fourier_numberAction (u : EnergySpace) :
    MathPhys.L2.physicalFourier Fock.Momentum Fock.Space (numberAction u) =
      numberField.toL2 (energyCoordinates u) :=
  (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).apply_symm_apply _

theorem momentumMap_eq (p : Fock.Momentum) (j : Fin 3) (u : Fock.Space) :
    momentumMap p j u = (p j : ℂ) • reciprocalMap p u := by
  apply lp.ext
  funext n
  change (momentumRatio p j n : ℂ) • u n = (p j : ℂ) • ((reciprocalWeight p n : ℂ) • u n)
  rw [smul_smul]
  simp only [momentumRatio, reciprocalWeight, div_eq_mul_inv, Complex.ofReal_mul]

theorem numberMap_eq (p : Fock.Momentum) (u : Fock.Space) (n : ℕ) :
    numberMap p u n = (Real.sqrt n : ℂ) • reciprocalMap p u n := by
  rw [numberMap_apply, reciprocalMap_apply, smul_smul]
  simp only [numberRatio, reciprocalWeight, div_eq_mul_inv, Complex.ofReal_mul]

/-- The electron momentum action has its literal Fourier multiplier. -/
theorem momentumAction_ae (j : Fin 3) (u : EnergySpace) :
    MathPhys.L2.physicalFourier Fock.Momentum Fock.Space (momentumAction j u) =ᵐ[volume]
      fun p => (p j : ℂ) • MathPhys.L2.physicalFourier Fock.Momentum Fock.Space
        (energyEmbedding u) p := by
  rw [fourier_momentumAction]
  filter_upwards [(momentumField j).toL2_apply (energyCoordinates u),
    fourier_energyEmbedding_ae u] with p hm hj
  rw [hm, hj]
  exact momentumMap_eq p j (energyCoordinates u p)

theorem reciprocalMap_mem_numberRoot (p : Fock.Momentum) (u : Fock.Space) :
    reciprocalMap p u ∈ (Fock.numberPower (1 / 2)).domain := by
  rw [Fock.numberRoot_domain_iff]
  have hs := (lp.memℓp_two_iff_sq _).mp (numberMap p u).property
  apply hs.congr
  intro n
  rw [numberMap_eq, norm_smul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]

end ParticleField
