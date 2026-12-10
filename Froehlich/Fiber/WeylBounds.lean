module

public import Froehlich.Fiber.Weyl

/-!
# Uniform bounds for Weyl energy transport

The exact momentum and number covariance give a bound for the energy
coordinate equivalence independent of the fiber momentum `P`. The
constant depends only on the L² displacement, its three first moments,
and their scalar pairings. The same constant controls its inverse.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Froehlich.Fiber

/-- A simple componentwise upper bound for the exact energy norm. -/
theorem energy_norm_le_sum (P : Fock.Momentum) (u : EnergySpace P) :
    ‖u‖ ≤ (∑ j : Fin 3, ‖kinetic P j u‖) + ‖numberAction P u‖ + ‖energyEmbedding P u‖ := by
  have hs0 : 0 ≤ ∑ j : Fin 3, ‖kinetic P j u‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hs := Finset.sum_sq_le_sq_sum_of_nonneg
    (s := Finset.univ) (f := fun j : Fin 3 => ‖kinetic P j u‖) (fun _ _ => norm_nonneg _)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have he := energy_norm_identity P u
  nlinarith [mul_nonneg hs0 (norm_nonneg (numberAction P u)),
    mul_nonneg hs0 (norm_nonneg (energyEmbedding P u)),
    mul_nonneg (norm_nonneg (numberAction P u)) (norm_nonneg (energyEmbedding P u))]

/-- A deliberately simple uniform bound, adequate for integration over all fiber momenta. -/
def weylEnergyBound (f : Fock.OneParticleSpace) (mf : Fin 3 → Fock.OneParticleSpace) : ℝ :=
  5 + ‖f‖ + ∑ j, (2 * ‖mf j‖ + ‖⟪f,mf j⟫_ℂ‖)

theorem weylEnergyBound_nonneg (f : Fock.OneParticleSpace) (mf : Fin 3 → Fock.OneParticleSpace) :
    0 ≤ weylEnergyBound f mf := by
  unfold weylEnergyBound
  positivity

variable (P : Fock.Momentum) (f : Fock.OneParticleSpace) (mf : Fin 3 → Fock.OneParticleSpace)
  (hf : ∀ j, (fun k => (k j : ℂ) * f k) =ᵐ[volume] mf j)

theorem weylEnergy_kinetic_bound (j : Fin 3) (u : EnergySpace P) :
    ‖kinetic P j (weylEnergy P f mf hf u)‖ ≤
      (1 + 2 * ‖mf j‖ + ‖⟪f,mf j⟫_ℂ‖) * ‖u‖ := by
  rw [weylEnergy_kinetic,LinearIsometryEquiv.norm_map]
  have ha : ‖Fock.field (mf j) (numberInput P u)‖ ≤ 2 * ‖mf j‖ * ‖u‖ :=
    (Fock.field_norm_le _ _).trans
      (mul_le_mul_of_nonneg_left ((kineticEnergy P).shiftedRoot_norm_le u) (by positivity))
  calc
    _ ≤ (‖kinetic P j u‖ + ‖Fock.field (mf j) (numberInput P u)‖) +
        ‖⟪f,mf j⟫_ℂ • energyEmbedding P u‖ := (norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (‖u‖ + 2 * ‖mf j‖ * ‖u‖) + ‖⟪f,mf j⟫_ℂ‖ * ‖u‖ := by
      rw [norm_smul]
      exact add_le_add (add_le_add ((kineticEnergy P).momentum_norm_le j u) ha)
        (mul_le_mul_of_nonneg_left (energyEmbedding_norm_le P u) (norm_nonneg _))
    _ = _ := by ring

theorem weylEnergy_number_bound (u : EnergySpace P) :
    ‖numberAction P (weylEnergy P f mf hf u)‖ ≤ (1 + ‖f‖) * ‖u‖ := by
  rw [← numberInput_action,weylEnergy_numberInput]
  calc
    _ ≤ ‖Fock.numberPower (1 / 2) (numberInput P u)‖ + ‖f‖ * ‖energyEmbedding P u‖ :=
      Fock.weyl_numberRoot_bound f (numberInput P u)
    _ ≤ ‖u‖ + ‖f‖ * ‖u‖ := add_le_add
      (((kineticEnergy P).numberRoot_norm_le u).trans ((kineticEnergy P).shiftedRoot_norm_le u))
      (mul_le_mul_of_nonneg_left (energyEmbedding_norm_le P u) (norm_nonneg _))
    _ = _ := by ring

/-- Weyl energy transport is uniformly bounded in the fiber momentum. -/
theorem weylEnergy_norm_le (u : EnergySpace P) :
    ‖weylEnergy P f mf hf u‖ ≤ weylEnergyBound f mf * ‖u‖ := by
  calc
    _ ≤ (∑ j : Fin 3, ‖kinetic P j (weylEnergy P f mf hf u)‖) +
        ‖numberAction P (weylEnergy P f mf hf u)‖ + ‖energyEmbedding P (weylEnergy P f mf hf u)‖ :=
      energy_norm_le_sum P _
    _ ≤ (∑ j : Fin 3, (1 + 2 * ‖mf j‖ + ‖⟪f,mf j⟫_ℂ‖) * ‖u‖) +
        (1 + ‖f‖) * ‖u‖ + ‖u‖ := by
      apply add_le_add (add_le_add (Finset.sum_le_sum (fun j _ => weylEnergy_kinetic_bound P f mf hf j u))
        (weylEnergy_number_bound P f mf hf u))
      rw [weylEnergy_embedding,LinearIsometryEquiv.norm_map]
      exact energyEmbedding_norm_le P u
    _ = _ := by
      rw [← Finset.sum_mul]
      simp only [weylEnergyBound,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
      simp only [nsmul_eq_mul,Nat.cast_ofNat]
      ring

theorem weylEnergy_opNorm_le : ‖(weylEnergy P f mf hf : EnergySpace P →L[ℂ] EnergySpace P)‖ ≤
    weylEnergyBound f mf :=
  ContinuousLinearMap.opNorm_le_bound _ (weylEnergyBound_nonneg f mf) (weylEnergy_norm_le P f mf hf)

/-- The inverse has the same momentum-independent energy bound. -/
theorem weylEnergy_symm_norm_le (u : EnergySpace P) :
    ‖(weylEnergy P f mf hf).symm u‖ ≤ weylEnergyBound f mf * ‖u‖ := by
  have he : (weylEnergy P f mf hf).symm u = weylEnergy P (-f) (fun j => -mf j)
      (fun j => Fock.realProduct_neg (fun k => k j) f (mf j) (hf j)) u := by
    apply energyEmbedding_injective P
    rw [weylEnergy_symm_embedding,Fock.weyl_symm,weylEnergy_embedding]
  rw [he]
  have h := weylEnergy_norm_le P (-f) (fun j => -mf j)
    (fun j => Fock.realProduct_neg (fun k => k j) f (mf j) (hf j)) u
  simpa only [weylEnergyBound,norm_neg,inner_neg_left,inner_neg_right,neg_neg] using h

end Froehlich.Fiber
