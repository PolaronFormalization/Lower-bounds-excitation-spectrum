module

public import StrongCoupling.Hamiltonian.FiberIdentity

/-!
# Uniform bounds in strong-coupling units

The signed fiber estimate from PolaronLibrary has a remainder quadratic
in the library coupling. Scaling the energy by α⁻² makes the remainder
uniform for α ≥ 1. This gives a bound on the unscaled number expectation
and kinetic energy on every fixed energy window.
-/

@[expose] public section

noncomputable section

open Froehlich.Fiber StrongCoupling.Hamiltonian

namespace StrongCoupling.Localization

/-- Positive free part, with a coefficient α⁻² on the unscaled number. -/
def freeEnergy (α : ℝ) (P : Fock.Momentum) (u : EnergySpace P) : ℝ :=
  (∑ j : Fin 3, ‖kinetic P j u‖ ^ 2) + α⁻¹ ^ 2 * ‖numberAction P u‖ ^ 2

/-- The signed interaction before subtracting it from the free energy. -/
def fieldEnergy (α : ℝ) (P : Fock.Momentum) (u : EnergySpace P) : ℝ :=
  α⁻¹ * (Froehlich.Signed.Fiber.interaction fourierConstant P).diagonal u

theorem momentumForm_eq (α : ℝ) (P : Fock.Momentum) (u : EnergySpace P) :
    (momentumForm α P).diagonal u = freeEnergy α P u - fieldEnergy α P u :=
  momentumForm_diagonal α P u

/-- The value at α = 1 controls the scaled remainder for all α ≥ 1. -/
def relativeConstant : ℝ :=
  Froehlich.Interaction.remainder (Froehlich.coupling (signedCoupling 1))

theorem relativeConstant_nonneg : 0 ≤ relativeConstant :=
  Froehlich.Interaction.remainder_nonneg _

theorem scaled_remainder_le {α : ℝ} (hα : 1 ≤ α) :
    α⁻¹ ^ 2 * Froehlich.Interaction.remainder (Froehlich.coupling (signedCoupling α)) ≤
      relativeConstant := by
  have hpos := zero_lt_one.trans_le hα
  have h₁ := mul_le_mul_of_nonneg_left hα
    (by positivity : 0 ≤ 16 * Real.pi * fourierConstant ^ 2 * α)
  have h₂ : 1 ≤ α ^ 2 := one_le_pow₀ hα
  rw [inv_pow, inv_mul_le_iff₀ (sq_pos_of_pos hpos)]
  unfold relativeConstant Froehlich.Interaction.remainder Froehlich.Interaction.splitRadius
  rw [coupling_signedCoupling hpos.le, coupling_signedCoupling zero_le_one]
  linarith only [h₁, h₂]

/-- The relative interaction estimate in scaled energy coordinates.
The constant is independent of the fiber momentum and coupling. -/
theorem fieldEnergy_bound {α : ℝ} (hα : 1 ≤ α) (P : Fock.Momentum) (u : EnergySpace P) :
    |fieldEnergy α P u| ≤ freeEnergy α P u / 2 +
      relativeConstant * ‖energyEmbedding P u‖ ^ 2 := by
  have hpos := zero_lt_one.trans_le hα
  obtain ⟨v,rfl⟩ := (energyDilation α hpos P).surjective u
  let g := signedCoupling α
  let q := Froehlich.Signed.Fiber.interaction g (α • P)
  have hfield : fieldEnergy α P (energyDilation α hpos P v) = -(α⁻¹ ^ 2 * (q v v).re) := by
    have h := congrArg Complex.re (scaled_interaction α hpos P v v)
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      neg_mul] at h
    exact (neg_neg _).symm.trans (congrArg Neg.neg h.symm)
  have hfree : freeEnergy α P (energyDilation α hpos P v) =
      α⁻¹ ^ 2 * (freeForm (α • P)).diagonal v :=
    (scaled_freeForm_diagonal α hpos P v).symm
  rw [hfield, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg _), hfree,
    energyDilation_embedding, LinearIsometryEquiv.norm_map]
  have h := (Complex.abs_re_le_norm (q v v)).trans
    (Froehlich.Signed.Fiber.interaction_relative_bound g (α • P) v)
  apply (mul_le_mul_of_nonneg_left h (sq_nonneg α⁻¹)).trans
  rw [mul_add, ← mul_assoc _ (Froehlich.Interaction.remainder _)]
  exact add_le_add (by apply le_of_eq; ring)
    (mul_le_mul_of_nonneg_right (scaled_remainder_le hα) (sq_nonneg _))

theorem freeEnergy_le {α : ℝ} (hα : 1 ≤ α) (P : Fock.Momentum) (u : EnergySpace P) :
    freeEnergy α P u ≤
      2 * ((momentumForm α P).diagonal u + relativeConstant * ‖energyEmbedding P u‖ ^ 2) := by
  rw [momentumForm_eq]
  linarith only [(abs_le.mp (fieldEnergy_bound hα P u)).2]

theorem numberEnergy_le {α : ℝ} (hα : 1 ≤ α) (P : Fock.Momentum) (u : EnergySpace P) :
    α⁻¹ ^ 2 * ‖numberAction P u‖ ^ 2 ≤
      2 * ((momentumForm α P).diagonal u + relativeConstant * ‖energyEmbedding P u‖ ^ 2) :=
  (le_add_of_nonneg_left (show 0 ≤ ∑ j : Fin 3, ‖kinetic P j u‖ ^ 2 from
    Finset.sum_nonneg (fun _ _ => sq_nonneg _))).trans (freeEnergy_le hα P u)

end StrongCoupling.Localization
