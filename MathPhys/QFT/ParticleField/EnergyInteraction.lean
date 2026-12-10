module

public import MathPhys.QFT.ParticleField.EnergyField
public import MathPhys.QFT.ParticleField.EnergyIdentity

/-!
# Physical field forms on the free energy domain

The Hermitian interaction is the integral pairing with the actual
position-dependent creation-plus-annihilation field. Its canonical
number-domain input agrees almost everywhere with the physical energy
embedding. The usual number bound gives continuity and relative form
bound zero with respect to the independently defined free form.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace ParticleField

/-- The physical field form, defined from the actual position-dependent annihilation action. -/
def fieldForm (f : Fock.OneParticleSpace) : MathPhys.Form EnergySpace :=
  MathPhys.Form.cross energyEmbedding.toLinearMap (annihilationAction f).toLinearMap

theorem fieldForm_hermitian (f : Fock.OneParticleSpace) : (fieldForm f).IsHermitian :=
  MathPhys.Form.cross_hermitian _ _

theorem fieldForm_pairing (f : Fock.OneParticleSpace) (u v : EnergySpace) :
    fieldForm f u v =
      ⟪energyEmbedding u, creationAction f v + annihilationAction f v⟫_ℂ := by
  have hc := congrArg (starRingEnd ℂ) (creationAction_pairing f v u)
  simp only [inner_conj_symm] at hc
  change ⟪energyEmbedding u, annihilationAction f v⟫_ℂ +
    ⟪annihilationAction f u, energyEmbedding v⟫_ℂ = _
  rw [inner_add_right, ← hc, add_comm]

/-- The literal physical field integral, with the negative plane-wave smearing. -/
theorem fieldForm_apply (f : Fock.OneParticleSpace) (u v : EnergySpace) :
    fieldForm f u v = ∫ x,
      ⟪energyEmbedding u x, Fock.field (smearing f x) (numberInput v x)⟫_ℂ := by
  rw [fieldForm_pairing, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add (creationAction f v) (annihilationAction f v),
    creationAction_ae f v, annihilationAction_ae f v] with x hs hc ha
  rw [hs, Pi.add_apply, hc, ha]
  rfl

theorem fieldForm_bound (f : Fock.OneParticleSpace) (u v : EnergySpace) :
    ‖fieldForm f u v‖ ≤ 2 * ‖f‖ * ‖u‖ * ‖v‖ := by
  have ha (w : EnergySpace) : ‖annihilationAction f w‖ ≤ ‖f‖ * ‖w‖ :=
    (annihilationAction_norm_le f w).trans
      (mul_le_mul_of_nonneg_left (numberAction_norm_le w) (norm_nonneg _))
  calc
    _ ≤ ‖energyEmbedding u‖ * ‖annihilationAction f v‖ +
        ‖annihilationAction f u‖ * ‖energyEmbedding v‖ :=
      MathPhys.Form.cross_bound _ _ u v
    _ ≤ ‖u‖ * (‖f‖ * ‖v‖) + (‖f‖ * ‖u‖) * ‖v‖ :=
      add_le_add (mul_le_mul (energyEmbedding_norm_le u) (ha v) (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul (ha u) (energyEmbedding_norm_le v) (norm_nonneg _) (by positivity))
    _ = _ := by ring

theorem fieldForm_diagonal_bound (f : Fock.OneParticleSpace) (u : EnergySpace) :
    ‖fieldForm f u u‖ ≤ 2 * ‖f‖ * ‖energyEmbedding u‖ * ‖numberAction u‖ := by
  apply (MathPhys.Form.cross_diagonal_bound energyEmbedding.toLinearMap
    (annihilationAction f).toLinearMap u).trans
  convert mul_le_mul_of_nonneg_left (annihilationAction_norm_le f u)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg (energyEmbedding u))) using 1
    ; ring

/-- Every square-integrable physical coefficient has relative free-form bound zero. -/
theorem fieldForm_relative_bound (f : Fock.OneParticleSpace) {δ : ℝ} (hδ : 0 < δ)
    (u : EnergySpace) :
    ‖fieldForm f u u‖ ≤ δ * freeForm.diagonal u +
      δ⁻¹ * ‖f‖ ^ 2 * ‖energyEmbedding u‖ ^ 2 := by
  have hs : 2 * ‖numberAction u‖ * (‖f‖ * ‖energyEmbedding u‖) ≤
      δ * ‖numberAction u‖ ^ 2 + δ⁻¹ * (‖f‖ * ‖energyEmbedding u‖) ^ 2 :=
    two_mul_le_add_mul_sq hδ
  have hn : ‖numberAction u‖ ^ 2 ≤ freeForm.diagonal u := by
    rw [freeForm_physical_energy]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => sq_nonneg _)
  calc
    _ ≤ 2 * ‖f‖ * ‖energyEmbedding u‖ * ‖numberAction u‖ := fieldForm_diagonal_bound f u
    _ ≤ δ * ‖numberAction u‖ ^ 2 + δ⁻¹ * ‖f‖ ^ 2 * ‖energyEmbedding u‖ ^ 2 := by
      nlinarith only [hs]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hn hδ.le) le_rfl

end ParticleField
