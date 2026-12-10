module

public import MathPhys.QFT.ParticleField.EnergyInteraction

/-!
# Real scaling of physical field forms

The position phase is complex-linear in the smearing coefficient.
Creation is linear and annihilation is conjugate-linear, so their sum
and its physical form scale by every real coefficient. This supplies
the exact bridge between signed and nonnegative coupling conventions.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace ParticleField

theorem smearing_smul (c : ℂ) (f : Fock.OneParticleSpace) (x : Fock.Momentum) :
    smearing (c • f) x = c • smearing f x := (Fock.modulate (-x)).map_smul c f

theorem fieldForm_real_smul (r : ℝ) (f : Fock.OneParticleSpace) :
    fieldForm ((r : ℂ) • f) = (r : ℂ) • fieldForm f := by
  ext u v
  change fieldForm ((r : ℂ) • f) u v = (r : ℂ) * fieldForm f u v
  rw [fieldForm_apply, fieldForm_apply, ← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    change ⟪energyEmbedding u x, Fock.field (smearing ((r : ℂ) • f) x) (numberInput v x)⟫_ℂ =
      (r : ℂ) * ⟪energyEmbedding u x, Fock.field (smearing f x) (numberInput v x)⟫_ℂ
    rw [Fock.field_apply, Fock.field_apply, smearing_smul]
    simp only [Fock.creationOnRoot_smul, Fock.annihilationOnRoot_smul,
      Complex.conj_ofReal, LinearMap.smul_apply, ← smul_add, inner_smul_right])

end ParticleField
