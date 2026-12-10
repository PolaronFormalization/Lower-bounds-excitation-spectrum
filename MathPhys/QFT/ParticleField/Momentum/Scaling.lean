module

public import MathPhys.QFT.ParticleField.Momentum.Field
public import MathPhys.QFT.ParticleField.FieldScaling

/-!
# Real scaling of momentum-space field forms

Creation is linear in its smearing coefficient and annihilation is
conjugate-linear. Their sum and its Hermitian form therefore scale by
real coefficients. Fourier transport preserves this exact identity.
-/

@[expose] public section

noncomputable section

namespace ParticleField.Momentum

theorem fieldForm_real_smul (r : ℝ) (f : Fock.OneParticleSpace) :
    fieldForm ((r : ℂ) • f) = (r : ℂ) • fieldForm f := by
  rw [fieldForm_eq_position, fieldForm_eq_position]
  exact ParticleField.fieldForm_real_smul r f

end ParticleField.Momentum
