module

public import MathPhys.QFT.Fock.Configuration
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Particle-field phase

The position-dependent plane wave is `exp(-i k ⋅ x)`. It has modulus one.
This scalar phase is independent of the interaction coefficient of any model.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace ParticleField

/-- The phase multiplying a momentum-space smearing function at position `x`. -/
def phase (k x : Fock.Momentum) : ℂ :=
  Complex.exp ((↑(-⟪k, x⟫_ℝ) : ℂ) * Complex.I)

@[simp] theorem phase_norm (k x : Fock.Momentum) : ‖phase k x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

@[simp] theorem phase_zero (k : Fock.Momentum) : phase k 0 = 1 := by
  simp [phase]

end ParticleField
