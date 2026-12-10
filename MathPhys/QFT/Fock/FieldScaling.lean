module

public import MathPhys.QFT.Fock.EnergyField
public import MathPhys.QFT.Fock.Field

/-!
# Real scaling of energy-domain fields

Creation is linear and annihilation is conjugate-linear in their
one-particle coefficients. Consequently every real coefficient scales
the ordinary Hermitian field form without changing its energy domain.
-/

@[expose] public section

noncomputable section

namespace Fock.KineticEnergy

variable {Q ι : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [Fintype ι]

theorem fieldForm_real_smul (d : KineticEnergy Q ι) (r : ℝ) (f : OneParticleSpace) :
    d.fieldForm ((r : ℂ) • f) = (r : ℂ) • d.fieldForm f := by
  ext u v
  change _ = (r : ℂ) * d.fieldForm f u v
  rw [d.fieldForm_apply, d.fieldForm_apply]
  simp only [creationMap_apply, annihilationMap_apply, creationOnRoot_smul,
    annihilationOnRoot_smul, Complex.conj_ofReal, LinearMap.smul_apply,
    ← smul_add, inner_smul_right]

end Fock.KineticEnergy
