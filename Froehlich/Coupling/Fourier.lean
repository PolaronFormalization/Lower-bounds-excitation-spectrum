module

public import Froehlich.Coupling.Full
public import Froehlich.Coupling.Position
public import Froehlich.Full.Fourier

/-!
# Fourier equivalence for signed full Hamiltonians

The signed momentum and position operators are constructed from their
own closed forms. Equality of the signed cutoff-limit pairings proves
their Fourier equivalence, including entire operator domains and
resolvents. This comparison does not redefine either signed operator.
-/

@[expose] public section

noncomputable section

namespace Froehlich.Signed.Full

theorem interaction_eq_position (g : ℝ) : interaction g = Position.interaction g := by
  unfold interaction Position.interaction
  rw [Froehlich.Full.interaction_eq_position]

/-- The complete signed momentum operator is the Fourier realization of its position form. -/
theorem hamiltonian_eq_fourier (g : ℝ) :
    hamiltonian g = (Position.hamiltonian g).unitaryConj (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space) := by
  symm
  apply MathPhys.CoerciveForm.associatedOperator_unitaryConj_eq
    (Position.form g) (form g)
    (LinearEquiv.refl ℂ ParticleField.EnergySpace) (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space)
  · intro u
    exact (ParticleField.Momentum.fourier_embedding u).symm
  · intro u v
    change (form g).form u v = (Position.form g).form u v
    rw [form_apply, Position.form_apply, ParticleField.Momentum.freeForm_eq_position,
      interaction_eq_position]

theorem resolvent_eq_fourier (g : ℝ) :
    resolvent g = (Position.resolvent g).unitaryConj (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space) := by
  apply (isResolvent g).unique
  rw [hamiltonian_eq_fourier]
  exact (Position.isResolvent g).unitaryConj (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space)

end Froehlich.Signed.Full
