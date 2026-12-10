module

public import Froehlich.Full.CutoffDomain
public import Froehlich.Full.Position.CutoffDomain

/-!
# Position and electron momentum representations

Equality of the free and cutoff forms under Fourier, followed by uniqueness
of the cutoff limit, identifies the separately constructed operators.
These are complete operator equalities, including the domains.
-/

@[expose] public section

noncomputable section

open Filter
open scoped NNReal Topology InnerProductSpace

namespace Froehlich.Full

open ParticleField (Space EnergySpace)
open ParticleField.Momentum

theorem interaction_eq_position (α : ℝ≥0) : interaction α = Froehlich.Full.Position.interaction α := by
  ext u v
  apply tendsto_nhds_unique (cutoffInteraction_tendsto α u v)
  simpa only [cutoffInteraction_eq_position] using
    Froehlich.Full.Position.cutoffInteraction_tendsto α u v

/-- The independently defined momentum and position operators are Fourier conjugates. -/
theorem hamiltonian_eq_fourier (α : ℝ≥0) :
    hamiltonian α = (Froehlich.Full.Position.hamiltonian α).unitaryConj (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space) := by
  symm
  apply MathPhys.CoerciveForm.associatedOperator_unitaryConj_eq
    (Froehlich.Full.Position.form α) (form α) (LinearEquiv.refl ℂ EnergySpace) (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space)
  · intro u
    exact (fourier_embedding u).symm
  · intro u v
    change (form α).form u v = (Froehlich.Full.Position.form α).form u v
    rw [form_apply, Froehlich.Full.Position.form_apply, freeForm_eq_position, interaction_eq_position]

/-- The position-space operator is the inverse Fourier realization. -/
theorem position_eq_fourier (α : ℝ≥0) :
    Froehlich.Full.Position.hamiltonian α = (hamiltonian α).unitaryConj (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm := by
  rw [hamiltonian_eq_fourier, LinearPMap.unitaryConj_symm]

/-- The same equivalence holds before taking the ultraviolet limit. -/
theorem cutoffHamiltonian_eq_fourier (α : ℝ≥0) (Λ : ℝ) :
    cutoffHamiltonian α Λ = (Froehlich.Full.Position.cutoffHamiltonian α Λ).unitaryConj (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space) := by
  symm
  apply MathPhys.CoerciveForm.associatedOperator_unitaryConj_eq
    (Froehlich.Full.Position.cutoffForm α Λ) (cutoffForm α Λ)
    (LinearEquiv.refl ℂ EnergySpace) (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space)
  · intro u
    exact (fourier_embedding u).symm
  · intro u v
    change (cutoffForm α Λ).form u v = (Froehlich.Full.Position.cutoffForm α Λ).form u v
    rw [cutoffForm_apply, Froehlich.Full.Position.cutoffForm_apply, freeForm_eq_position,
      cutoffInteraction_eq_position]

/-- The full resolvent is transported by the physical Fourier transform. -/
theorem resolvent_eq_fourier (α : ℝ≥0) :
    resolvent α = (Position.resolvent α).unitaryConj (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space) := by
  apply (isResolvent α).unique
  rw [hamiltonian_eq_fourier]
  exact (Position.isResolvent α).unitaryConj (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space)

/-- The cutoff resolvent is transported at the same spectral parameter. -/
theorem cutoffResolvent_eq_fourier (α : ℝ≥0) (Λ : ℝ) :
    cutoffResolvent α Λ = (Position.cutoffResolvent α Λ).unitaryConj (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space) := by
  apply (cutoff_isResolvent α Λ).unique
  rw [cutoffHamiltonian_eq_fourier]
  exact (Position.cutoff_isResolvent α Λ).unitaryConj (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space)

end Froehlich.Full
