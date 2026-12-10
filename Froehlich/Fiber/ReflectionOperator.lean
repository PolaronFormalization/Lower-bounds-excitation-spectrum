module

public import Froehlich.Fiber.Reflection
public import Froehlich.Fiber.Free
public import Froehlich.Fiber.CutoffHamiltonian
public import MathPhys.Analysis.Forms.Equivalence
public import MathPhys.Analysis.Spectral.Unitary

/-!
# Reflection symmetry of the fiber Hamiltonians

The form identities identify the entire free, cutoff and singular fiber
operators at opposite total momenta. Their exact domains and resolvents
transform by actual Fock momentum reflection. The spectra, eigenvalues
and spectral infimum are consequently even in total momentum.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace NNReal

namespace Froehlich.Fiber

theorem freeHamiltonian_reflection (P : Fock.Momentum) :
    freeHamiltonian (-P) = (freeHamiltonian P).unitaryConj Fock.reflection :=
  ((freeEnergyForm P).toCoerciveForm.associatedOperator_unitaryConj_eq
    (freeEnergyForm (-P)).toCoerciveForm (reflectionEnergy P).toLinearEquiv
    Fock.reflection (energyEmbedding_reflection P) (freeForm_reflection P)).symm

theorem cutoffHamiltonian_reflection (α : ℝ≥0) (Λ : ℝ) (P : Fock.Momentum) :
    cutoffHamiltonian α Λ (-P) = (cutoffHamiltonian α Λ P).unitaryConj Fock.reflection := by
  apply ((cutoffForm α Λ P).associatedOperator_unitaryConj_eq (cutoffForm α Λ (-P))
    (reflectionEnergy P).toLinearEquiv Fock.reflection (energyEmbedding_reflection P) ?_).symm
  intro u v
  change (cutoffForm α Λ (-P)).form (reflectionEnergy P u) (reflectionEnergy P v) = _
  rw [cutoffForm_apply, cutoffForm_apply, freeForm_reflection, cutoffInteraction_reflection]

/-- Equality of the actual operators, including their full domains and actions. -/
theorem hamiltonian_reflection (α : ℝ≥0) (P : Fock.Momentum) :
    hamiltonian α (-P) = (hamiltonian α P).unitaryConj Fock.reflection :=
  ((form α P).associatedOperator_unitaryConj_eq (form α (-P))
    (reflectionEnergy P).toLinearEquiv Fock.reflection
    (energyEmbedding_reflection P) (form_reflection α P)).symm

theorem hamiltonian_domain_reflection (α : ℝ≥0) (P : Fock.Momentum) :
    (hamiltonian α (-P)).domain = (hamiltonian α P).domain.map Fock.reflection.toLinearMap := by
  rw [hamiltonian_reflection, LinearPMap.unitaryConj_domain]

theorem hamiltonian_graph_reflection (α : ℝ≥0) (P : Fock.Momentum) (u v : Fock.Space) :
    (Fock.reflection u, Fock.reflection v) ∈ (hamiltonian α (-P)).graph ↔
      (u, v) ∈ (hamiltonian α P).graph := by
  rw [hamiltonian_reflection, LinearPMap.unitaryConj_graph_iff]
  simp only [LinearIsometryEquiv.symm_apply_apply]

theorem hamiltonian_mem_domain_reflection_iff (α : ℝ≥0) (P : Fock.Momentum) (u : Fock.Space) :
    Fock.reflection u ∈ (hamiltonian α (-P)).domain ↔ u ∈ (hamiltonian α P).domain := by
  rw [hamiltonian_reflection]
  change Fock.reflection.symm (Fock.reflection u) ∈ (hamiltonian α P).domain ↔ _
  rw [LinearIsometryEquiv.symm_apply_apply]

theorem resolvent_reflection (α : ℝ≥0) (P : Fock.Momentum) :
    resolvent α (-P) = (resolvent α P).unitaryConj Fock.reflection := by
  apply (isResolvent α (-P)).unique
  rw [hamiltonian_reflection]
  exact (isResolvent α P).unitaryConj Fock.reflection

theorem cutoffResolvent_reflection (α : ℝ≥0) (Λ : ℝ) (P : Fock.Momentum) :
    cutoffResolvent α Λ (-P) = (cutoffResolvent α Λ P).unitaryConj Fock.reflection := by
  apply (cutoff_isResolvent α Λ (-P)).unique
  rw [cutoffHamiltonian_reflection]
  exact (cutoff_isResolvent α Λ P).unitaryConj Fock.reflection

theorem complexSpectrum_neg (α : ℝ≥0) (P : Fock.Momentum) :
    (hamiltonian α (-P)).complexSpectrum = (hamiltonian α P).complexSpectrum := by
  rw [hamiltonian_reflection, LinearPMap.complexSpectrum_unitaryConj]

theorem realSpectrum_neg (α : ℝ≥0) (P : Fock.Momentum) :
    (hamiltonian α (-P)).realSpectrum = (hamiltonian α P).realSpectrum := by
  rw [hamiltonian_reflection, LinearPMap.realSpectrum_unitaryConj]

theorem complexResolventSet_neg (α : ℝ≥0) (P : Fock.Momentum) :
    (hamiltonian α (-P)).complexResolventSet = (hamiltonian α P).complexResolventSet := by
  rw [hamiltonian_reflection, LinearPMap.complexResolventSet_unitaryConj]

theorem realResolventSet_neg (α : ℝ≥0) (P : Fock.Momentum) :
    (hamiltonian α (-P)).realResolventSet = (hamiltonian α P).realResolventSet := by
  rw [hamiltonian_reflection, LinearPMap.realResolventSet_unitaryConj]

theorem hasEigenvalue_neg_iff (α : ℝ≥0) (P : Fock.Momentum) (E : ℝ) :
    (hamiltonian α (-P)).HasEigenvalue E ↔ (hamiltonian α P).HasEigenvalue E := by
  rw [hamiltonian_reflection, LinearPMap.hasEigenvalue_unitaryConj_iff]

theorem groundEnergy_neg (α : ℝ≥0) (P : Fock.Momentum) :
    (hamiltonian α (-P)).groundEnergy = (hamiltonian α P).groundEnergy := by
  rw [hamiltonian_reflection, LinearPMap.groundEnergy_unitaryConj]

end Froehlich.Fiber
