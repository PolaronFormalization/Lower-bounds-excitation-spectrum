module

public import Froehlich.Fiber.CutoffHamiltonian
public import Froehlich.Fiber.Free
public import MathPhys.Analysis.Forms.EnergyPerturbation

/-!
# The full operator domain of a cutoff fiber Hamiltonian

The ultraviolet cutoff makes the smearing vector square integrable. Its
creation-plus-annihilation field is therefore bounded from the free energy
space to Fock space, and has relative free-operator bound zero. Kato–Rellich
and the form representation identity show that the constructed cutoff
Hamiltonian acts as the free Hamiltonian plus this field on exactly the
full free operator domain, for every real cutoff radius.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace NNReal

namespace Froehlich.Fiber

/-- The actual cutoff field as a bounded map from the free energy space. -/
def cutoffField (α : ℝ≥0) (Λ : ℝ) (P : Fock.Momentum) : EnergySpace P →L[ℂ] Fock.Space :=
  (kineticEnergy P).creationMap (cutoffL2 α Λ) +
    (kineticEnergy P).annihilationMap (cutoffL2 α Λ)

@[simp] theorem cutoffField_apply (α : ℝ≥0) (Λ : ℝ) (P : Fock.Momentum) (u : EnergySpace P) :
    cutoffField α Λ P u = Fock.field (cutoffL2 α Λ) (numberInput P u) := rfl

theorem cutoffField_pairing (α : ℝ≥0) (Λ : ℝ) (P : Fock.Momentum) (u v : EnergySpace P) :
    cutoffInteraction α Λ P u v = ⟪energyEmbedding P u, cutoffField α Λ P v⟫_ℂ :=
  cutoffInteraction_apply α Λ P u v

theorem cutoffField_symmetric (α : ℝ≥0) (Λ : ℝ) (P : Fock.Momentum) (u v : EnergySpace P) :
    ⟪cutoffField α Λ P u, energyEmbedding P v⟫_ℂ =
      ⟪energyEmbedding P u, cutoffField α Λ P v⟫_ℂ := by
  have h := (kineticEnergy P).fieldForm_hermitian (cutoffL2 α Λ) u v
  change cutoffInteraction α Λ P u v = star (cutoffInteraction α Λ P v u) at h
  rw [cutoffField_pairing, cutoffField_pairing] at h
  change ⟪energyEmbedding P u, cutoffField α Λ P v⟫_ℂ =
    (starRingEnd ℂ) ⟪energyEmbedding P v, cutoffField α Λ P u⟫_ℂ at h
  rw [inner_conj_symm] at h
  exact h.symm

/-- The cutoff field restricted to the entire free operator domain. -/
def cutoffFieldRestriction (α : ℝ≥0) (Λ : ℝ) (P : Fock.Momentum) :
    (freeHamiltonian P).domain →ₗ[ℂ] Fock.Space :=
  (freeEnergyForm P).operatorRestriction (cutoffField α Λ P)

@[simp] theorem cutoffFieldRestriction_apply (α : ℝ≥0) (Λ : ℝ) (P : Fock.Momentum)
    (u : (freeHamiltonian P).domain) :
    cutoffFieldRestriction α Λ P u = Fock.field (cutoffL2 α Λ)
      (numberInput P ((freeEnergyForm P).toCoerciveForm.formCoordinate u)) := rfl

/-- Equality with the actual operator sum, including its whole domain. -/
theorem cutoffHamiltonian_eq_sum (α : ℝ≥0) (Λ : ℝ) (P : Fock.Momentum) :
    cutoffHamiltonian α Λ P = (freeHamiltonian P).perturb (cutoffFieldRestriction α Λ P) := by
  apply (freeEnergyForm P).associatedOperator_eq_perturb (cutoffField α Λ P)
    (cutoffField_symmetric α Λ P) (cutoffForm α Λ P) rfl
  intro u v
  exact congrArg (fun z : ℂ => freeForm P u v + z) (cutoffField_pairing α Λ P u v)

/-- Every finite ultraviolet cutoff has exactly the full free operator domain. -/
theorem cutoffHamiltonian_domain_eq_free (α : ℝ≥0) (Λ : ℝ) (P : Fock.Momentum) :
    (cutoffHamiltonian α Λ P).domain = (freeHamiltonian P).domain := by
  rw [cutoffHamiltonian_eq_sum]
  rfl

/-- On that domain the action is the literal free action plus the ordinary field. -/
theorem cutoffHamiltonian_apply (α : ℝ≥0) (Λ : ℝ) (P : Fock.Momentum)
    (u : (freeHamiltonian P).domain) :
    cutoffHamiltonian α Λ P
      ⟨(u : Fock.Space), (cutoffHamiltonian_domain_eq_free α Λ P).symm ▸ u.property⟩ =
      freeHamiltonian P u + Fock.field (cutoffL2 α Λ)
        (numberInput P ((freeEnergyForm P).toCoerciveForm.formCoordinate u)) := by
  have hg := ((freeHamiltonian P).perturb (cutoffFieldRestriction α Λ P)).mem_graph u
  change ((u : Fock.Space), freeHamiltonian P u + cutoffFieldRestriction α Λ P u) ∈
    ((freeHamiltonian P).perturb (cutoffFieldRestriction α Λ P)).graph at hg
  rw [← cutoffHamiltonian_eq_sum] at hg
  obtain ⟨v, hv, ha⟩ := (cutoffHamiltonian α Λ P).mem_graph_iff.mp hg
  have he : (⟨(u : Fock.Space), (cutoffHamiltonian_domain_eq_free α Λ P).symm ▸ u.property⟩ :
      (cutoffHamiltonian α Λ P).domain) = v := Subtype.ext hv.symm
  rw [he]
  exact ha

end Froehlich.Fiber
