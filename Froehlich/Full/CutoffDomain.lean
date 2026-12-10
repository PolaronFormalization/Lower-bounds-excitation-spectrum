module

public import Froehlich.Full.Cutoff
public import MathPhys.QFT.ParticleField.Momentum.Free
public import MathPhys.Analysis.Forms.EnergyPerturbation

/-!
# The full operator domain of the momentum-space cutoff Hamiltonian

The momentum-space cutoff field is bounded from the momentum-space free
energy space to the full Hilbert space. Its restriction has relative
operator bound zero. The independent momentum-space form construction therefore
has exactly the domain of `p² + N`, and its action there is the free action
plus creation and annihilation with the momentum-transfer coefficient.
No fiber decomposition is used to establish this operator-domain identity.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace Froehlich.Full

theorem cutoffField_symmetric (α : ℝ≥0) (Λ : ℝ) (u v : ParticleField.EnergySpace) :
    ⟪cutoffField α Λ u, ParticleField.Momentum.energyEmbedding v⟫_ℂ =
      ⟪ParticleField.Momentum.energyEmbedding u, cutoffField α Λ v⟫_ℂ := by
  have h := ParticleField.Momentum.fieldForm_hermitian (cutoffL2 α Λ) u v
  change cutoffInteraction α Λ u v = (starRingEnd ℂ) (cutoffInteraction α Λ v u) at h
  rw [cutoffInteraction_apply, cutoffInteraction_apply] at h
  change ⟪ParticleField.Momentum.energyEmbedding u, cutoffField α Λ v⟫_ℂ =
    (starRingEnd ℂ) ⟪ParticleField.Momentum.energyEmbedding v, cutoffField α Λ u⟫_ℂ at h
  rw [inner_conj_symm] at h
  exact h.symm

/-- The momentum-space field restricted to the complete `p² + N` operator domain. -/
def cutoffFieldRestriction (α : ℝ≥0) (Λ : ℝ) : ParticleField.Momentum.freeHamiltonian.domain →ₗ[ℂ] ParticleField.Space :=
  ParticleField.Momentum.freeEnergyForm.operatorRestriction (cutoffField α Λ)

/-- Equality of the momentum-space cutoff Hamiltonian and the operator sum on the free domain. -/
theorem cutoffHamiltonian_eq_sum (α : ℝ≥0) (Λ : ℝ) :
    cutoffHamiltonian α Λ = ParticleField.Momentum.freeHamiltonian.perturb (cutoffFieldRestriction α Λ) := by
  apply ParticleField.Momentum.freeEnergyForm.associatedOperator_eq_perturb (cutoffField α Λ)
    (cutoffField_symmetric α Λ) (cutoffForm α Λ) rfl
  intro u v
  exact congrArg (fun z : ℂ => ParticleField.Momentum.freeForm u v + z) (cutoffInteraction_apply α Λ u v)

/-- The independently constructed momentum-space cutoff operator has exactly the free domain. -/
theorem cutoffHamiltonian_domain_eq_free (α : ℝ≥0) (Λ : ℝ) :
    (cutoffHamiltonian α Λ).domain = ParticleField.Momentum.freeHamiltonian.domain := by
  rw [cutoffHamiltonian_eq_sum]
  rfl

theorem cutoffHamiltonian_apply (α : ℝ≥0) (Λ : ℝ)
    (u : ParticleField.Momentum.freeHamiltonian.domain) :
    cutoffHamiltonian α Λ
      ⟨(u : ParticleField.Space), (cutoffHamiltonian_domain_eq_free α Λ).symm ▸ u.property⟩ =
      ParticleField.Momentum.freeHamiltonian u +
        cutoffField α Λ (ParticleField.Momentum.freeEnergyForm.toCoerciveForm.formCoordinate u) := by
  have hg := (ParticleField.Momentum.freeHamiltonian.perturb (cutoffFieldRestriction α Λ)).mem_graph u
  change ((u : ParticleField.Space), ParticleField.Momentum.freeHamiltonian u + cutoffFieldRestriction α Λ u) ∈
    (ParticleField.Momentum.freeHamiltonian.perturb (cutoffFieldRestriction α Λ)).graph at hg
  rw [← cutoffHamiltonian_eq_sum] at hg
  obtain ⟨v, hv, ha⟩ := (cutoffHamiltonian α Λ).mem_graph_iff.mp hg
  have he : (⟨(u : ParticleField.Space), (cutoffHamiltonian_domain_eq_free α Λ).symm ▸ u.property⟩ :
      (cutoffHamiltonian α Λ).domain) = v := Subtype.ext hv.symm
  rw [he]
  exact ha

end Froehlich.Full
