module

public import Froehlich.Full.Position.Cutoff
public import MathPhys.QFT.ParticleField.Free
public import MathPhys.Analysis.Forms.EnergyPerturbation

/-!
# The full operator domain of the physical cutoff Hamiltonian

The position-dependent cutoff field is bounded from the physical free
energy space to the full Hilbert space. Its restriction has relative
operator bound zero. The independent physical form construction therefore
has exactly the domain of `p² + N`, and its action there is the free action
plus creation and annihilation with the negative plane-wave coefficient.
No fiber decomposition is used to establish this operator-domain identity.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace Froehlich.Full.Position

/-- The actual physical cutoff field on the free energy space. -/
def cutoffField (α : ℝ≥0) (Λ : ℝ) : ParticleField.EnergySpace →L[ℂ] ParticleField.Space :=
  ParticleField.creationAction (cutoffL2 α Λ) + ParticleField.annihilationAction (cutoffL2 α Λ)

theorem cutoffField_pairing (α : ℝ≥0) (Λ : ℝ) (u v : ParticleField.EnergySpace) :
    cutoffInteraction α Λ u v = ⟪ParticleField.energyEmbedding u, cutoffField α Λ v⟫_ℂ :=
  ParticleField.fieldForm_pairing (cutoffL2 α Λ) u v

/-- The physical action is the ordinary cutoff field at almost every position. -/
theorem cutoffField_ae (α : ℝ≥0) (Λ : ℝ) (u : ParticleField.EnergySpace) :
    cutoffField α Λ u =ᵐ[volume] fun x =>
      Fock.field (ParticleField.smearing (cutoffL2 α Λ) x) (ParticleField.numberInput u x) := by
  filter_upwards [Lp.coeFn_add (ParticleField.creationAction (cutoffL2 α Λ) u)
      (ParticleField.annihilationAction (cutoffL2 α Λ) u),
    ParticleField.creationAction_ae (cutoffL2 α Λ) u,
    ParticleField.annihilationAction_ae (cutoffL2 α Λ) u] with x hs hc ha
  change ((ParticleField.creationAction (cutoffL2 α Λ) u +
    ParticleField.annihilationAction (cutoffL2 α Λ) u) : ParticleField.Space) x = _
  rw [hs, Pi.add_apply, hc, ha]
  rfl

theorem cutoffField_symmetric (α : ℝ≥0) (Λ : ℝ) (u v : ParticleField.EnergySpace) :
    ⟪cutoffField α Λ u, ParticleField.energyEmbedding v⟫_ℂ =
      ⟪ParticleField.energyEmbedding u, cutoffField α Λ v⟫_ℂ := by
  have h := cutoffInteraction_hermitian α Λ u v
  rw [cutoffField_pairing, cutoffField_pairing] at h
  change ⟪ParticleField.energyEmbedding u, cutoffField α Λ v⟫_ℂ =
    (starRingEnd ℂ) ⟪ParticleField.energyEmbedding v, cutoffField α Λ u⟫_ℂ at h
  rw [inner_conj_symm] at h
  exact h.symm

/-- The physical field restricted to the complete `p² + N` operator domain. -/
def cutoffFieldRestriction (α : ℝ≥0) (Λ : ℝ) : ParticleField.freeHamiltonian.domain →ₗ[ℂ] ParticleField.Space :=
  ParticleField.freeEnergyForm.operatorRestriction (cutoffField α Λ)

/-- Equality of the physical cutoff Hamiltonian and the operator sum on the free domain. -/
theorem cutoffHamiltonian_eq_sum (α : ℝ≥0) (Λ : ℝ) :
    cutoffHamiltonian α Λ = ParticleField.freeHamiltonian.perturb (cutoffFieldRestriction α Λ) := by
  apply ParticleField.freeEnergyForm.associatedOperator_eq_perturb (cutoffField α Λ)
    (cutoffField_symmetric α Λ) (cutoffForm α Λ) rfl
  intro u v
  exact congrArg (fun z : ℂ => ParticleField.freeForm u v + z) (cutoffField_pairing α Λ u v)

/-- The independently constructed physical cutoff operator has exactly the free domain. -/
theorem cutoffHamiltonian_domain_eq_free (α : ℝ≥0) (Λ : ℝ) :
    (cutoffHamiltonian α Λ).domain = ParticleField.freeHamiltonian.domain := by
  rw [cutoffHamiltonian_eq_sum]
  rfl

theorem cutoffHamiltonian_apply (α : ℝ≥0) (Λ : ℝ)
    (u : ParticleField.freeHamiltonian.domain) :
    cutoffHamiltonian α Λ
      ⟨(u : ParticleField.Space), (cutoffHamiltonian_domain_eq_free α Λ).symm ▸ u.property⟩ =
      ParticleField.freeHamiltonian u +
        cutoffField α Λ (ParticleField.freeEnergyForm.toCoerciveForm.formCoordinate u) := by
  have hg := (ParticleField.freeHamiltonian.perturb (cutoffFieldRestriction α Λ)).mem_graph u
  change ((u : ParticleField.Space), ParticleField.freeHamiltonian u + cutoffFieldRestriction α Λ u) ∈
    (ParticleField.freeHamiltonian.perturb (cutoffFieldRestriction α Λ)).graph at hg
  rw [← cutoffHamiltonian_eq_sum] at hg
  obtain ⟨v, hv, ha⟩ := (cutoffHamiltonian α Λ).mem_graph_iff.mp hg
  have he : (⟨(u : ParticleField.Space), (cutoffHamiltonian_domain_eq_free α Λ).symm ▸ u.property⟩ :
      (cutoffHamiltonian α Λ).domain) = v := Subtype.ext hv.symm
  rw [he]
  exact ha

end Froehlich.Full.Position
