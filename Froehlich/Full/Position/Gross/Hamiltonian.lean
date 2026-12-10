module

public import Froehlich.Full.Position.Gross.FormConjugation

/-!
# The full Gross Hamiltonian and its exact operator domain

The explicit physical dressed form defines a self-adjoint operator on
precisely `D(p²+N)`. Its equality with the Gross conjugate of the independently
defined physical Fröhlich Hamiltonian identifies the entire interacting
domain. The auxiliary cutoff is chosen by proved uniform estimates, so
the public operator and domain statements require only the coupling.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Froehlich.Full.Position.Gross

/-- The physical Gross unitary at the same admissible cutoff as every fiber. -/
def transform (α : ℝ≥0) : ParticleField.Space ≃ₗᵢ[ℂ] ParticleField.Space :=
  unitary α (Fiber.Gross.cutoff α) (Fiber.Gross.cutoff_pos α)

/-- The operator associated with the explicit dressed physical form. -/
def hamiltonian (α : ℝ≥0) : ParticleField.Space →ₗ.[ℂ] ParticleField.Space :=
  (form α).associatedOperator

/-- LLP identifies the literal physical Gross transform with the constant fiber transform. -/
theorem llp_transform (α : ℝ≥0) (u : ParticleField.Space) :
    ParticleField.llp (transform α u) =
      (Fiber.Gross.transform α : Fock.Space →L[ℂ] Fock.Space).compLp (ParticleField.llp u) :=
  llp_unitary α (Fiber.Gross.cutoff α) (Fiber.Gross.cutoff_pos α) u

theorem hamiltonian_isSelfAdjoint (α : ℝ≥0) : IsSelfAdjoint (hamiltonian α) :=
  (form α).associatedOperator_isSelfAdjoint

/-- The dressed Hamiltonian acts on the complete free operator domain. -/
theorem hamiltonian_domain (α : ℝ≥0) :
    (hamiltonian α).domain = ParticleField.freeHamiltonian.domain := form_domain α

/-- The physical action is the integrated explicit perturbation in LLP coordinates. -/
theorem hamiltonian_eq_sum (α : ℝ≥0) :
    hamiltonian α = (DirectIntegral.Gross.hamiltonian α).unitaryConj ParticleField.llp.symm :=
  form_operator_eq_sum α

/-- The full dressed Hamiltonian decomposes into the actual dressed fiber operators. -/
theorem llp_hamiltonian (α : ℝ≥0) :
    (hamiltonian α).unitaryConj ParticleField.llp = (DirectIntegral.Gross.form α).associatedOperator := by
  rw [hamiltonian, form_associatedOperator]
  exact LinearPMap.unitaryConj_symm _ ParticleField.llp.symm

/-- The independent physical Hamiltonian equals its explicit Gross representation. -/
theorem transform_hamiltonian (α : ℝ≥0) :
    (Froehlich.Full.Position.hamiltonian α).unitaryConj (transform α) = hamiltonian α := by
  apply MathPhys.CoerciveForm.associatedOperator_unitaryConj_eq
    (Froehlich.Full.Position.form α) (form α)
    (energyEquiv α (Fiber.Gross.cutoff α) (Fiber.Gross.cutoff_pos α)).symm.toLinearEquiv
  · intro u
    rw [form_embedding, Froehlich.Full.Position.form_embedding]
    exact energyEquiv_symm_embedding α (Fiber.Gross.cutoff α) (Fiber.Gross.cutoff_pos α) u
  · intro u v
    have h := form_weyl α
      ((energyEquiv α (Fiber.Gross.cutoff α) (Fiber.Gross.cutoff_pos α)).symm u)
      ((energyEquiv α (Fiber.Gross.cutoff α) (Fiber.Gross.cutoff_pos α)).symm v)
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at h
    exact h.symm

/-- The full interacting domain is exactly the inverse Gross image of the free domain. -/
theorem domain_eq (α : ℝ≥0) :
    (Froehlich.Full.Position.hamiltonian α).domain =
      ParticleField.freeHamiltonian.domain.map (transform α).symm.toLinearMap := by
  have h := congrArg (fun A : ParticleField.Space →ₗ.[ℂ] ParticleField.Space =>
    (A.unitaryConj (transform α).symm).domain) (transform_hamiltonian α)
  simpa only [LinearPMap.unitaryConj_symm, LinearPMap.unitaryConj_domain, hamiltonian_domain] using h

/-- Membership is the free graph condition after applying the literal physical Gross unitary. -/
theorem mem_domain_iff (α : ℝ≥0) (u : ParticleField.Space) :
    u ∈ (Froehlich.Full.Position.hamiltonian α).domain ↔
      transform α u ∈ ParticleField.freeHamiltonian.domain := by
  rw [domain_eq]
  constructor
  · rintro ⟨v, hv, rfl⟩
    change transform α ((transform α).symm v) ∈ ParticleField.freeHamiltonian.domain
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hv
  · intro h
    exact ⟨transform α u, h, (transform α).symm_apply_apply u⟩

/-- The dressed full graph is exactly the square-integrable family of dressed fiber graphs. -/
theorem hamiltonian_graph_iff (α : ℝ≥0) (u v : ParticleField.Space) :
    (u, v) ∈ (hamiltonian α).graph ↔
      ∀ᵐ P ∂volume, ((ParticleField.llp u) P, (ParticleField.llp v) P) ∈
        (Fiber.Gross.hamiltonian α P).graph := by
  rw [hamiltonian, form_associatedOperator, LinearPMap.unitaryConj_graph_iff]
  exact DirectIntegral.Gross.form_graph_iff α _ _

end Froehlich.Full.Position.Gross
