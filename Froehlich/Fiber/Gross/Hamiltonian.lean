module

public import Froehlich.Fiber.Gross.FormConjugation
public import Froehlich.Fiber.Gross.Admissible
public import MathPhys.Analysis.Forms.Equivalence

/-!
# Gross representation of the Fröhlich fiber Hamiltonian

At the fixed admissible auxiliary cutoff, the explicit dressed form defines
a self-adjoint operator on precisely the free domain. The independently
constructed Fröhlich Hamiltonian is unitarily conjugate to this operator.
Consequently its full operator domain is the inverse Gross image of the
free domain. The public statements need only the coupling and momentum;
the auxiliary smallness proofs are contained in the construction.
-/

@[expose] public section

noncomputable section

open scoped NNReal

namespace Froehlich.Fiber.Gross

/-- A Gross unitary with a fixed, proved admissible cutoff. -/
def transform (α : ℝ≥0) : Fock.Space ≃ₗᵢ[ℂ] Fock.Space :=
  unitary α (cutoff α) (cutoff_pos α)

/-- The explicit closed dressed form at the fixed admissible cutoff. -/
def form (α : ℝ≥0) (P : Fock.Momentum) : MathPhys.CoerciveForm (EnergySpace P) Fock.Space :=
  (kineticEnergy P).closedDressing (cutoffL2 α (cutoff α))
    (Froehlich.Gross.momentumCoefficient α (cutoff α) (cutoff_pos α))
    (Froehlich.Gross.energyShift α (cutoff α)) (cutoff_form_small α)

/-- The form-associated Hamiltonian in the Gross representation. -/
def hamiltonian (α : ℝ≥0) (P : Fock.Momentum) : Fock.Space →ₗ.[ℂ] Fock.Space :=
  (form α P).associatedOperator

theorem hamiltonian_eq_sum (α : ℝ≥0) (P : Fock.Momentum) :
    hamiltonian α P = dressingOperator α (cutoff α) (cutoff_pos α) P :=
  closedDressing_associatedOperator α (cutoff α) (cutoff_pos α) (cutoff_graph_small α) P
    (cutoff_form_small α)

theorem hamiltonian_isSelfAdjoint (α : ℝ≥0) (P : Fock.Momentum) :
    IsSelfAdjoint (hamiltonian α P) := (form α P).associatedOperator_isSelfAdjoint

/-- The dressed operator has the entire free operator domain. -/
theorem hamiltonian_domain (α : ℝ≥0) (P : Fock.Momentum) :
    (hamiltonian α P).domain = (freeHamiltonian P).domain := by
  rw [hamiltonian_eq_sum, dressingOperator_domain]

theorem conjugation (α : ℝ≥0) (K : ℝ) (hK : 0 < K)
    (hsmall : dressingGraphError α K < 1 / 2) (P : Fock.Momentum)
    (hg : Fock.KineticEnergy.dressingSize (Froehlich.Gross.momentumCoefficient α K hK) ≤ 1 / 4) :
    (Froehlich.Fiber.hamiltonian α P).unitaryConj (unitary α K hK) =
      dressingOperator α K hK P := by
  rw [← closedDressing_associatedOperator α K hK hsmall P hg]
  apply MathPhys.CoerciveForm.associatedOperator_unitaryConj_eq
    (Froehlich.Fiber.form α P) _ (energyEquiv α K hK P).symm.toLinearEquiv
  · intro u
    exact energyEquiv_symm_embedding α K hK P u
  · intro u v
    rw [Fock.KineticEnergy.closedDressing_form]
    have h := form_weyl α K hK P ((energyEquiv α K hK P).symm u)
      ((energyEquiv α K hK P).symm v)
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply] at h
    exact h.symm

/-- The actual singular Hamiltonian is identified with the explicit dressed operator. -/
theorem transform_hamiltonian (α : ℝ≥0) (P : Fock.Momentum) :
    (Froehlich.Fiber.hamiltonian α P).unitaryConj (transform α) = hamiltonian α P := by
  rw [hamiltonian_eq_sum]
  exact conjugation α (cutoff α) (cutoff_pos α) (cutoff_graph_small α) P (cutoff_form_small α)

/-- A complete domain formula for the original interacting fiber. -/
theorem domain_eq (α : ℝ≥0) (P : Fock.Momentum) :
    (Froehlich.Fiber.hamiltonian α P).domain =
      (freeHamiltonian P).domain.map (transform α).symm.toLinearMap := by
  have h := congrArg (fun A : Fock.Space →ₗ.[ℂ] Fock.Space =>
    (A.unitaryConj (transform α).symm).domain) (transform_hamiltonian α P)
  simpa only [LinearPMap.unitaryConj_symm, LinearPMap.unitaryConj_domain, hamiltonian_domain] using h

/-- Membership can be checked by applying the Gross unitary and the free graph condition. -/
theorem mem_domain_iff (α : ℝ≥0) (P : Fock.Momentum) (u : Fock.Space) :
    u ∈ (Froehlich.Fiber.hamiltonian α P).domain ↔
      transform α u ∈ (freeHamiltonian P).domain := by
  rw [domain_eq]
  constructor
  · rintro ⟨v, hv, rfl⟩
    change transform α ((transform α).symm v) ∈ (freeHamiltonian P).domain
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact hv
  · intro h
    exact ⟨transform α u, h, (transform α).symm_apply_apply u⟩

end Froehlich.Fiber.Gross
