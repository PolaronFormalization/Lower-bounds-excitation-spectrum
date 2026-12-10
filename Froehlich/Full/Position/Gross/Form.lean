module

public import Froehlich.Decomposition.Free
public import Froehlich.DirectIntegral.Gross.Representation
public import MathPhys.Analysis.Forms.Reparam

/-!
# The explicit Gross form in physical coordinates

The integrated dressed form is expressed on the independently constructed
physical free-energy space using the proved LLP energy equivalence. Its
physical embedding is exactly the original free embedding. The associated
operator has precisely the maximal physical free domain `D(p²+N)`; the
result follows from the actual integrated graph construction and the
independent free-operator LLP theorem.
-/

@[expose] public section

noncomputable section

open scoped NNReal

namespace Froehlich.Full.Position.Gross

/-- The explicit dressed form, written on the original physical free-energy coordinates. -/
def form (α : ℝ≥0) : MathPhys.CoerciveForm ParticleField.EnergySpace ParticleField.Space :=
  ((DirectIntegral.Gross.form α).unitaryTransport ParticleField.llp.symm).reparam Decomposition.energyLLP

@[simp] theorem form_embedding (α : ℝ≥0) : (form α).embedding = ParticleField.energyEmbedding := by
  apply ContinuousLinearMap.ext
  intro u
  rw [form, MathPhys.CoerciveForm.reparam_embedding, MathPhys.CoerciveForm.unitaryTransport_embedding,
    DirectIntegral.Gross.form_embedding, Decomposition.energyLLP_embedding, ParticleField.llp.symm_apply_apply]

@[simp] theorem form_apply (α : ℝ≥0) (u v : ParticleField.EnergySpace) :
    (form α).form u v = (DirectIntegral.Gross.form α).form (Decomposition.energyLLP u) (Decomposition.energyLLP v) := rfl

/-- The physical operator is the actual unitary transport of the integrated explicit operator. -/
theorem form_associatedOperator (α : ℝ≥0) :
    (form α).associatedOperator = (DirectIntegral.Gross.form α).associatedOperator.unitaryConj ParticleField.llp.symm := by
  rw [form, MathPhys.CoerciveForm.associatedOperator_reparam,
    MathPhys.CoerciveForm.associatedOperator_unitaryTransport]

/-- Exact full operator domain of the explicit Gross Hamiltonian. -/
theorem form_domain (α : ℝ≥0) :
    (form α).associatedOperator.domain = ParticleField.freeHamiltonian.domain := by
  rw [form_associatedOperator, LinearPMap.unitaryConj_domain, DirectIntegral.Gross.form_domain,
    ← LinearPMap.unitaryConj_domain, ← Decomposition.llp_freeHamiltonian, LinearPMap.unitaryConj_symm]

/-- The physical action is the transported explicit perturbation of the free operator. -/
theorem form_operator_eq_sum (α : ℝ≥0) :
    (form α).associatedOperator = (DirectIntegral.Gross.hamiltonian α).unitaryConj ParticleField.llp.symm := by
  rw [form_associatedOperator, DirectIntegral.Gross.form_associatedOperator]

end Froehlich.Full.Position.Gross
