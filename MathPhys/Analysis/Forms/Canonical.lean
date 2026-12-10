module

public import MathPhys.Analysis.Forms.OperatorCompletion
public import MathPhys.Analysis.Forms.EnergyForm
public import MathPhys.Analysis.Forms.Representation

/-!
# Canonical closed form of a nonnegative self-adjoint operator

Complete the operator domain in its energy norm and subtract the physical
inner product from the completed inner product. The resulting nonnegative
closed form has the original operator as its associated operator, with
equality of the entire domains and graphs.
-/

@[expose] public section

noncomputable section

open scoped Topology InnerProductSpace

namespace MathPhys.NonnegativeOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (d : NonnegativeOperator H)

def form : MathPhys.Form (EnergySpace d) :=
  innerₛₗ ℂ - MathPhys.Form.pullbackInner (embedding d)

theorem form_apply (u v : EnergySpace d) :
    form d u v = ⟪u,v⟫_ℂ-⟪embedding d u,embedding d v⟫_ℂ := rfl

theorem form_hermitian (u v : EnergySpace d) :
    form d u v = star (form d v u) := by
  simp only [form_apply,star_sub,Complex.star_def,inner_conj_symm]

theorem form_continuous : Continuous (fun p : EnergySpace d × EnergySpace d => form d p.1 p.2) :=
  (continuous_fst.inner continuous_snd).sub
    (((embedding d).continuous.comp continuous_fst).inner
      ((embedding d).continuous.comp continuous_snd))

theorem form_coe (u v : Domain d) :
    form d (u : EnergySpace d) (v : EnergySpace d) =
      ⟪inclusion d u,d.operator (coordinates d v)⟫_ℂ := by
  rw [form_apply,UniformSpace.Completion.inner_coe,domain_inner,
    embedding_coe,embedding_coe]
  change (⟪inclusion d u,inclusion d v⟫_ℂ +
    ⟪inclusion d u,d.operator (coordinates d v)⟫_ℂ) -
      ⟪inclusion d u,inclusion d v⟫_ℂ = _
  ring

set_option maxHeartbeats 800000 in
theorem form_nonnegative (u : EnergySpace d) : 0 ≤ (form d u u).re := by
  have hc : Continuous (fun v : EnergySpace d => (form d v v).re) := by
    change Continuous (fun v : EnergySpace d =>
      (⟪v,v⟫_ℂ-⟪embedding d v,embedding d v⟫_ℂ).re)
    exact Complex.continuous_re.comp ((continuous_id.inner continuous_id).sub
      ((embedding d).continuous.inner (embedding d).continuous))
  refine UniformSpace.Completion.induction_on u (isClosed_le continuous_const hc) ?_
  intro v
  rw [form_coe]
  exact d.nonnegative (coordinates d v)

theorem form_shifted_norm (u : EnergySpace d) :
    (form d u u).re + ‖embedding d u‖^2 = ‖u‖^2 := by
  rw [form_apply,Complex.sub_re]
  have hu := norm_sq_eq_re_inner (𝕜 := ℂ) u
  have hj := norm_sq_eq_re_inner (𝕜 := ℂ) (embedding d u)
  change ‖u‖^2 = (⟪u,u⟫_ℂ).re at hu
  change ‖embedding d u‖^2 = (⟪embedding d u,embedding d u⟫_ℂ).re at hj
  linarith

theorem form_on_domain (v : Domain d) (u : EnergySpace d) :
    form d u (v : EnergySpace d) =
      ⟪embedding d u,d.operator (coordinates d v)⟫_ℂ := by
  have he : ⟪u,(v : EnergySpace d)⟫_ℂ =
      ⟪embedding d u,d.operator (coordinates d v)+inclusion d v⟫_ℂ := by
    have h := congrArg (starRingEnd ℂ) (completion_mixed d v u)
    simpa only [inner_conj_symm] using h
  rw [form_apply,he,embedding_coe]
  change ⟪embedding d u,d.operator (coordinates d v)+inclusion d v⟫_ℂ -
    ⟪embedding d u,inclusion d v⟫_ℂ = _
  rw [inner_add_right,add_sub_cancel_right]

/-- The canonical closed nonnegative form of the given operator. -/
def energyForm : MathPhys.EnergyForm (EnergySpace d) H where
  embedding := embedding d
  embedding_injective := embedding_injective d
  embedding_dense := embedding_dense d
  form := form d
  hermitian := form_hermitian d
  nonnegative := form_nonnegative d
  norm_sq u := (form_shifted_norm d u).symm

/-- The canonical form recovers the complete original operator. -/
theorem associatedOperator_eq : (energyForm d).toCoerciveForm.associatedOperator = d.operator := by
  symm
  apply (energyForm d).toCoerciveForm.associatedOperator_eq_of_form_identity d.operator d.isSelfAdjoint
  intro x
  refine ⟨((coordinates d).symm x : EnergySpace d), ?_, ?_⟩
  · change embedding d ((coordinates d).symm x : EnergySpace d) = (x : H)
    rw [embedding_coe]
    rfl
  · intro u
    exact form_on_domain d ((coordinates d).symm x) u

end MathPhys.NonnegativeOperator
