module

public import MathPhys.Analysis.Forms.OperatorDomain

/-!
# Completion of the operator energy norm

The energy completion embeds continuously, injectively and densely into
the original Hilbert space. Injectivity follows from the mixed pairing
identity against the dense original operator domain, so completion adds
physical form vectors without collapsing distinct energy vectors.
-/

@[expose] public section

noncomputable section

open scoped Topology InnerProductSpace

namespace MathPhys.NonnegativeOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (d : NonnegativeOperator H)

abbrev EnergySpace := UniformSpace.Completion (Domain d)

def embedding : EnergySpace d →L[ℂ] H := (domainEmbedding d).fromCompletion
theorem embedding_coe (u : Domain d) :
    embedding d (u : EnergySpace d) = domainEmbedding d u :=
  ContinuousLinearMap.fromCompletion_apply_coe _ u

theorem embedding_bound (u : EnergySpace d) : ‖embedding d u‖ ≤ ‖u‖ := by
  refine UniformSpace.Completion.induction_on u
    (isClosed_le (embedding d).continuous.norm continuous_norm) ?_
  intro v
  rw [embedding_coe,UniformSpace.Completion.norm_coe]
  exact domain_norm_le d v

theorem embedding_norm : ‖embedding d‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  simpa only [one_mul] using embedding_bound d u

theorem domain_mixed (u v : Domain d) :
    ⟪u,v⟫_ℂ = ⟪d.operator (coordinates d u)+inclusion d u,inclusion d v⟫_ℂ := by
  have hs : ⟪d.operator (coordinates d u),inclusion d v⟫_ℂ =
      ⟪inclusion d u,d.operator (coordinates d v)⟫_ℂ :=
    symmetric d _ _
  rw [domain_inner,inner_add_left,hs,add_comm]

theorem completion_mixed (u : Domain d) (v : EnergySpace d) :
    ⟪(u : EnergySpace d),v⟫_ℂ =
      ⟪d.operator (coordinates d u)+inclusion d u,embedding d v⟫_ℂ := by
  refine UniformSpace.Completion.induction_on v (isClosed_eq
    (continuous_const.inner continuous_id) (continuous_const.inner (embedding d).continuous)) ?_
  intro w
  rw [UniformSpace.Completion.inner_coe,embedding_coe]
  exact domain_mixed d u w

theorem embedding_injective : Function.Injective (embedding d) := by
  have hzero : ∀ u, embedding d u = 0 → u = 0 := by
    intro u hu
    apply ext_inner_left ℂ
    intro v
    refine UniformSpace.Completion.induction_on v
      (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)) ?_
    intro w
    rw [completion_mixed,hu,inner_zero_right,inner_zero_right]
  intro u v huv
  apply sub_eq_zero.mp
  apply hzero
  rw [map_sub,huv,sub_self]

theorem embedding_dense : DenseRange (embedding d) := by
  apply d.isSelfAdjoint.dense_domain.mono
  intro x hx
  refine ⟨((coordinates d).symm ⟨x,hx⟩ : EnergySpace d),?_⟩
  rw [embedding_coe]
  rfl


end MathPhys.NonnegativeOperator
