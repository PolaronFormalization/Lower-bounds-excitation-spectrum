module

public import MathPhys.Analysis.Operators.Unitary

/-!
# Norm bounds under unitary conjugation

Transporting bounded operators by a unitary preserves their operator
norm and the norm of their difference. In particular, a quantitative
resolvent comparison is unchanged by a change of representation.
-/

@[expose] public section

noncomputable section

namespace ContinuousLinearMap

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem unitaryConj_norm_le (R : H →L[ℂ] H) (U : H ≃ₗᵢ[ℂ] K) :
    ‖R.unitaryConj U‖ ≤ ‖R‖ := by
  apply opNorm_le_bound _ (norm_nonneg _)
  intro u
  rw [unitaryConj_apply, U.norm_map]
  exact (R.le_opNorm (U.symm u)).trans_eq (by rw [U.symm.norm_map])

@[simp] theorem unitaryConj_norm (R : H →L[ℂ] H) (U : H ≃ₗᵢ[ℂ] K) :
    ‖R.unitaryConj U‖ = ‖R‖ := by
  apply le_antisymm (R.unitaryConj_norm_le U)
  simpa only [unitaryConj_symm] using (R.unitaryConj U).unitaryConj_norm_le U.symm

theorem unitaryConj_sub (R S : H →L[ℂ] H) (U : H ≃ₗᵢ[ℂ] K) :
    (R - S).unitaryConj U = R.unitaryConj U - S.unitaryConj U := by
  ext u
  simp only [unitaryConj_apply, sub_apply, map_sub]

/-- A unitary change of representation preserves the difference bound exactly. -/
theorem unitaryConj_sub_norm (R S : H →L[ℂ] H) (U : H ≃ₗᵢ[ℂ] K) :
    ‖R.unitaryConj U - S.unitaryConj U‖ = ‖R - S‖ := by
  rw [← unitaryConj_sub, unitaryConj_norm]

end ContinuousLinearMap
