module

public import Froehlich.Fiber.Continuity
public import Froehlich.Fiber.CutoffHamiltonian

/-!
# Measurability of the cutoff resolvents

For every ultraviolet cutoff, the shifted form has a continuous bounded
representative on the common energy coordinates. Its inverse gives norm
continuity of the cutoff resolvent in total momentum. The common coercive
constants bound every cutoff resolvent by two, uniformly in momentum and
cutoff radius. These facts construct the operator field for the full
cutoff Hamiltonian.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace Froehlich.Fiber

/-- The shifted cutoff form represented by bounded maps on energy coordinates. -/
def cutoffShiftedOperator (α : ℝ≥0) (Λ : ℝ) (P : Fock.Momentum) : Fock.Space →L[ℂ] Fock.Space :=
  let J : Fock.Space →L[ℂ] Fock.Space := energyEmbedding P
  let d : Fock.KineticEnergy Fock.Space (Fin 3) := kineticEnergy P
  ContinuousLinearMap.id ℂ Fock.Space +
    (Interaction.remainder α : ℂ) • (J.adjoint.comp J) +
    MathPhys.Form.crossOperator J (d.annihilationMap (cutoffL2 α Λ))

theorem cutoffShiftedOperator_continuous (α : ℝ≥0) (Λ : ℝ) :
    Continuous (cutoffShiftedOperator α Λ) := by
  have hJ := energyEmbedding_continuous
  have hJJ := (ContinuousLinearMap.adjoint.continuous.comp hJ).clm_comp hJ
  have hf := MathPhys.Form.continuous_crossOperator hJ
    (annihilationMap_continuous (cutoffL2 α Λ))
  exact (continuous_const.add (hJJ.const_smul (Interaction.remainder α : ℂ))).add hf

theorem cutoffShiftedOperator_pairing (α : ℝ≥0) (Λ : ℝ) (P : Fock.Momentum)
    (u v : Fock.Space) :
    (cutoffForm α Λ P).shifted u v =
      ⟪u, cutoffShiftedOperator α Λ P v⟫_ℂ := by
  let J : Fock.Space →L[ℂ] Fock.Space := energyEmbedding P
  let d : Fock.KineticEnergy Fock.Space (Fin 3) := kineticEnergy P
  change (cutoffForm α Λ P).shifted ((energyCoordinates P).symm u)
    ((energyCoordinates P).symm v) = _
  rw [MathPhys.CoerciveForm.shifted_apply, cutoffForm_apply, cutoffForm_embedding,
    freeForm_apply, cutoffForm_shift]
  change (⟪u, v⟫_ℂ - ⟪J u, J v⟫_ℂ) +
      MathPhys.Form.cross J.toLinearMap
        (d.annihilationMap (cutoffL2 α Λ)).toLinearMap u v +
      ((Interaction.remainder α + 1 : ℝ) : ℂ) * ⟪J u, J v⟫_ℂ =
    ⟪u, (ContinuousLinearMap.id ℂ Fock.Space +
      (Interaction.remainder α : ℂ) • (J.adjoint.comp J) +
      MathPhys.Form.crossOperator J (d.annihilationMap (cutoffL2 α Λ))) v⟫_ℂ
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, inner_add_right, inner_smul_right,
    ContinuousLinearMap.adjoint_inner_right, MathPhys.Form.crossOperator_pairing,
    Complex.ofReal_add, Complex.ofReal_one]
  ring

/-- Cutoff resolvents are norm-continuous in total momentum. -/
theorem cutoffResolvent_continuous (α : ℝ≥0) (Λ : ℝ) :
    Continuous (cutoffResolvent α Λ) := by
  let q : Fock.Momentum → MathPhys.CoerciveForm Fock.Space Fock.Space := cutoffForm α Λ
  have hJ : Continuous (fun P => (q P).embedding) :=
    energyEmbedding_continuous.congr (fun P => (cutoffForm_embedding α Λ P).symm)
  exact MathPhys.CoerciveForm.continuous_resolvent_of_operator q hJ
    (cutoffShiftedOperator α Λ) (cutoffShiftedOperator_continuous α Λ)
    (cutoffShiftedOperator_pairing α Λ)

/-- The resolvent bound is independent of both cutoff and total momentum. -/
theorem cutoffResolvent_norm_le (α : ℝ≥0) (Λ : ℝ) (P : Fock.Momentum) :
    ‖cutoffResolvent α Λ P‖ ≤ 2 := by
  have hj : ‖(cutoffForm α Λ P).embedding‖ ≤ 1 := by
    rw [cutoffForm_embedding]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    simpa only [one_mul] using energyEmbedding_norm_le P u
  have hlower : (1 / 2 : ℝ) ≤ (cutoffForm α Λ P).lower := by
    change (1 / 2 : ℝ) ≤ 1 - 1 / 2
    norm_num
  have h := (cutoffForm α Λ P).resolvent_norm_le_inv
    (by norm_num : (0 : ℝ) < 1 / 2) hj hlower
  norm_num only [one_div, inv_inv] at h
  exact h

/-- A bounded measurable field of the actual cutoff resolvents. -/
def cutoffResolventField (α : ℝ≥0) (Λ : ℝ) :
    MathPhys.OperatorField (volume : Measure Fock.Momentum) Fock.Space Fock.Space where
  operator := cutoffResolvent α Λ
  measurable := (cutoffResolvent_continuous α Λ).stronglyMeasurable.aestronglyMeasurable
  bound := 2
  bound_nonneg := by norm_num
  norm_le := Filter.Eventually.of_forall (cutoffResolvent_norm_le α Λ)

@[simp] theorem cutoffResolventField_apply (α : ℝ≥0) (Λ : ℝ) (P : Fock.Momentum) :
    cutoffResolventField α Λ P = cutoffResolvent α Λ P := rfl

end Froehlich.Fiber
