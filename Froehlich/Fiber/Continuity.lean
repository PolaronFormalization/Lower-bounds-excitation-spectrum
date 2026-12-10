module

public import Froehlich.Fiber.ActionContinuity
public import Froehlich.Fiber.Hamiltonian
public import MathPhys.QFT.Fock.EnergyFieldContinuity
public import MathPhys.Analysis.Forms.CrossOperator
public import MathPhys.Analysis.Forms.Continuity
public import MathPhys.Analysis.Measure.OperatorField

/-!
# Norm continuity of the interacting fiber resolvent

The named energy spaces are copies of one fixed Fock coordinate space.
Their physical embeddings, momentum actions and number actions are
continuous in total momentum. The number estimates give the same
continuity for restricted fields. The shifted interacting form is then
represented by an explicit continuous polynomial in these bounded maps
and their adjoints. Inversion of the coercive representative proves norm
continuity of the actual fiber resolvent, whose norm is uniformly at most
two. This supplies a measurable bounded field for the full Hamiltonian.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace Froehlich.Fiber

@[simp] theorem kineticEnergy_embedding (P : Fock.Momentum) :
    (kineticEnergy P).energy.embedding = energyEmbedding P := rfl

@[simp] theorem kineticEnergy_numberMap (P : Fock.Momentum) :
    (kineticEnergy P).numberMap = numberAction P := by
  apply ContinuousLinearMap.ext
  intro u
  exact numberInput_action P u

theorem annihilationMap_continuous (f : Fock.OneParticleSpace) :
    Continuous (Y := Fock.Space →L[ℂ] Fock.Space) (fun P => (kineticEnergy P).annihilationMap f) := by
  apply Fock.KineticEnergy.continuous_annihilationMap (Q := Fock.Space) kineticEnergy _ f
  exact numberAction_continuous.congr (fun P => (kineticEnergy_numberMap P).symm)

theorem creationMap_continuous (f : Fock.OneParticleSpace) :
    Continuous (Y := Fock.Space →L[ℂ] Fock.Space) (fun P => (kineticEnergy P).creationMap f) := by
  apply Fock.KineticEnergy.continuous_creationMap (Q := Fock.Space) kineticEnergy _ _ f
  · simpa only [kineticEnergy_embedding] using energyEmbedding_continuous
  · exact numberAction_continuous.congr (fun P => (kineticEnergy_numberMap P).symm)

theorem skewMap_continuous (f : Fock.OneParticleSpace) :
    Continuous (Y := Fock.Space →L[ℂ] Fock.Space) (fun P => (kineticEnergy P).skewMap f) :=
  (creationMap_continuous f).sub (annihilationMap_continuous f)

/-- The bounded energy-coordinate representative of the shifted interacting form. -/
def shiftedOperator (α : ℝ≥0) (P : Fock.Momentum) : Fock.Space →L[ℂ] Fock.Space :=
  let J : Fock.Space →L[ℂ] Fock.Space := energyEmbedding P
  let D : Fin 3 → Fock.Space →L[ℂ] Fock.Space := kinetic P
  let d : Fock.KineticEnergy Fock.Space (Fin 3) := kineticEnergy P
  ContinuousLinearMap.id ℂ Fock.Space +
    (Interaction.remainder α : ℂ) • (J.adjoint.comp J) +
    MathPhys.Form.crossOperator J
      (d.annihilationMap (cutoffL2 α (Interaction.splitRadius α))) +
    ∑ j : Fin 3, MathPhys.Form.crossOperator (D j)
      (d.skewMap
        (tailVector α (Interaction.splitRadius α) (Interaction.splitRadius_pos α) j))

theorem shiftedOperator_continuous (α : ℝ≥0) : Continuous (shiftedOperator α) := by
  have hJ := energyEmbedding_continuous
  have hJJ := (ContinuousLinearMap.adjoint.continuous.comp hJ).clm_comp hJ
  have hlo := MathPhys.Form.continuous_crossOperator hJ
    (annihilationMap_continuous (cutoffL2 α (Interaction.splitRadius α)))
  have hhi : Continuous (Y := Fock.Space →L[ℂ] Fock.Space) (fun P => ∑ j : Fin 3,
      MathPhys.Form.crossOperator (kinetic P j)
        ((kineticEnergy P).skewMap
          (tailVector α (Interaction.splitRadius α) (Interaction.splitRadius_pos α) j))) :=
    continuous_finsetSum _ (fun j _ => MathPhys.Form.continuous_crossOperator
      (kinetic_continuous j)
      (skewMap_continuous (tailVector α (Interaction.splitRadius α)
        (Interaction.splitRadius_pos α) j)))
  exact ((continuous_const.add (hJJ.const_smul (Interaction.remainder α : ℂ))).add hlo).add hhi

/-- The representative is identified with the concrete singular fiber form. -/
theorem shiftedOperator_pairing (α : ℝ≥0) (P : Fock.Momentum) (u v : Fock.Space) :
    (form α P).shifted u v = ⟪u, shiftedOperator α P v⟫_ℂ := by
  let J : Fock.Space →L[ℂ] Fock.Space := energyEmbedding P
  let D : Fin 3 → Fock.Space →L[ℂ] Fock.Space := kinetic P
  let d : Fock.KineticEnergy Fock.Space (Fin 3) := kineticEnergy P
  change (form α P).shifted ((energyCoordinates P).symm u) ((energyCoordinates P).symm v) = _
  rw [MathPhys.CoerciveForm.shifted_apply, form_apply, form_embedding, freeForm_apply]
  have hc : (form α P).shift = Interaction.remainder α + 1 := rfl
  rw [hc]
  simp only [interaction_eq_splitForm, Interaction.form, LinearMap.add_apply,
    Fock.KineticEnergy.fieldForm, Fock.KineticEnergy.momentumForm,
    MathPhys.Form.crossSum, LinearMap.sum_apply]
  change (⟪u, v⟫_ℂ - ⟪J u, J v⟫_ℂ) +
      (MathPhys.Form.cross J.toLinearMap
        (d.annihilationMap (cutoffL2 α (Interaction.splitRadius α))).toLinearMap u v +
      ∑ j : Fin 3, MathPhys.Form.cross (D j).toLinearMap
        (d.skewMap
          (tailVector α (Interaction.splitRadius α) (Interaction.splitRadius_pos α) j)).toLinearMap u v) +
      ((Interaction.remainder α + 1 : ℝ) : ℂ) * ⟪J u, J v⟫_ℂ =
    ⟪u, (ContinuousLinearMap.id ℂ Fock.Space +
      (Interaction.remainder α : ℂ) • (J.adjoint.comp J) +
      MathPhys.Form.crossOperator J (d.annihilationMap (cutoffL2 α (Interaction.splitRadius α))) +
      ∑ j : Fin 3, MathPhys.Form.crossOperator (D j)
        (d.skewMap (tailVector α (Interaction.splitRadius α) (Interaction.splitRadius_pos α) j))) v⟫_ℂ
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, inner_add_right, inner_smul_right, inner_sum,
    ContinuousLinearMap.adjoint_inner_right, MathPhys.Form.crossOperator_pairing,
    Complex.ofReal_add, Complex.ofReal_one]
  ring

/-- The actual fiber resolvent is continuous in total momentum in operator norm. -/
theorem resolvent_continuous (α : ℝ≥0) : Continuous (resolvent α) := by
  let q : Fock.Momentum → MathPhys.CoerciveForm Fock.Space Fock.Space := form α
  have hJ : Continuous (fun P => (q P).embedding) :=
    energyEmbedding_continuous.congr (fun P => (form_embedding α P).symm)
  exact MathPhys.CoerciveForm.continuous_resolvent_of_operator q hJ
    (shiftedOperator α) (shiftedOperator_continuous α) (shiftedOperator_pairing α)

theorem resolvent_norm_le (α : ℝ≥0) (P : Fock.Momentum) : ‖resolvent α P‖ ≤ 2 := by
  have hj : ‖(form α P).embedding‖ ≤ 1 := by
    rw [form_embedding]
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    simpa only [one_mul] using energyEmbedding_norm_le P u
  have hlower : (1 / 2 : ℝ) ≤ (form α P).lower := by
    change (1 / 2 : ℝ) ≤ 1 - 1 / 2
    norm_num
  have h := (form α P).resolvent_norm_le_inv (by norm_num : (0 : ℝ) < 1 / 2) hj hlower
  norm_num only [one_div, inv_inv] at h
  exact h

/-- The bounded measurable resolvent field used to construct the full Hamiltonian. -/
def resolventField (α : ℝ≥0) : MathPhys.OperatorField (volume : Measure Fock.Momentum) Fock.Space Fock.Space where
  operator := resolvent α
  measurable := (resolvent_continuous α).stronglyMeasurable.aestronglyMeasurable
  bound := 2
  bound_nonneg := by norm_num
  norm_le := Filter.Eventually.of_forall (resolvent_norm_le α)

@[simp] theorem resolventField_apply (α : ℝ≥0) (P : Fock.Momentum) :
    resolventField α P = resolvent α P := rfl

end Froehlich.Fiber
