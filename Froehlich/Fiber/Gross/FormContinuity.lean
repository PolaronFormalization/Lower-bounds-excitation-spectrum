module

public import Froehlich.Fiber.Gross.Hamiltonian
public import Froehlich.Fiber.Gross.GraphContinuity
public import MathPhys.Analysis.Forms.CrossOperator

/-!
# Measurable canonical dressed forms

The Gross forms use a common normalized Fock energy carrier. Their shifted
Riesz representatives are explicit continuous polynomials in the physical
embedding, kinetic components, and ordinary fields. Uniform constants are
independent of total momentum, so these actual forms can be integrated.
-/

@[expose] public section

noncomputable section

open scoped NNReal InnerProductSpace

namespace Froehlich.Fiber.Gross

def formRemainder (α : ℝ≥0) : ℝ :=
  1 / 4 + 4 * ‖cutoffL2 α (cutoff α)‖ ^ 2 + |Froehlich.Gross.energyShift α (cutoff α)|

theorem formRemainder_nonneg (α : ℝ≥0) : 0 ≤ formRemainder α := by
  unfold formRemainder
  positivity

@[simp] theorem form_embedding (α : ℝ≥0) (P : Fock.Momentum) :
    (form α P).embedding = energyEmbedding P := rfl

@[simp] theorem form_shift (α : ℝ≥0) (P : Fock.Momentum) :
    (form α P).shift = formRemainder α + 1 := rfl

@[simp] theorem form_form (α : ℝ≥0) (P : Fock.Momentum) :
    (form α P).form = (kineticEnergy P).dressingForm (cutoffL2 α (cutoff α))
      (Froehlich.Gross.momentumCoefficient α (cutoff α) (cutoff_pos α))
      (Froehlich.Gross.energyShift α (cutoff α)) :=
  Fock.KineticEnergy.closedDressing_form _ _ _ _ (cutoff_form_small α)

/-- The Riesz representative is a polynomial in the actual bounded energy actions. -/
def formOperator (α : ℝ≥0) (P : Fock.Momentum) : Fock.Space →L[ℂ] Fock.Space :=
  let J : Fock.Space →L[ℂ] Fock.Space := energyEmbedding P
  let D : Fin 3 → Fock.Space →L[ℂ] Fock.Space := kinetic P
  let d : Fock.KineticEnergy Fock.Space (Fin 3) := kineticEnergy P
  ContinuousLinearMap.id ℂ Fock.Space +
    ((formRemainder α + Froehlich.Gross.energyShift α (cutoff α) : ℝ) : ℂ) •
      (J.adjoint.comp J) +
    MathPhys.Form.crossOperator J
      (d.annihilationMap (cutoffL2 α (cutoff α))) +
    (2 : ℂ) • (∑ j : Fin 3, MathPhys.Form.crossOperator (D j)
      (d.annihilationMap
        (Froehlich.Gross.momentumCoefficient α (cutoff α) (cutoff_pos α) j))) +
    ∑ j : Fin 3,
      (d.fieldMap (Froehlich.Gross.momentumCoefficient α (cutoff α) (cutoff_pos α) j)).adjoint.comp
        (d.fieldMap (Froehlich.Gross.momentumCoefficient α (cutoff α) (cutoff_pos α) j))

theorem formOperator_continuous (α : ℝ≥0) : Continuous (formOperator α) := by
  have hJ := energyEmbedding_continuous
  have hJJ := (ContinuousLinearMap.adjoint.continuous.comp hJ).clm_comp hJ
  have hlo := MathPhys.Form.continuous_crossOperator hJ
    (annihilationMap_continuous (cutoffL2 α (cutoff α)))
  have hcross := continuous_finsetSum Finset.univ (fun j (_ : j ∈ Finset.univ) =>
    MathPhys.Form.continuous_crossOperator (kinetic_continuous j)
      (annihilationMap_continuous (Froehlich.Gross.momentumCoefficient α (cutoff α) (cutoff_pos α) j)))
  have hsquare := continuous_finsetSum Finset.univ (fun j (_ : j ∈ Finset.univ) => by
    have hf : Continuous (Y := Fock.Space →L[ℂ] Fock.Space) (fun P => (kineticEnergy P).fieldMap
        (Froehlich.Gross.momentumCoefficient α (cutoff α) (cutoff_pos α) j)) :=
      (creationMap_continuous _).add (annihilationMap_continuous _)
    exact (ContinuousLinearMap.adjoint.continuous.comp hf).clm_comp hf)
  exact (((continuous_const.add (hJJ.const_smul
    ((formRemainder α + Froehlich.Gross.energyShift α (cutoff α) : ℝ) : ℂ))).add hlo).add
      (hcross.const_smul (2 : ℂ))).add hsquare

theorem formOperator_pairing (α : ℝ≥0) (P : Fock.Momentum) (u v : Fock.Space) :
    (form α P).shifted u v = ⟪u, formOperator α P v⟫_ℂ := by
  change (form α P).shifted ((energyCoordinates P).symm u)
    ((energyCoordinates P).symm v) = _
  rw [MathPhys.CoerciveForm.shifted_apply, form_form, form_embedding,
    form_shift, Fock.KineticEnergy.dressingForm_apply,
    Fock.KineticEnergy.dressingCorrection_apply]
  change (freeForm P ((energyCoordinates P).symm u) ((energyCoordinates P).symm v) +
    (kineticEnergy P).fieldForm (cutoffL2 α (cutoff α)) u v +
    (2 * (∑ j : Fin 3,
      (⟪kinetic P j u, (kineticEnergy P).annihilationMap
        (Froehlich.Gross.momentumCoefficient α (cutoff α) (cutoff_pos α) j) v⟫_ℂ +
      ⟪(kineticEnergy P).annihilationMap
        (Froehlich.Gross.momentumCoefficient α (cutoff α) (cutoff_pos α) j) u,
        kinetic P j v⟫_ℂ)) +
      ∑ j : Fin 3, ⟪(kineticEnergy P).fieldMap (Froehlich.Gross.momentumCoefficient α (cutoff α) (cutoff_pos α) j) u,
        (kineticEnergy P).fieldMap (Froehlich.Gross.momentumCoefficient α (cutoff α) (cutoff_pos α) j) v⟫_ℂ) +
    (Froehlich.Gross.energyShift α (cutoff α) : ℂ) * ⟪energyEmbedding P u, energyEmbedding P v⟫_ℂ) +
    ((formRemainder α + 1 : ℝ) : ℂ) * ⟪energyEmbedding P u, energyEmbedding P v⟫_ℂ = _
  rw [freeForm_apply]
  rw [(energyCoordinates P).symm.inner_map_map]
  have hJ (w : Fock.Space) : energyEmbedding P ((energyCoordinates P).symm w) = energyEmbedding P w := rfl
  rw [hJ u, hJ v]
  let J : Fock.Space →L[ℂ] Fock.Space := energyEmbedding P
  let D : Fin 3 → Fock.Space →L[ℂ] Fock.Space := kinetic P
  let A : Fock.Space →L[ℂ] Fock.Space :=
    (kineticEnergy P).annihilationMap (cutoffL2 α (cutoff α))
  let B : Fin 3 → Fock.Space →L[ℂ] Fock.Space := fun j =>
    (kineticEnergy P).annihilationMap
      (Froehlich.Gross.momentumCoefficient α (cutoff α) (cutoff_pos α) j)
  let C : Fin 3 → Fock.Space →L[ℂ] Fock.Space := fun j =>
    (kineticEnergy P).fieldMap
      (Froehlich.Gross.momentumCoefficient α (cutoff α) (cutoff_pos α) j)
  change ((⟪u, v⟫_ℂ - ⟪J u, J v⟫_ℂ) +
    MathPhys.Form.cross J.toLinearMap A.toLinearMap u v +
    (2 * (∑ j : Fin 3, (⟪D j u, B j v⟫_ℂ + ⟪B j u, D j v⟫_ℂ)) +
      ∑ j : Fin 3, ⟪C j u, C j v⟫_ℂ) +
    (Froehlich.Gross.energyShift α (cutoff α) : ℂ) * ⟪J u, J v⟫_ℂ) +
    ((formRemainder α + 1 : ℝ) : ℂ) * ⟪J u, J v⟫_ℂ =
    ⟪u, (ContinuousLinearMap.id ℂ Fock.Space +
      ((formRemainder α + Froehlich.Gross.energyShift α (cutoff α) : ℝ) : ℂ) •
        (J.adjoint.comp J) + MathPhys.Form.crossOperator J A +
      (2 : ℂ) • (∑ j : Fin 3, MathPhys.Form.crossOperator (D j) (B j)) +
      ∑ j : Fin 3, (C j).adjoint.comp (C j)) v⟫_ℂ
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, inner_add_right, inner_smul_right, inner_sum,
    ContinuousLinearMap.adjoint_inner_right, MathPhys.Form.crossOperator_pairing,
    MathPhys.Form.cross_apply, ContinuousLinearMap.coe_coe,
    Complex.ofReal_add, Complex.ofReal_one]
  ring

/-- The canonical form pairing in a parameter-independent graph coordinate carrier. -/
theorem form_graph_pairing (α : ℝ≥0) (P : Fock.Momentum) (u v : Fock.Space) :
    (form α P).form u ((energyEmbedding P).adjoint v) =
      ⟪energyEmbedding P u, freeHamiltonian P (graphInput P v) +
        dressingGraph α (cutoff α) (cutoff_pos α) P v⟫_ℂ := by
  rw [form_form]
  have h := dressingForm_graph_pairing α (cutoff α) (cutoff_pos α) P
    ((energyCoordinates P).symm u) v
  rw [graphEnergyInput_eq_adjoint] at h
  exact h

end Froehlich.Fiber.Gross
