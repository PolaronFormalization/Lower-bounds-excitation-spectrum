module

public import MathPhys.Analysis.Forms.EnergyForm
public import MathPhys.Analysis.Forms.Representation
public import MathPhys.Analysis.Operators.KatoRellich

/-!
# Energy-space maps on the associated operator domain

The operator domain embeds canonically into the energy space. Its squared
energy norm is the operator expectation plus the ambient norm squared.
Consequently every bounded map from the energy space to the ambient space
has arbitrarily small relative operator bound after restriction. A symmetric
such map is therefore an admissible Kato–Rellich perturbation.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace MathPhys.EnergyForm

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace Q] [CompleteSpace H]
variable (q : EnergyForm Q H)

/-- Restriction of an energy-space operator to the full associated operator domain. -/
def operatorRestriction (V : Q →L[ℂ] H) : q.toCoerciveForm.associatedOperator.domain →ₗ[ℂ] H :=
  V.toLinearMap.comp q.toCoerciveForm.formCoordinate

@[simp] theorem operatorRestriction_apply (V : Q →L[ℂ] H)
    (u : q.toCoerciveForm.associatedOperator.domain) :
    q.operatorRestriction V u = V (q.toCoerciveForm.formCoordinate u) := rfl

/-- The exact energy norm of an operator-domain vector. -/
theorem operator_energy_norm_sq (u : q.toCoerciveForm.associatedOperator.domain) :
    ‖q.toCoerciveForm.formCoordinate u‖ ^ 2 =
      (⟪(u : H), q.toCoerciveForm.associatedOperator u⟫_ℂ).re + ‖(u : H)‖ ^ 2 := by
  rw [q.norm_sq]
  have he := q.toCoerciveForm.associatedOperator_form_identity u
    (q.toCoerciveForm.formCoordinate u)
  change q.form (q.toCoerciveForm.formCoordinate u) (q.toCoerciveForm.formCoordinate u) =
    ⟪q.embedding (q.toCoerciveForm.formCoordinate u), q.toCoerciveForm.associatedOperator u⟫_ℂ at he
  have hj := q.toCoerciveForm.formCoordinate_embedding u
  change q.embedding (q.toCoerciveForm.formCoordinate u) = (u : H) at hj
  rw [hj] at he ⊢
  exact congrArg (fun z : ℂ => z.re + ‖(u : H)‖ ^ 2) he

theorem operator_energy_norm_sq_le (u : q.toCoerciveForm.associatedOperator.domain) :
    ‖q.toCoerciveForm.formCoordinate u‖ ^ 2 ≤
      ‖(u : H)‖ * ‖q.toCoerciveForm.associatedOperator u‖ + ‖(u : H)‖ ^ 2 := by
  rw [q.operator_energy_norm_sq]
  exact add_le_add ((Complex.re_le_norm _).trans
    (norm_inner_le_norm (𝕜 := ℂ) (u : H) (q.toCoerciveForm.associatedOperator u))) le_rfl

/-- Boundedness in the energy norm implies relative operator bound zero. -/
theorem operatorRestriction_relative_bound (V : Q →L[ℂ] H) {a : ℝ} (ha : 0 < a)
    (u : q.toCoerciveForm.associatedOperator.domain) :
    ‖q.operatorRestriction V u‖ ≤ a * ‖q.toCoerciveForm.associatedOperator u‖ +
      (‖V‖ + ‖V‖ ^ 2 / a) * ‖(u : H)‖ := by
  let C := ‖V‖
  let b := C + C ^ 2 / a
  have hC : 0 ≤ C := norm_nonneg _
  have hb : C ≤ b := le_add_of_nonneg_right (div_nonneg (sq_nonneg C) ha.le)
  have hab : C ^ 2 ≤ a * b := by
    have he : a * (C ^ 2 / a) = C ^ 2 := mul_div_cancel₀ _ ha.ne'
    dsimp [b]
    nlinarith [mul_nonneg ha.le hC]
  have hv := V.le_opNorm (q.toCoerciveForm.formCoordinate u)
  have hv2 : ‖q.operatorRestriction V u‖ ^ 2 ≤
      C ^ 2 * ‖q.toCoerciveForm.formCoordinate u‖ ^ 2 := by
    simpa only [operatorRestriction_apply, mul_pow] using
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mpr hv
  have he := mul_le_mul_of_nonneg_left (q.operator_energy_norm_sq_le u) (sq_nonneg C)
  have hb2 := (sq_le_sq₀ hC (hC.trans hb)).mpr hb
  have hcross := mul_le_mul_of_nonneg_right hab
    (mul_nonneg (norm_nonneg (u : H)) (norm_nonneg (q.toCoerciveForm.associatedOperator u)))
  have hdiag := mul_le_mul_of_nonneg_right hb2 (sq_nonneg ‖(u : H)‖)
  have hpos : 0 ≤ a * ‖q.toCoerciveForm.associatedOperator u‖ + b * ‖(u : H)‖ :=
    add_nonneg (mul_nonneg ha.le (norm_nonneg _)) (mul_nonneg (hC.trans hb) (norm_nonneg _))
  change ‖q.operatorRestriction V u‖ ≤ a * ‖q.toCoerciveForm.associatedOperator u‖ + b * ‖(u : H)‖
  apply (sq_le_sq₀ (norm_nonneg _) hpos).mp
  nlinarith [sq_nonneg (a * ‖q.toCoerciveForm.associatedOperator u‖),
    mul_nonneg (sq_nonneg C)
      (mul_nonneg (norm_nonneg (u : H)) (norm_nonneg (q.toCoerciveForm.associatedOperator u)))]

theorem operatorRestriction_symmetric (V : Q →L[ℂ] H)
    (hV : ∀ u v, ⟪V u, q.embedding v⟫_ℂ = ⟪q.embedding u, V v⟫_ℂ)
    (u v : q.toCoerciveForm.associatedOperator.domain) :
    ⟪q.operatorRestriction V u, (v : H)⟫_ℂ = ⟪(u : H), q.operatorRestriction V v⟫_ℂ := by
  have h := hV (q.toCoerciveForm.formCoordinate u) (q.toCoerciveForm.formCoordinate v)
  change ⟪q.operatorRestriction V u, q.toCoerciveForm.embedding
    (q.toCoerciveForm.formCoordinate v)⟫_ℂ =
      ⟪q.toCoerciveForm.embedding (q.toCoerciveForm.formCoordinate u), q.operatorRestriction V v⟫_ℂ at h
  simpa only [CoerciveForm.formCoordinate_embedding] using h

/-- Every symmetric bounded energy-space map gives a self-adjoint operator sum. -/
theorem operatorRestriction_perturb_isSelfAdjoint (V : Q →L[ℂ] H)
    (hV : ∀ u v, ⟪V u, q.embedding v⟫_ℂ = ⟪q.embedding u, V v⟫_ℂ) :
    IsSelfAdjoint (q.toCoerciveForm.associatedOperator.perturb (q.operatorRestriction V)) := by
  apply LinearPMap.perturb_isSelfAdjoint _ q.toCoerciveForm.associatedOperator_isSelfAdjoint
    _ (q.operatorRestriction_symmetric V hV) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
    (show 0 ≤ ‖V‖ + ‖V‖ ^ 2 / (1 / 2 : ℝ) by positivity)
  exact q.operatorRestriction_relative_bound V (by norm_num)

end MathPhys.EnergyForm
