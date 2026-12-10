module

public import MathPhys.Analysis.Forms.Solution

/-!
# Comparing form resolvents

For two coercive forms on the same energy space with the same embedding
and real shift, a bound on their difference controls the difference of
their bounded Riesz operators. The inverse identity then gives an explicit
operator-norm estimate for the physical resolvents. This is the basic
norm-resolvent convergence estimate for uniform form approximations.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace MathPhys.CoerciveForm

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (q r : CoerciveForm Q H)

/-- A mixed form bound controls the norm of the difference of Riesz operators. -/
theorem riesz_sub_norm_le (hJ : q.embedding = r.embedding) (hc : q.shift = r.shift)
    {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ u v, ‖q.form u v - r.form u v‖ ≤ ε * ‖u‖ * ‖v‖) :
    ‖q.riesz - r.riesz‖ ≤ ε := by
  apply ContinuousLinearMap.opNorm_le_of_re_inner_le hε
  intro u v hu hv
  have he : ⟪v, (q.riesz - r.riesz) u⟫_ℂ = q.form v u - r.form v u := by
    rw [sub_apply, inner_sub_right, ← q.riesz_spec.1,
      ← r.riesz_spec.1, q.shifted_apply, r.shifted_apply, hJ, hc]
    ring
  calc
    (⟪(q.riesz - r.riesz) u, v⟫_ℂ).re ≤ ‖⟪(q.riesz - r.riesz) u, v⟫_ℂ‖ :=
      Complex.re_le_norm _
    _ = ‖⟪v, (q.riesz - r.riesz) u⟫_ℂ‖ := norm_inner_symm _ _
    _ = ‖q.form v u - r.form v u‖ := congrArg norm he
    _ ≤ ε * ‖v‖ * ‖u‖ := h v u
    _ = ε := by rw [hu, hv]; ring

/-- The inverse identity on the common energy space. -/
theorem inverse_sub :
    q.inverse - r.inverse = q.inverse.comp ((r.riesz - q.riesz).comp r.inverse) := by
  ext u
  simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub,
    r.inverse_right, q.inverse_left]

theorem inverse_sub_norm_le {ε : ℝ} (hε : 0 ≤ ε) (h : ‖q.riesz - r.riesz‖ ≤ ε) :
    ‖q.inverse - r.inverse‖ ≤ q.lower⁻¹ * (ε * r.lower⁻¹) := by
  have hr : ‖r.riesz - q.riesz‖ ≤ ε := (norm_sub_rev _ _).trans_le h
  rw [q.inverse_sub r]
  calc
    _ ≤ ‖q.inverse‖ * ‖(r.riesz - q.riesz).comp r.inverse‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖q.inverse‖ * (‖r.riesz - q.riesz‖ * ‖r.inverse‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ _ := mul_le_mul q.inverse_norm_le
      (mul_le_mul hr r.inverse_norm_le (norm_nonneg _) hε)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (inv_nonneg.mpr q.lower_pos.le)

variable [CompleteSpace H]

/-- The physical resolvent difference factors through the common energy embedding. -/
theorem resolvent_sub (hJ : q.embedding = r.embedding) :
    q.resolvent - r.resolvent =
      q.embedding.comp ((q.inverse - r.inverse).comp q.embedding.adjoint) := by
  ext u
  simp only [resolvent, solution, ← hJ, ContinuousLinearMap.comp_apply,
    sub_apply, map_sub]

/-- Uniform form error gives a quantitative norm-resolvent estimate. -/
theorem resolvent_sub_norm_le (hJ : q.embedding = r.embedding) (hc : q.shift = r.shift)
    {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ u v, ‖q.form u v - r.form u v‖ ≤ ε * ‖u‖ * ‖v‖) :
    ‖q.resolvent - r.resolvent‖ ≤ ‖q.embedding‖ ^ 2 * q.lower⁻¹ * ε * r.lower⁻¹ := by
  have hi := q.inverse_sub_norm_le r hε (q.riesz_sub_norm_le r hJ hc hε h)
  rw [q.resolvent_sub r hJ]
  calc
    _ ≤ ‖q.embedding‖ * ‖(q.inverse - r.inverse).comp q.embedding.adjoint‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖q.embedding‖ * (‖q.inverse - r.inverse‖ * ‖q.embedding.adjoint‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ ‖q.embedding‖ * ((q.lower⁻¹ * (ε * r.lower⁻¹)) * ‖q.embedding‖) := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hi (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

end MathPhys.CoerciveForm
