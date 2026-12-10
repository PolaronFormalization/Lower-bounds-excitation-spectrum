module

public import MathPhys.Analysis.Forms.DirectIntegralData

/-!
# Embeddings and coercivity under integration

Dense pointwise ranges give a dense range for multiplication on Bochner
L², because the pointwise adjoints are injective. Integral pairings also
preserve a uniform lower bound for bounded self-adjoint operator fields.
These are the embedding and coercivity ingredients of the integrated form.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace MathPhys.OperatorField

variable {X Q H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Dense fiber embeddings remain dense on Bochner L². -/
theorem toL2_dense (J : OperatorField μ Q H) (h : ∀ᵐ x ∂μ, DenseRange (J x)) :
    DenseRange J.toL2 := by
  have hi : Function.Injective J.adjoint.toL2 := by
    apply J.adjoint.toL2_injective
    filter_upwards [h] with x hx
    have hc : (J x).range.topologicalClosure = ⊤ :=
      Submodule.dense_iff_topologicalClosure_eq_top.mp hx
    have ho := (J x).range.topologicalClosure_eq_top_iff.mp hc
    rw [(J x).orthogonal_range] at ho
    exact LinearMap.ker_eq_bot.mp ho
  change Dense (J.toL2.range : Set (L2 X H μ))
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply J.toL2.range.topologicalClosure_eq_top_iff.mpr
  rw [J.toL2.orthogonal_range, J.toL2_adjoint]
  exact LinearMap.ker_eq_bot.mpr hi

omit [CompleteSpace Q] [CompleteSpace H] in
/-- The L² multiplier pairing is the integral of the fiber pairings. -/
theorem toL2_pairing (B : OperatorField μ Q H) (u : L2 X H μ) (v : L2 X Q μ) :
    ⟪u, B.toL2 v⟫_ℂ = ∫ x, ⟪u x, B x (v x)⟫_ℂ ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  exact integral_congr_ae ((B.toL2_apply v).mono (fun x hx => congrArg (inner ℂ (u x)) hx))

omit [CompleteSpace Q] [CompleteSpace H] in
theorem pairing_integrable (B : OperatorField μ Q H) (u : L2 X H μ) (v : L2 X Q μ) :
    Integrable (fun x => ⟪u x, B x (v x)⟫_ℂ) μ :=
  (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) u (B.toL2 v)).congr
    ((B.toL2_apply v).mono (fun x hx => congrArg (inner ℂ (u x)) hx))

omit [CompleteSpace Q] in
/-- A uniform coercive lower bound passes to the L² multiplier. -/
theorem toL2_lower (B : OperatorField μ Q Q) (a : ℝ)
    (h : ∀ᵐ x ∂μ, ∀ v : Q, a * ‖v‖ ^ 2 ≤ (⟪v, B x v⟫_ℂ).re)
    (u : L2 X Q μ) : a * ‖u‖ ^ 2 ≤ (⟪u, B.toL2 u⟫_ℂ).re := by
  have hu : Integrable (fun x => ‖u x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  rw [B.toL2_pairing, L2.norm_sq (𝕜 := ℂ)]
  change a * (∫ x, ‖u x‖ ^ 2 ∂μ) ≤ RCLike.re (∫ x, ⟪u x, B x (u x)⟫_ℂ ∂μ)
  rw [← integral_const_mul, ← integral_re (B.pairing_integrable u u)]
  exact integral_mono_ae (hu.const_mul a) (B.pairing_integrable u u).re
    (h.mono (fun x hx => hx (u x)))

omit [CompleteSpace Q] in
/-- The uniform operator bound also bounds the real diagonal after integration. -/
theorem toL2_upper (B : OperatorField μ Q Q) (u : L2 X Q μ) :
    (⟪u, B.toL2 u⟫_ℂ).re ≤ B.bound * ‖u‖ ^ 2 := by
  calc
    _ ≤ ‖⟪u, B.toL2 u⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖u‖ * ‖B.toL2 u‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (B.bound * ‖u‖) := mul_le_mul_of_nonneg_left
      (B.toL2.le_of_opNorm_le B.toL2_norm_le u) (norm_nonneg _)
    _ = _ := by ring

end MathPhys.OperatorField
