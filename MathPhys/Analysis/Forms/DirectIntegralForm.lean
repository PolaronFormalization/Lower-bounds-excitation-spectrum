module

public import MathPhys.Analysis.Forms.DirectIntegralEmbedding
public import MathPhys.Analysis.Forms.Cross

/-!
# Integrating coercive forms

Multiplication by the embedding field embeds the global energy space
`L²(X; Q)` densely and injectively into `L²(X; H)`. The shifted form is
represented by multiplication by the fiber Riesz operators. Removing the
common real shift constructs a coercive form whose values are precisely
the integrals of the original fiber forms.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace MathPhys.FormField

variable {X Q H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (f : FormField μ Q H)

/-- The integrated algebraic form, with its common real shift removed. -/
def integralForm : Form (L2 X Q μ) :=
  (Form.pairing (LinearMap.id : L2 X Q μ →ₗ[ℂ] L2 X Q μ)
    f.rieszField.toL2.toLinearMap).shift f.embeddingField.toL2 (-f.shift)

theorem integralForm_apply (u v : L2 X Q μ) :
    f.integralForm u v = ⟪u, f.rieszField.toL2 v⟫_ℂ -
      (f.shift : ℂ) * ⟪f.embeddingField.toL2 u, f.embeddingField.toL2 v⟫_ℂ := by
  rw [integralForm, Form.shift_apply]
  change ⟪u, f.rieszField.toL2 v⟫_ℂ + ((-f.shift : ℝ) : ℂ) *
    ⟪f.embeddingField.toL2 u, f.embeddingField.toL2 v⟫_ℂ = _
  rw [Complex.ofReal_neg]
  ring

theorem integralForm_hermitian : f.integralForm.IsHermitian := by
  apply Form.IsHermitian.shift
  have hB := f.rieszField.toL2_adjoint_eq
    (Filter.Eventually.of_forall (fun x => (f.fiber x).riesz_spec.2.1))
  intro u v
  change ⟪u, f.rieszField.toL2 v⟫_ℂ = star ⟪v, f.rieszField.toL2 u⟫_ℂ
  simp only [Complex.star_def, inner_conj_symm]
  rw [← f.rieszField.toL2.adjoint_inner_left v u, hB]

theorem integralForm_continuous : Continuous (fun p : L2 X Q μ × L2 X Q μ =>
    f.integralForm p.1 p.2) := by
  simp_rw [integralForm_apply]
  exact (continuous_fst.inner (f.rieszField.toL2.continuous.comp continuous_snd)).sub
    (((f.embeddingField.toL2.continuous.comp continuous_fst).inner
      (f.embeddingField.toL2.continuous.comp continuous_snd)).const_mul (f.shift : ℂ))

theorem integralForm_diagonal_shift (u : L2 X Q μ) :
    f.integralForm.diagonal u + f.shift * ‖f.embeddingField.toL2 u‖ ^ 2 =
      (⟪u, f.rieszField.toL2 u⟫_ℂ).re := by
  unfold Form.diagonal
  rw [integralForm_apply]
  have hnorm : (⟪f.embeddingField.toL2 u, f.embeddingField.toL2 u⟫_ℂ).re =
      ‖f.embeddingField.toL2 u‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, hnorm]
  ring

/-- The actual closed form on the global L² energy space. -/
def integrated : CoerciveForm (L2 X Q μ) (L2 X H μ) where
  embedding := f.embeddingField.toL2
  embedding_injective := f.embeddingField.toL2_injective
    (Filter.Eventually.of_forall (fun x => (f.fiber x).embedding_injective))
  embedding_dense := f.embeddingField.toL2_dense
    (Filter.Eventually.of_forall (fun x => (f.fiber x).embedding_dense))
  form := f.integralForm
  hermitian := f.integralForm_hermitian
  continuous_form := f.integralForm_continuous
  shift := f.shift
  lower := f.lower
  upper := f.upper
  lower_pos := f.lower_pos
  lower_le_upper := f.lower_le_upper
  lower_bound u := by
    rw [f.integralForm_diagonal_shift]
    apply f.rieszField.toL2_lower
    exact Filter.Eventually.of_forall (fun x v =>
      (mul_le_mul_of_nonneg_right (f.lower_le x) (sq_nonneg _)).trans
        ((f.fiber x).riesz_lower_bound v))
  upper_bound u := by
    rw [f.integralForm_diagonal_shift]
    exact f.rieszField.toL2_upper u

@[simp] theorem integrated_embedding : f.integrated.embedding = f.embeddingField.toL2 := rfl

@[simp] theorem integrated_shift : f.integrated.shift = f.shift := rfl

/-- The shifted integrated form has the expected bounded multiplier representative. -/
theorem integrated_shifted (u v : L2 X Q μ) :
    f.integrated.shifted u v = ⟪u, f.rieszField.toL2 v⟫_ℂ := by
  rw [CoerciveForm.shifted_apply]
  change f.integralForm u v + (f.shift : ℂ) *
    ⟪f.embeddingField.toL2 u, f.embeddingField.toL2 v⟫_ℂ = _
  rw [f.integralForm_apply, sub_add_cancel]

private theorem embedding_pairing_integrable (u v : L2 X Q μ) :
    Integrable (fun x => ⟪(f.fiber x).embedding (u x), (f.fiber x).embedding (v x)⟫_ℂ) μ := by
  apply (MeasureTheory.L2.integrable_inner (𝕜 := ℂ)
    (f.embeddingField.toL2 u) (f.embeddingField.toL2 v)).congr
  filter_upwards [f.embeddingField.toL2_apply u, f.embeddingField.toL2_apply v] with x hu hv
  rw [hu, hv]
  rfl

private theorem fiber_form_eq (x : X) (u v : Q) :
    (f.fiber x).form u v = ⟪u, f.rieszField x v⟫_ℂ -
      (f.shift : ℂ) * ⟪(f.fiber x).embedding u, (f.fiber x).embedding v⟫_ℂ := by
  have h := (f.fiber x).riesz_spec.1 u v
  rw [CoerciveForm.shifted_apply, f.shift_eq x] at h
  change _ = ⟪u, (f.fiber x).riesz v⟫_ℂ - _
  exact eq_sub_iff_add_eq.mpr h

/-- Fiber form values of global energy vectors are integrable. -/
theorem form_integrable (u v : L2 X Q μ) :
    Integrable (fun x => (f.fiber x).form (u x) (v x)) μ := by
  simp_rw [f.fiber_form_eq]
  exact (f.rieszField.pairing_integrable u v).sub
    ((f.embedding_pairing_integrable u v).const_mul (f.shift : ℂ))

/-- The global form is exactly the integral of the given fiber forms. -/
theorem integrated_apply (u v : L2 X Q μ) :
    f.integrated.form u v = ∫ x, (f.fiber x).form (u x) (v x) ∂μ := by
  simp_rw [f.fiber_form_eq]
  rw [integral_sub (f.rieszField.pairing_integrable u v)
    ((f.embedding_pairing_integrable u v).const_mul (f.shift : ℂ)), integral_const_mul]
  change f.integralForm u v = _
  rw [f.integralForm_apply, f.rieszField.toL2_pairing]
  congr 2
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [f.embeddingField.toL2_apply u, f.embeddingField.toL2_apply v] with x hu hv
  rw [hu, hv]
  rfl

end MathPhys.FormField
