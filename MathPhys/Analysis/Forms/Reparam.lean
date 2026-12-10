module

public import MathPhys.Analysis.Forms.Equivalence

/-!
# Isometric changes of complete form coordinates

Reparametrizing an energy space by a linear isometry equivalence preserves
the physical form, its coercivity constants, and the complete associated
operator. This separates a change of energy coordinates from a unitary
change of the physical Hilbert space.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace MathPhys.CoerciveForm

variable {Q R H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Pull back the complete form coordinates along an isometry equivalence. -/
def reparam (q : CoerciveForm Q H) (T : R ≃ₗᵢ[ℂ] Q) : CoerciveForm R H where
  embedding := q.embedding.comp T.toContinuousLinearEquiv.toContinuousLinearMap
  embedding_injective := q.embedding_injective.comp T.injective
  embedding_dense := q.embedding_dense.comp T.surjective.denseRange q.embedding.continuous
  form := (q.form.comp T.toLinearMap).compl₂ T.toLinearMap
  hermitian u v := q.hermitian (T u) (T v)
  continuous_form := q.continuous_form.comp
    ((T.continuous.comp continuous_fst).prodMk (T.continuous.comp continuous_snd))
  shift := q.shift
  lower := q.lower
  upper := q.upper
  lower_pos := q.lower_pos
  lower_le_upper := q.lower_le_upper
  lower_bound u := by
    have h := q.lower_bound (T u)
    change q.lower * ‖u‖ ^ 2 ≤ q.form.diagonal (T u) + q.shift * ‖q.embedding (T u)‖ ^ 2
    simpa only [T.norm_map] using h
  upper_bound u := by
    have h := q.upper_bound (T u)
    change q.form.diagonal (T u) + q.shift * ‖q.embedding (T u)‖ ^ 2 ≤ q.upper * ‖u‖ ^ 2
    simpa only [T.norm_map] using h

@[simp] theorem reparam_embedding (q : CoerciveForm Q H) (T : R ≃ₗᵢ[ℂ] Q) (u : R) :
    (q.reparam T).embedding u = q.embedding (T u) := rfl

@[simp] theorem reparam_form (q : CoerciveForm Q H) (T : R ≃ₗᵢ[ℂ] Q) (u v : R) :
    (q.reparam T).form u v = q.form (T u) (T v) := rfl

variable [CompleteSpace Q] [CompleteSpace R] [CompleteSpace H]

/-- An energy-coordinate reparametrization preserves the complete physical operator. -/
theorem associatedOperator_reparam (q : CoerciveForm Q H) (T : R ≃ₗᵢ[ℂ] Q) :
    (q.reparam T).associatedOperator = q.associatedOperator := by
  apply LinearPMap.eq_of_eq_graph
  apply Submodule.ext
  rintro ⟨x, y⟩
  rw [(q.reparam T).associatedOperator_isAssociatedWith, q.associatedOperator_isAssociatedWith]
  constructor
  · rintro ⟨u, hu, h⟩
    refine ⟨T u, hu, ?_⟩
    intro v
    obtain ⟨w, rfl⟩ := T.surjective v
    exact h w
  · rintro ⟨u, hu, h⟩
    refine ⟨T.symm u, ?_, ?_⟩
    · simpa only [reparam_embedding, T.apply_symm_apply] using hu
    · intro v
      simpa only [reparam_form, T.apply_symm_apply, reparam_embedding] using h (T v)

end MathPhys.CoerciveForm
