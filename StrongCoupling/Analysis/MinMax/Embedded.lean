module

public import StrongCoupling.Analysis.MinMax.Invariance
public import MathPhys.Analysis.Forms.Unitary

/-!
# Variational values of embedded energy forms

An energy coordinate need not have the norm of its image in the ambient
space. We use the inverse of the embedding on its range to evaluate the
form, so unit vectors are normalized in the ambient Hilbert space.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MathPhys

namespace StrongCoupling.MinMax

variable {Q R H K : Type*}
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  [NormedAddCommGroup R] [InnerProductSpace ℂ R]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- Coordinates on the range of the form embedding. This equivalence is linear. -/
def toDomain (q : CoerciveForm Q H) : Q ≃ₗ[ℂ] q.domain :=
  LinearEquiv.ofInjective q.embedding.toLinearMap q.embedding_injective

@[simp] theorem toDomain_val (q : CoerciveForm Q H) (u : Q) :
    (toDomain q u).val = q.embedding u := rfl

/-- Evaluate a closed form on the corresponding subspace of the ambient space. -/
def ambientForm (q : CoerciveForm Q H) : Form q.domain :=
  let i := (toDomain q).symm.toLinearMap
  (q.form.comp i).compl₂ i

@[simp] theorem ambientForm_apply (q : CoerciveForm Q H) (u v : Q) :
    ambientForm q (toDomain q u) (toDomain q v) = q.form u v := by
  change q.form ((toDomain q).symm (toDomain q u)) ((toDomain q).symm (toDomain q v)) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

theorem ambientForm_lower (q : CoerciveForm Q H) (x : q.domain) :
    -q.shift * ‖x‖ ^ 2 ≤ (ambientForm q).diagonal x := by
  obtain ⟨u, rfl⟩ := (toDomain q).surjective x
  change -q.shift * ‖q.embedding u‖ ^ 2 ≤ (ambientForm q (toDomain q u) (toDomain q u)).re
  rw [ambientForm_apply, neg_mul]
  have h := (mul_nonneg q.lower_pos.le (sq_nonneg ‖u‖)).trans (q.lower_bound u)
  unfold Form.diagonal at h
  linarith only [h]

/-- A change of coordinates preserving the physical norm gives an isometry
on the two embedded domains, even if it changes the energy norm. -/
def domainIsometry (q : CoerciveForm Q H) (r : CoerciveForm R K)
    (T : Q ≃ₗ[ℂ] R) (h : ∀ u, ‖r.embedding (T u)‖ = ‖q.embedding u‖) :
    q.domain ≃ₗᵢ[ℂ] r.domain where
  toLinearEquiv := (toDomain q).symm.trans (T.trans (toDomain r))
  norm_map' x := by
    obtain ⟨u, rfl⟩ := (toDomain q).surjective x
    change ‖toDomain r (T ((toDomain q).symm (toDomain q u)))‖ = ‖toDomain q u‖
    rw [LinearEquiv.symm_apply_apply]
    exact h u

/-- The min–max values of an embedded form always use the ambient norm. -/
def embeddedValue (q : CoerciveForm Q H) (n : ℕ) : ℝ := value (ambientForm q) n

theorem embeddedValue_eq (q : CoerciveForm Q H) (r : CoerciveForm R K)
    (T : Q ≃ₗ[ℂ] R) (h : ∀ u, ‖r.embedding (T u)‖ = ‖q.embedding u‖)
    (he : ∀ u, r.form.diagonal (T u) = q.form.diagonal u) (n : ℕ) :
    embeddedValue r n = embeddedValue q n := by
  apply value_eq_of_linearIsometryEquiv _ _ (domainIsometry q r T h)
  intro x
  obtain ⟨u, rfl⟩ := (toDomain q).surjective x
  change (ambientForm r).diagonal (toDomain r (T ((toDomain q).symm (toDomain q u)))) = _
  rw [LinearEquiv.symm_apply_apply, Form.diagonal, Form.diagonal,
    ambientForm_apply, ambientForm_apply]
  exact he u

theorem embeddedValue_unitaryTransport (q : CoerciveForm Q H) (U : H ≃ₗᵢ[ℂ] K) (n : ℕ) :
    embeddedValue (q.unitaryTransport U) n = embeddedValue q n :=
  embeddedValue_eq q (q.unitaryTransport U) (LinearEquiv.refl ℂ Q) (fun u => U.norm_map (q.embedding u))
    (fun _ => rfl) n

/-- Combining coordinate changes with a positive energy rescaling. -/
theorem embeddedValue_scale (q : CoerciveForm Q H) (r : CoerciveForm R K)
    (T : Q ≃ₗ[ℂ] R) (h : ∀ u, ‖r.embedding (T u)‖ = ‖q.embedding u‖)
    {a : ℝ} (ha : 0 < a) (he : ∀ u, r.form.diagonal (T u) = a * q.form.diagonal u)
    {n : ℕ} (hn : 0 < n) (htrial : (trialSubspaces (E := q.domain) n).Nonempty) :
    embeddedValue r n = a * embeddedValue q n := by
  have hscale := value_affineForm _ ha 0 (ambientForm_lower q) hn htrial
  rw [add_zero] at hscale
  refine Eq.trans ?_ hscale
  apply value_eq_of_linearIsometryEquiv _ _ (domainIsometry q r T h)
  intro x
  obtain ⟨u, rfl⟩ := (toDomain q).surjective x
  change (ambientForm r).diagonal (toDomain r (T ((toDomain q).symm (toDomain q u)))) = _
  rw [LinearEquiv.symm_apply_apply, diagonal_affineForm, zero_mul, add_zero,
    Form.diagonal, Form.diagonal, ambientForm_apply, ambientForm_apply]
  exact he u

end StrongCoupling.MinMax
