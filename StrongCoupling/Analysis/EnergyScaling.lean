module

public import StrongCoupling.Analysis.MinMax.Embedded

/-!
# Positive rescaling of closed forms

Multiplying the form and its auxiliary shift by the same positive
constant preserves both domains. The graph proof gives the action on the
whole operator domain without a core assumption.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MathPhys
open scoped InnerProductSpace

namespace StrongCoupling

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A change of energy units with the original embedding. -/
def scaleEnergy (q : CoerciveForm Q H) (a : ℝ) (ha : 0 < a) : CoerciveForm Q H where
  embedding := q.embedding
  embedding_injective := q.embedding_injective
  embedding_dense := q.embedding_dense
  form := (a : ℂ) • q.form
  hermitian u v := by
    simp only [LinearMap.smul_apply, smul_eq_mul, star_mul, Complex.star_def,
      Complex.conj_ofReal, q.hermitian u v, mul_comm]
  continuous_form := continuous_const.mul q.continuous_form
  shift := a * q.shift
  lower := a * q.lower
  upper := a * q.upper
  lower_pos := mul_pos ha q.lower_pos
  lower_le_upper := mul_le_mul_of_nonneg_left q.lower_le_upper ha.le
  lower_bound u := by
    simp only [Form.diagonal, LinearMap.smul_apply, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (q.lower_bound u) ha.le
  upper_bound u := by
    simp only [Form.diagonal, LinearMap.smul_apply, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (q.upper_bound u) ha.le

variable (q : CoerciveForm Q H) (a : ℝ) (ha : 0 < a)

@[simp] theorem scaleEnergy_domain : (scaleEnergy q a ha).domain = q.domain := rfl

@[simp] theorem scaleEnergy_form (u v : Q) :
    (scaleEnergy q a ha).form u v = (a : ℂ) * q.form u v := rfl

@[simp] theorem scaleEnergy_diagonal (u : Q) :
    (scaleEnergy q a ha).form.diagonal u = a * q.form.diagonal u := by
  simp [Form.diagonal, scaleEnergy_form]

theorem scaleEnergy_value {n : ℕ} (hn : 0 < n)
    (htrial : (MinMax.trialSubspaces (E := q.domain) n).Nonempty) :
    MinMax.embeddedValue (scaleEnergy q a ha) n = a * MinMax.embeddedValue q n :=
  MinMax.embeddedValue_scale q (scaleEnergy q a ha) (LinearEquiv.refl ℂ Q)
    (fun _ => rfl) ha (scaleEnergy_diagonal q a ha) hn htrial

variable [CompleteSpace Q] [CompleteSpace H]

theorem scaleEnergy_operator :
    (scaleEnergy q a ha).associatedOperator = (a : ℂ) • q.associatedOperator := by
  apply LinearPMap.eq_of_eq_graph
  apply Submodule.ext
  rintro ⟨x, y⟩
  rw [(scaleEnergy q a ha).associatedOperator_isAssociatedWith, LinearPMap.smul_graph]
  constructor
  · rintro ⟨u, hu, he⟩
    have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    refine ⟨(x, (a : ℂ)⁻¹ • y), (q.associatedOperator_isAssociatedWith _ _).mpr
      ⟨u, hu, ?_⟩, ?_⟩
    · intro v
      have hv : (a : ℂ) * q.form v u = ⟪q.embedding v, y⟫_ℂ := he v
      rw [inner_smul_right, ← hv, inv_mul_cancel_left₀ ha']
    · exact Prod.ext rfl (smul_inv_smul₀ ha' y)
  · rintro ⟨⟨x', y'⟩, hxy, heq⟩
    change (x', (a : ℂ) • y') = (x, y) at heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨u, hu, h⟩ := (q.associatedOperator_isAssociatedWith _ _).mp hxy
    refine ⟨u, hu, fun v => ?_⟩
    rw [scaleEnergy_form, h, inner_smul_right]
    rfl

end StrongCoupling
