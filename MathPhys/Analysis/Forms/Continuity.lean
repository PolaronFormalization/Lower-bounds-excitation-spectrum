module

public import MathPhys.Analysis.Forms.Solution
public import MathPhys.Analysis.Forms.Bounded
public import Mathlib.Analysis.Normed.Ring.Units

/-!
# Continuous dependence of form resolvents

On fixed Hilbert spaces, continuous variation of the embedding and of the
bounded shifted form implies operator-norm continuity of its resolvent.
The proof uses the Riesz isometry and continuity of inversion in the
Banach algebra of bounded operators. Coercivity supplies invertibility
at every parameter; a uniform coercivity constant is needed only for a
uniform norm bound, not for continuity itself.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace MathPhys.BoundedForm

variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]

/-- Riesz duality identifies a bounded form with a bounded operator isometrically.
The convention is `⟪toOperator b u, v⟫ = b u v`. -/
def toOperator : BoundedForm Q →ₗᵢ⋆[ℂ] Q →L[ℂ] Q :=
  (InnerProductSpace.toDual ℂ Q).symm.toLinearIsometry.postcomp

theorem toOperator_pairing (b : BoundedForm Q) (u v : Q) :
    ⟪toOperator b u, v⟫_ℂ = b u v :=
  InnerProductSpace.continuousLinearMapOfBilin_apply b u v

end MathPhys.BoundedForm

namespace MathPhys.CoerciveForm

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def rieszUnit (q : CoerciveForm Q H) : (Q →L[ℂ] Q)ˣ where
  val := q.riesz
  inv := q.inverse
  val_inv := ContinuousLinearMap.ext q.inverse_right
  inv_val := ContinuousLinearMap.ext q.inverse_left

theorem inverse_eq_ringInverse (q : CoerciveForm Q H) :
    q.inverse = Ring.inverse q.riesz := (Ring.inverse_unit (rieszUnit q)).symm

/-- The Riesz operator can be read from any bounded form with the same pairings. -/
theorem riesz_eq_toOperator (q : CoerciveForm Q H) (b : BoundedForm Q)
    (hb : ∀ u v, b u v = q.shifted u v) : q.riesz = BoundedForm.toOperator b := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℂ
  intro v
  rw [BoundedForm.toOperator_pairing, ← q.riesz.adjoint_inner_right,
    q.riesz_spec.2.1, ← q.riesz_spec.1]
  exact (hb u v).symm

variable {X : Type*} [TopologicalSpace X] (q : X → CoerciveForm Q H)

theorem continuous_inverse (h : Continuous (fun x => (q x).riesz)) :
    Continuous (fun x => (q x).inverse) := by
  simp_rw [inverse_eq_ringInverse]
  apply continuous_iff_continuousAt.mpr
  intro x
  have hi : ContinuousAt (Ring.inverse : (Q →L[ℂ] Q) → Q →L[ℂ] Q) (q x).riesz :=
    NormedRing.inverse_continuousAt (rieszUnit (q x))
  exact ContinuousAt.comp (f := fun y : X => (q y).riesz) (x := x) hi h.continuousAt

theorem continuous_riesz_of_form (b : X → BoundedForm Q) (hb : Continuous b)
    (he : ∀ x u v, b x u v = (q x).shifted u v) :
    Continuous (fun x => (q x).riesz) := by
  have h : (fun x => (q x).riesz) = fun x => BoundedForm.toOperator (b x) :=
    funext (fun x => (q x).riesz_eq_toOperator (b x) (he x))
  rw [h]
  exact BoundedForm.toOperator.continuous.comp hb

variable [CompleteSpace H]

/-- The form resolvent varies continuously when the embedding and Riesz operator do. -/
theorem continuous_resolvent (hJ : Continuous (fun x => (q x).embedding))
    (hB : Continuous (fun x => (q x).riesz)) :
    Continuous (fun x => (q x).resolvent) :=
  hJ.clm_comp ((continuous_inverse q hB).clm_comp
    (ContinuousLinearMap.adjoint.continuous.comp hJ))

/-- Continuity can be checked directly on the bounded shifted form. -/
theorem continuous_resolvent_of_form (hJ : Continuous (fun x => (q x).embedding))
    (b : X → BoundedForm Q) (hb : Continuous b)
    (he : ∀ x u v, b x u v = (q x).shifted u v) :
    Continuous (fun x => (q x).resolvent) :=
  continuous_resolvent q hJ (continuous_riesz_of_form q b hb he)

/-- An explicit continuously varying operator representing the shifted form is sufficient. -/
theorem continuous_resolvent_of_operator (hJ : Continuous (fun x => (q x).embedding))
    (B : X → Q →L[ℂ] Q) (hB : Continuous B)
    (he : ∀ x u v, (q x).shifted u v = ⟪u, B x v⟫_ℂ) :
    Continuous (fun x => (q x).resolvent) := by
  apply continuous_resolvent q hJ
  have h : (fun x => (q x).riesz) = B := by
    funext x
    apply ContinuousLinearMap.ext
    intro v
    apply ext_inner_left ℂ
    intro u
    exact ((q x).riesz_spec.1 u v).symm.trans (he x u v)
  rwa [h]

/-- A contraction embedding and a uniform positive lower constant bound the resolvent. -/
theorem resolvent_norm_le_inv (q : CoerciveForm Q H) {a : ℝ} (ha : 0 < a)
    (hJ : ‖q.embedding‖ ≤ 1) (hlower : a ≤ q.lower) : ‖q.resolvent‖ ≤ a⁻¹ := by
  apply q.resolvent_norm_le.trans
  calc
    ‖q.embedding‖ ^ 2 / q.lower ≤ 1 / q.lower := by
      apply div_le_div_of_nonneg_right _ q.lower_pos.le
      nlinarith [norm_nonneg q.embedding]
    _ ≤ 1 / a := one_div_le_one_div_of_le ha hlower
    _ = a⁻¹ := one_div a

end MathPhys.CoerciveForm
