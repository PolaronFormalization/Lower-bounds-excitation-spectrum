module

public import Froehlich.FormFactor.TailVector
public import MathPhys.QFT.Fock.MomentumForm
public import MathPhys.Analysis.Forms.RelativeBound

/-!
# Auxiliary commutator estimates for the singular interaction

Split the coefficient at the explicit radius `R = 1 + 768π α`. Below
`R` use the ordinary field form. Above `R`, the vector coefficients
`gⱼ = 1_{‖k‖>R} √α kⱼ/‖k‖³` define the momentum commutator form.
The high part has relative energy-norm bound at most `1/4`; the low
part has arbitrarily small relative free-energy bound.

The resulting form is an explicit comparison used to prove Cauchy and
relative bounds for cutoff fields. The canonical fiber interaction is
defined by their ultraviolet limit; uniqueness of that limit identifies
it with this comparison form.
-/

@[expose] public section

noncomputable section

open scoped NNReal

namespace Froehlich.Interaction

/-- A fixed splitting radius large enough for a small ultraviolet tail. -/
def splitRadius (α : ℝ≥0) : ℝ := 1 + 768 * Real.pi * (α : ℝ)

theorem splitRadius_pos (α : ℝ≥0) : 0 < splitRadius α := by
  unfold splitRadius
  positivity

/-- The remainder in the relative bound for the singular interaction. -/
def remainder (α : ℝ≥0) : ℝ := 16 * Real.pi * (α : ℝ) * splitRadius α + 1 / 4

theorem remainder_nonneg (α : ℝ≥0) : 0 ≤ remainder α := by
  unfold remainder
  have hr := (splitRadius_pos α).le
  positivity

theorem tail_small (α : ℝ≥0) :
    (∑ j : Fin 3, ‖tailVector α (splitRadius α) (splitRadius_pos α) j‖ ^ 2) ≤ 1 / 64 := by
  apply (tailVector_sum_norm_sq_le α (splitRadius α) (splitRadius_pos α)).trans
  apply (div_le_iff₀ (splitRadius_pos α)).mpr
  unfold splitRadius
  linarith

variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
variable (d : Fock.KineticEnergy Q (Fin 3))

/-- The low field plus the square-integrable ultraviolet commutator form. -/
def form (α : ℝ≥0) : MathPhys.Form Q :=
  d.fieldForm (cutoffL2 α (splitRadius α)) +
    d.momentumForm (tailVector α (splitRadius α) (splitRadius_pos α))

theorem form_hermitian (α : ℝ≥0) : (form d α).IsHermitian :=
  (d.fieldForm_hermitian _).add (d.momentumForm_hermitian _)

/-- The singular interaction has relative free-energy bound at most one half. -/
theorem form_relative_bound (α : ℝ≥0) (u : Q) :
    ‖form d α u u‖ ≤ (1 / 2 : ℝ) * d.energy.form.diagonal u +
      remainder α * ‖d.energy.embedding u‖ ^ 2 := by
  have hlo := d.fieldForm_relative_bound (cutoffL2 α (splitRadius α))
    (by norm_num : (0 : ℝ) < 1 / 4) u
  rw [cutoffL2_norm_sq, max_eq_left (splitRadius_pos α).le] at hlo
  have hhi := d.momentumForm_small
    (tailVector α (splitRadius α) (splitRadius_pos α)) (tail_small α) u
  rw [d.energy.norm_sq] at hhi
  have hs := (norm_add_le (d.fieldForm (cutoffL2 α (splitRadius α)) u u)
    (d.momentumForm (tailVector α (splitRadius α) (splitRadius_pos α)) u u)).trans
      (add_le_add hlo hhi)
  change ‖form d α u u‖ ≤ _ at hs
  apply hs.trans_eq
  unfold remainder
  norm_num
  ring

/-- The closed semibounded total form on the unchanged free energy space. -/
def closedForm (α : ℝ≥0) : MathPhys.CoerciveForm Q Fock.Space :=
  d.energy.perturb (form d α) (form_hermitian d α) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) (remainder_nonneg α) (form_relative_bound d α)

@[simp] theorem closedForm_embedding (α : ℝ≥0) :
    (closedForm d α).embedding = d.energy.embedding := rfl

@[simp] theorem closedForm_form (α : ℝ≥0) :
    (closedForm d α).form = d.energy.form + form d α := rfl

@[simp] theorem closedForm_shift (α : ℝ≥0) :
    (closedForm d α).shift = remainder α + 1 := rfl

/-- The physical form domain is the free energy domain. -/
@[simp] theorem closedForm_domain (α : ℝ≥0) :
    (closedForm d α).domain = d.energy.toCoerciveForm.domain := rfl

end Froehlich.Interaction
