module

public import StrongCoupling.Fock.Quadratic.Domain

/-!
# Weighted sums of squared fields

The weights are summable and nonnegative. The series converges in
bounded-form norm on number energy coordinates, so arbitrary mixed
matrix elements can be evaluated term by term.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys
open scoped InnerProductSpace
namespace Fock
variable {L : Type*}

def fieldGraphPairing (f : OneParticleSpace) : Form Space :=
  ((innerₛₗ ℂ).comp (numberEnergy.fieldMap f).toLinearMap).compl₂ (numberEnergy.fieldMap f).toLinearMap

theorem fieldGraphPairing_bound (f : OneParticleSpace) (u v : Space) :
    ‖fieldGraphPairing f u v‖ ≤ (4 * ‖f‖ ^ 2) * ‖u‖ * ‖v‖ := by
  change ‖inner ℂ (numberEnergy.fieldMap f u) (numberEnergy.fieldMap f v)‖ ≤ _
  calc
    _ ≤ ‖numberEnergy.fieldMap f u‖ * ‖numberEnergy.fieldMap f v‖ := norm_inner_le_norm _ _
    _ ≤ ((2 * ‖f‖) * ‖u‖) * ((2 * ‖f‖) * ‖v‖) := by
      exact mul_le_mul (numberEnergy.fieldMap_bound f u) (numberEnergy.fieldMap_bound f v)
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Gram form of a field acting on number energy coordinates. -/
def fieldNumberGraphForm (f : OneParticleSpace) : BoundedForm Space :=
  Form.toBounded (fieldGraphPairing f) (by positivity) (fieldGraphPairing_bound f)

@[simp] theorem fieldNumberGraphForm_apply (f : OneParticleSpace) (u v : Space) :
    fieldNumberGraphForm f u v = inner ℂ (numberEnergy.fieldMap f u) (numberEnergy.fieldMap f v) := rfl

theorem fieldNumberGraphForm_norm_le (f : OneParticleSpace) : ‖fieldNumberGraphForm f‖ ≤ 4 * ‖f‖ ^ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity)
  intro u v
  exact fieldGraphPairing_bound f u v

def weightedFieldTerm (b : HilbertBasis L ℂ OneParticleSpace) (t : L → ℝ) (j : L) :
    BoundedForm Space := (t j : ℂ) • fieldNumberGraphForm (b j)

private theorem weightedFieldTerm_norm_le (b : HilbertBasis L ℂ OneParticleSpace)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (j : L) :
    ‖weightedFieldTerm b t j‖ ≤ 4 * t j := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ (mul_nonneg (by norm_num) (ht j))
  intro u v
  change ‖(t j : ℂ) * inner ℂ (numberEnergy.fieldMap (b j) u) (numberEnergy.fieldMap (b j) v)‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ht j)]
  have h : ‖inner ℂ (numberEnergy.fieldMap (b j) u) (numberEnergy.fieldMap (b j) v)‖ ≤ 4 * ‖u‖ * ‖v‖ := by
    have hb := fieldGraphPairing_bound (b j) u v
    change ‖inner ℂ (numberEnergy.fieldMap (b j) u) (numberEnergy.fieldMap (b j) v)‖ ≤
      (4 * ‖b j‖ ^ 2) * ‖u‖ * ‖v‖ at hb
    simpa only [b.orthonormal.norm_eq_one j, one_pow, mul_one] using hb
  calc
    _ ≤ t j * (4 * ‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_left h (ht j)
    _ = _ := by ring

/-- Absolute convergence in bounded-form norm, using the trace-summable mode weights. -/
theorem weightedFieldForm_summable (b : HilbertBasis L ℂ OneParticleSpace)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) :
    Summable (fun j => (t j : ℂ) • fieldNumberGraphForm (b j)) := by
  change Summable (weightedFieldTerm b t)
  exact Summable.of_norm_bounded (f := weightedFieldTerm b t)
    (g := fun j => 4 * t j) (hs.mul_left 4) (weightedFieldTerm_norm_le b t ht)

/-- Trace-weighted sum of the field Gram forms. -/
def weightedFieldForm (b : HilbertBasis L ℂ OneParticleSpace) (t : L → ℝ) :
    BoundedForm Space :=
  ∑' j, weightedFieldTerm b t j

/-- Uniform graph norm bound from summability of the weights. -/
theorem weightedFieldForm_norm_le (b : HilbertBasis L ℂ OneParticleSpace)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) :
    ‖weightedFieldForm b t‖ ≤ 4 * ∑' j, t j :=
  tsum_of_norm_bounded (f := weightedFieldTerm b t) (g := fun j => 4 * t j)
    (hs.hasSum.mul_left 4) (weightedFieldTerm_norm_le b t ht)

private def numberGraphFormEvaluation (u v : Space) :
    BoundedForm Space →L[ℂ] ℂ :=
  (ContinuousLinearMap.apply ℂ ℂ v).comp
    (ContinuousLinearMap.apply' (Space →L[ℂ] ℂ) (starRingEnd ℂ) u)

/-- Actual mixed coefficient series, obtained by continuous evaluation of the convergent form sum. -/
theorem weightedFieldForm_hasSum (b : HilbertBasis L ℂ OneParticleSpace)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (u v : Space) :
    HasSum (fun j => (t j : ℂ) * inner ℂ (numberEnergy.fieldMap (b j) u) (numberEnergy.fieldMap (b j) v))
      (weightedFieldForm b t u v) := by
  have h := (weightedFieldForm_summable b t ht hs).hasSum.mapL (numberGraphFormEvaluation u v)
  simpa only [numberGraphFormEvaluation, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.apply_apply', smul_apply,
    smul_eq_mul, fieldNumberGraphForm_apply, weightedFieldForm, weightedFieldTerm] using h

/-- The mixed scalar series of the bounded quadratic field. -/
theorem weightedFieldForm_apply (b : HilbertBasis L ℂ OneParticleSpace)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (u v : Space) :
    weightedFieldForm b t u v = ∑' j, (t j : ℂ) *
      inner ℂ (numberEnergy.fieldMap (b j) u) (numberEnergy.fieldMap (b j) v) :=
  (weightedFieldForm_hasSum b t ht hs u v).tsum_eq.symm

/-- Real mode weights give the required Hermitian form. -/
theorem weightedFieldForm_hermitian (b : HilbertBasis L ℂ OneParticleSpace)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (u v : Space) :
    weightedFieldForm b t u v = star (weightedFieldForm b t v u) := by
  rw [weightedFieldForm_apply b t ht hs u v, weightedFieldForm_apply b t ht hs v u, tsum_star]
  apply tsum_congr
  intro j
  simp only [← starRingEnd_apply, map_mul, Complex.conj_ofReal, inner_conj_symm]

/-- The real diagonal of the actual weighted field form. -/
def weightedFieldEnergy (b : HilbertBasis L ℂ OneParticleSpace) (t : L → ℝ)
    (u : Space) : ℝ := (weightedFieldForm b t u u).re

private theorem fock_inner_self (x : Space) :
    inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

/-- Exact norm-square series for the real energy. -/
theorem weightedFieldEnergy_hasSum (b : HilbertBasis L ℂ OneParticleSpace)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (u : Space) :
    HasSum (fun j => t j * ‖numberEnergy.fieldMap (b j) u‖ ^ 2) (weightedFieldEnergy b t u) := by
  have h := (weightedFieldForm_hasSum b t ht hs u u).mapL Complex.reCLM
  apply h.congr_fun
  intro j
  change t j * ‖numberEnergy.fieldMap (b j) u‖ ^ 2 =
    ((t j : ℂ) * inner ℂ (numberEnergy.fieldMap (b j) u) (numberEnergy.fieldMap (b j) u)).re
  rw [fock_inner_self]
  simp only [← Complex.ofReal_mul, Complex.ofReal_re]

theorem weightedFieldEnergy_nonneg (b : HilbertBasis L ℂ OneParticleSpace)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (u : Space) :
    0 ≤ weightedFieldEnergy b t u := by
  rw [← (weightedFieldEnergy_hasSum b t ht hs u).tsum_eq]
  exact tsum_nonneg (fun j => mul_nonneg (ht j) (sq_nonneg _))

/-- Continuity on the number graph, inherited from the bounded form. -/
theorem weightedFieldEnergy_continuous (b : HilbertBasis L ℂ OneParticleSpace) (t : L → ℝ) :
    Continuous (weightedFieldEnergy b t) := by
  have h : Continuous (fun u : Space => weightedFieldForm b t u u) :=
    (ContinuousLinearMap.continuous (weightedFieldForm b t)).clm_apply continuous_id
  exact Complex.continuous_re.comp h

/-- Explicit absolute convergence of the mixed coefficient series. -/
theorem weightedFieldForm_summable_norm (b : HilbertBasis L ℂ OneParticleSpace)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (u v : Space) :
    Summable (fun j => ‖(t j : ℂ) *
      inner ℂ (numberEnergy.fieldMap (b j) u) (numberEnergy.fieldMap (b j) v)‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun j => ?_) (((hs.mul_left 4).mul_right ‖u‖).mul_right ‖v‖)
  have h := ContinuousLinearMap.le_opNorm₂ (weightedFieldTerm b t j) u v
  change ‖(t j : ℂ) * inner ℂ (numberEnergy.fieldMap (b j) u) (numberEnergy.fieldMap (b j) v)‖ ≤
    ‖weightedFieldTerm b t j‖ * ‖u‖ * ‖v‖ at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (weightedFieldTerm_norm_le b t ht j) (norm_nonneg u)) (norm_nonneg v))

end Fock

end
