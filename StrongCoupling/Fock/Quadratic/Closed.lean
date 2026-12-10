module

public import StrongCoupling.Fock.Quadratic.Truncation

/-!
# The closed number-minus-field quadratic form

A strict upper bound below one for the mode weights controls the graph
norm. The energy space uses the library embedding (N + 1)⁻¹ᐟ².
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys
open scoped InnerProductSpace
namespace Fock
variable {L : Type*}

/-- The number-minus-quadratic-field form on the complete number graph. -/
def numberQuadraticPairing (b : HilbertBasis L ℂ OneParticleSpace) (t : L → ℝ) :
    Form Space :=
  ((innerₛₗ ℂ).comp numberRootMap.toLinearMap).compl₂ numberRootMap.toLinearMap -
    (1/4 : ℂ) • BoundedForm.toForm (weightedFieldForm b t)

theorem numberQuadraticPairing_apply (b : HilbertBasis L ℂ OneParticleSpace)
    (t : L → ℝ) (u v : Space) :
    numberQuadraticPairing b t u v = inner ℂ (numberRootMap u) (numberRootMap v) -
      (1/4 : ℂ) * weightedFieldForm b t u v := rfl

def numberQuadraticEnergy (b : HilbertBasis L ℂ OneParticleSpace) (t : L → ℝ)
    (u : Space) : ℝ := ‖numberRootMap u‖ ^ 2 - (1/4 : ℝ) * weightedFieldEnergy b t u

def truncatedNumberQuadraticEnergy (b : HilbertBasis L ℂ OneParticleSpace) (t : L → ℝ)
    (s : Finset L) (u : Space) : ℝ :=
  ‖numberRootMap u‖ ^ 2 - (1/4 : ℝ) * truncatedFieldEnergy b t s u

private theorem weightedFieldForm_self (b : HilbertBasis L ℂ OneParticleSpace)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (u : Space) :
    weightedFieldForm b t u u = (weightedFieldEnergy b t u : ℂ) := by
  apply Complex.ext
  · rfl
  · have h := congrArg Complex.im (weightedFieldForm_hermitian b t ht hs u u)
    change (weightedFieldForm b t u u).im = 0
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith

/-- Exact identification with the real diagonal of the sesquilinear form. -/
theorem numberQuadraticPairing_self (b : HilbertBasis L ℂ OneParticleSpace)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (u : Space) :
    numberQuadraticPairing b t u u = (numberQuadraticEnergy b t u : ℂ) := by
  have hi (x : Space) : inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  rw [numberQuadraticPairing_apply, hi, weightedFieldForm_self b t ht hs u]
  unfold numberQuadraticEnergy
  push_cast
  ring

theorem numberQuadraticPairing_hermitian (b : HilbertBasis L ℂ OneParticleSpace)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (u v : Space) :
    numberQuadraticPairing b t u v = star (numberQuadraticPairing b t v u) := by
  have hc : starRingEnd ℂ (1/4 : ℂ) = (1/4 : ℂ) := by
    rw [show (1/4 : ℂ) = ((1/4 : ℝ) : ℂ) by norm_num]
    exact Complex.conj_ofReal _
  simp only [numberQuadraticPairing_apply, ← starRingEnd_apply, map_sub, map_mul,
    inner_conj_symm, hc]
  rw [weightedFieldForm_hermitian b t ht hs u v]
  rfl

theorem numberQuadraticEnergy_continuous (b : HilbertBasis L ℂ OneParticleSpace) (t : L → ℝ) :
    Continuous (numberQuadraticEnergy b t) := by
  unfold numberQuadraticEnergy
  exact (numberRootMap.continuous.norm.pow 2).sub
    ((weightedFieldEnergy_continuous b t).const_mul (1/4 : ℝ))

/-- The sharp number-coercive lower bound. -/
theorem numberQuadraticEnergy_lower (b : HilbertBasis L ℂ OneParticleSpace)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t)
    (c : ℝ) (hc : 0 ≤ c) (htc : ∀ j, t j ≤ c) (u : Space) :
    (1-c) * ‖numberRootMap u‖ ^ 2 - (1/2 : ℝ) * (∑' j, t j) *
      ‖numberEmbedding u‖ ^ 2 ≤ numberQuadraticEnergy b t u := by
  have h := weightedFieldEnergy_le_number_trace b t ht hs c hc htc u
  unfold numberQuadraticEnergy
  nlinarith

/-- The finite approximants are ordered above the full form and below the number form. -/
theorem numberQuadraticEnergy_order (b : HilbertBasis L ℂ OneParticleSpace)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (s : Finset L)
    (u : Space) :
    numberQuadraticEnergy b t u ≤ truncatedNumberQuadraticEnergy b t s u ∧
      truncatedNumberQuadraticEnergy b t s u ≤ ‖numberRootMap u‖ ^ 2 := by
  have htail := weightedFieldEnergy_sub_trunc_nonneg b t ht hs s u
  have hf : 0 ≤ truncatedFieldEnergy b t s u :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (ht j) (sq_nonneg _))
  unfold numberQuadraticEnergy truncatedNumberQuadraticEnergy
  constructor <;> nlinarith

/-- The trace-tail estimate with its stated (unweakened) constants. -/
theorem numberQuadraticEnergy_tail (b : HilbertBasis L ℂ OneParticleSpace)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (s : Finset L)
    (u : Space) :
    0 ≤ truncatedNumberQuadraticEnergy b t s u - numberQuadraticEnergy b t u ∧
      truncatedNumberQuadraticEnergy b t s u - numberQuadraticEnergy b t u ≤
        fieldTraceTail t s * (‖numberRootMap u‖ ^ 2 +
          ‖numberEmbedding u‖ ^ 2) := by
  have h0 := weightedFieldEnergy_sub_trunc_nonneg b t ht hs s u
  have h1 := weightedFieldEnergy_sub_trunc_le_trace b t ht hs s u
  have h2 := mul_nonneg (fieldTraceTail_nonneg t ht s)
    (sq_nonneg ‖numberEmbedding u‖)
  unfold numberQuadraticEnergy truncatedNumberQuadraticEnergy
  constructor <;> nlinarith

/-- Joint graph continuity of the sesquilinear form. -/
theorem numberQuadraticPairing_continuous (b : HilbertBasis L ℂ OneParticleSpace) (t : L → ℝ) :
    Continuous (fun p : Space × Space =>
      numberQuadraticPairing b t p.1 p.2) := by
  have h : Continuous (fun p : Space × Space =>
      weightedFieldForm b t p.1 p.2) :=
    BoundedForm.continuous _
  simp only [numberQuadraticPairing_apply]
  exact ((numberRootMap.continuous.comp continuous_fst).inner
    (numberRootMap.continuous.comp continuous_snd)).sub (h.const_mul (1/4 : ℂ))

/-- The shifted form norm is equivalent to the complete number-graph norm. -/
theorem numberQuadraticEnergy_shift_bounds (b : HilbertBasis L ℂ OneParticleSpace)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t)
    (c : ℝ) (hc : 0 ≤ c) (htc : ∀ j, t j ≤ c) (u : Space) :
    (1-c) * ‖u‖ ^ 2 ≤ numberQuadraticEnergy b t u +
      ((1/2 : ℝ) * (∑' j, t j) + 1) * ‖numberEmbedding u‖ ^ 2 ∧
    numberQuadraticEnergy b t u + ((1/2 : ℝ) * (∑' j, t j) + 1) *
      ‖numberEmbedding u‖ ^ 2 ≤
      ((1/2 : ℝ) * (∑' j, t j) + 1) * ‖u‖ ^ 2 := by
  have hL := numberQuadraticEnergy_lower b t ht hs c hc htc u
  have hU : numberQuadraticEnergy b t u ≤ ‖numberRootMap u‖ ^ 2 := by
    unfold numberQuadraticEnergy
    nlinarith [weightedFieldEnergy_nonneg b t ht hs u]
  have h0 := mul_nonneg hc (sq_nonneg ‖numberEmbedding u‖)
  have hT : 0 ≤ ∑' j, t j := tsum_nonneg ht
  have h1 := mul_nonneg hT (sq_nonneg ‖numberRootMap u‖)
  rw [numberCoordinates_norm_sq]
  constructor <;> nlinarith

/-- Closedness data built entirely from the proved original-domain estimates.
The existing energy-space theorem supplies completeness, without a new completion. -/
def numberQuadraticCoerciveForm (b : HilbertBasis L ℂ OneParticleSpace)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t)
    (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) (htc : ∀ j, t j ≤ c) :
    CoerciveForm Space Space where
  embedding := numberEmbedding
  embedding_injective := numberEmbedding_injective
  embedding_dense := numberEmbedding_dense
  form := numberQuadraticPairing b t
  hermitian := numberQuadraticPairing_hermitian b t ht hs
  continuous_form := numberQuadraticPairing_continuous b t
  shift := (1/2 : ℝ) * (∑' j, t j) + 1
  lower := 1-c
  upper := (1/2 : ℝ) * (∑' j, t j) + 1
  lower_pos := sub_pos.mpr hc1
  lower_le_upper := by
    have hT : 0 ≤ ∑' j, t j := tsum_nonneg ht
    nlinarith
  lower_bound u := by
    rw [Form.diagonal, numberQuadraticPairing_self b t ht hs u, Complex.ofReal_re]
    exact (numberQuadraticEnergy_shift_bounds b t ht hs c hc htc u).1
  upper_bound u := by
    rw [Form.diagonal, numberQuadraticPairing_self b t ht hs u, Complex.ofReal_re]
    exact (numberQuadraticEnergy_shift_bounds b t ht hs c hc htc u).2

/-- Completeness of the shifted energy space follows from the norm equivalence. -/
theorem numberQuadraticEnergySpace_complete (b : HilbertBasis L ℂ OneParticleSpace)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t)
    (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) (htc : ∀ j, t j ≤ c) :
    CompleteSpace (CoerciveForm.EnergySpace (numberQuadraticCoerciveForm b t ht hs c hc hc1 htc)) :=
  inferInstance

/-- The closed quadratic form has precisely the square-root number domain. -/
theorem numberQuadraticCoerciveForm_domain (b : HilbertBasis L ℂ OneParticleSpace)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t)
    (c : ℝ) (hc : 0 ≤ c) (hc1 : c < 1) (htc : ∀ j, t j ≤ c) :
    (numberQuadraticCoerciveForm b t ht hs c hc hc1 htc).domain =
      NumberRoot := by
  ext u
  exact Set.ext_iff.mp numberEmbedding_range u

end Fock

end
