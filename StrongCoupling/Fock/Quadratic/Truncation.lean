module

public import StrongCoupling.Fock.Quadratic.Bound

/-!
# Finite field truncations and the trace tail
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys
open scoped InnerProductSpace Classical
namespace Fock
variable {L : Type*}

/-- The unchanged mode weights outside a finite cutoff. -/
def fieldWeightTail (t : L → ℝ) (s : Finset L) : L → ℝ := ((s : Set L)ᶜ).indicator t

def fieldTraceTail (t : L → ℝ) (s : Finset L) : ℝ := ∑' j, fieldWeightTail t s j

lemma fieldWeightTail_nonneg (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (s : Finset L) (j : L) :
    0 ≤ fieldWeightTail t s j := by
  by_cases hj : j ∈ s <;> simp [fieldWeightTail, Set.indicator, hj, ht j]

lemma fieldWeightTail_le (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (s : Finset L) (j : L) :
    fieldWeightTail t s j ≤ t j := by
  by_cases hj : j ∈ s <;> simp [fieldWeightTail, Set.indicator, hj, ht j]

lemma fieldWeightTail_summable (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (s : Finset L) :
    Summable (fieldWeightTail t s) :=
  Summable.of_nonneg_of_le (fieldWeightTail_nonneg t ht s) (fieldWeightTail_le t ht s) hs

lemma fieldTraceTail_nonneg (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (s : Finset L) :
    0 ≤ fieldTraceTail t s := tsum_nonneg (fieldWeightTail_nonneg t ht s)

/-- Existing finite-complement summation gives the trace tail. -/
theorem fieldTraceTail_eq (t : L → ℝ) (hs : Summable t) (s : Finset L) :
    fieldTraceTail t s = (∑' j, t j) - ∑ j ∈ s, t j := by
  have h := hs.sum_add_tsum_compl (s := s)
  rw [tsum_subtype] at h
  change (∑ j ∈ s, t j) + fieldTraceTail t s = ∑' j, t j at h
  linarith

/-- The finite field energy uses the field maps, with no replacement operator. -/
def truncatedFieldEnergy (b : HilbertBasis L ℂ OneParticleSpace) (t : L → ℝ)
    (s : Finset L) (u : Space) : ℝ :=
  ∑ j ∈ s, t j * ‖numberEnergy.fieldMap (b j) u‖ ^ 2

/-- Exact finite-plus-tail decomposition on the whole number graph. -/
theorem weightedFieldEnergy_eq_trunc_add_tail (b : HilbertBasis L ℂ OneParticleSpace)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (s : Finset L)
    (u : Space) :
    weightedFieldEnergy b t u = truncatedFieldEnergy b t s u +
      weightedFieldEnergy b (fieldWeightTail t s) u := by
  have hE := weightedFieldEnergy_hasSum b t ht hs u
  have h := hE.summable.sum_add_tsum_compl (s := s)
  rw [tsum_subtype ((s : Set L)ᶜ)
    (fun j : L => t j * ‖numberEnergy.fieldMap (b j) u‖ ^ 2), hE.tsum_eq] at h
  have he : ((s : Set L)ᶜ).indicator (fun j => t j * ‖numberEnergy.fieldMap (b j) u‖ ^ 2) =
      (fun j => fieldWeightTail t s j * ‖numberEnergy.fieldMap (b j) u‖ ^ 2) := by
    funext j
    by_cases hj : j ∈ s <;> simp [fieldWeightTail, Set.indicator, hj]
  rw [he, (weightedFieldEnergy_hasSum b (fieldWeightTail t s)
    (fieldWeightTail_nonneg t ht s) (fieldWeightTail_summable t ht hs s) u).tsum_eq] at h
  exact h.symm

/-- Truncating a nonnegative quadratic field leaves a nonnegative trace tail. -/
theorem weightedFieldEnergy_sub_trunc_nonneg (b : HilbertBasis L ℂ OneParticleSpace)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (s : Finset L)
    (u : Space) : 0 ≤ weightedFieldEnergy b t u - truncatedFieldEnergy b t s u := by
  rw [weightedFieldEnergy_eq_trunc_add_tail b t ht hs s u, add_sub_cancel_left]
  exact weightedFieldEnergy_nonneg b (fieldWeightTail t s)
    (fieldWeightTail_nonneg t ht s) (fieldWeightTail_summable t ht hs s) u

/-- The number/trace-tail estimate with an explicit tail eigenvalue bound. -/
theorem weightedFieldEnergy_sub_trunc_le (b : HilbertBasis L ℂ OneParticleSpace)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (s : Finset L)
    (c : ℝ) (hc : 0 ≤ c) (htc : ∀ j ∉ s, t j ≤ c) (u : Space) :
    weightedFieldEnergy b t u - truncatedFieldEnergy b t s u ≤
      4 * c * ‖numberRootMap u‖ ^ 2 +
        2 * fieldTraceTail t s * ‖numberEmbedding u‖ ^ 2 := by
  have hb (j : L) : fieldWeightTail t s j ≤ c := by
    by_cases hj : j ∈ s
    · simpa [fieldWeightTail, Set.indicator, hj] using hc
    · simpa [fieldWeightTail, Set.indicator, hj] using htc j hj
  rw [weightedFieldEnergy_eq_trunc_add_tail b t ht hs s u, add_sub_cancel_left]
  exact weightedFieldEnergy_le_number_trace b (fieldWeightTail t s)
    (fieldWeightTail_nonneg t ht s) (fieldWeightTail_summable t ht hs s) c hc hb u

theorem truncatedFieldEnergy_continuous (b : HilbertBasis L ℂ OneParticleSpace)
    (t : L → ℝ) (s : Finset L) : Continuous (truncatedFieldEnergy b t s) := by
  unfold truncatedFieldEnergy
  fun_prop

/-- Every remaining mode weight is bounded by the nonnegative trace tail. -/
lemma fieldWeightTail_le_traceTail (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t)
    (s : Finset L) (j : L) : fieldWeightTail t s j ≤ fieldTraceTail t s :=
  (fieldWeightTail_summable t ht hs s).le_tsum j (fun k _ => fieldWeightTail_nonneg t ht s k)

/-- The tail bound in the form used by the quadratic minmax convergence proof. -/
theorem weightedFieldEnergy_sub_trunc_le_trace (b : HilbertBasis L ℂ OneParticleSpace)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (s : Finset L)
    (u : Space) :
    weightedFieldEnergy b t u - truncatedFieldEnergy b t s u ≤
      4 * fieldTraceTail t s * ‖numberRootMap u‖ ^ 2 +
        2 * fieldTraceTail t s * ‖numberEmbedding u‖ ^ 2 := by
  apply weightedFieldEnergy_sub_trunc_le b t ht hs s (fieldTraceTail t s) (fieldTraceTail_nonneg t ht s)
  intro j hj
  simpa only [fieldWeightTail, Set.indicator_of_mem (show j ∈ (s : Set L)ᶜ from hj)] using
    fieldWeightTail_le_traceTail t ht hs s j

/-- Mode weights retained by the finite cutoff. -/
def fieldWeightCutoff (t : L → ℝ) (s : Finset L) : L → ℝ := (s : Set L).indicator t

lemma fieldWeightCutoff_nonneg (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (s : Finset L) (j : L) :
    0 ≤ fieldWeightCutoff t s j := by
  by_cases hj : j ∈ s <;> simp [fieldWeightCutoff, Set.indicator, hj, ht j]

lemma fieldWeightCutoff_le (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (s : Finset L) (j : L) :
    fieldWeightCutoff t s j ≤ t j := by
  by_cases hj : j ∈ s <;> simp [fieldWeightCutoff, Set.indicator, hj, ht j]

lemma fieldWeightCutoff_summable (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (s : Finset L) :
    Summable (fieldWeightCutoff t s) :=
  Summable.of_nonneg_of_le (fieldWeightCutoff_nonneg t ht s) (fieldWeightCutoff_le t ht s) hs

/-- Exact finite field sum on the whole domain. -/
theorem weightedFieldEnergy_cutoff (b : HilbertBasis L ℂ OneParticleSpace)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (s : Finset L)
    (u : Space) :
    weightedFieldEnergy b (fieldWeightCutoff t s) u = truncatedFieldEnergy b t s u := by
  have hE := weightedFieldEnergy_hasSum b (fieldWeightCutoff t s)
    (fieldWeightCutoff_nonneg t ht s) (fieldWeightCutoff_summable t ht hs s) u
  have hf : HasSum (fun j => fieldWeightCutoff t s j * ‖numberEnergy.fieldMap (b j) u‖ ^ 2)
      (∑ j ∈ s, fieldWeightCutoff t s j * ‖numberEnergy.fieldMap (b j) u‖ ^ 2) :=
    hasSum_sum_of_ne_finset_zero (fun j hj => by simp [fieldWeightCutoff, Set.indicator, hj])
  have he : (∑ j ∈ s, fieldWeightCutoff t s j * ‖numberEnergy.fieldMap (b j) u‖ ^ 2) =
      truncatedFieldEnergy b t s u := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [fieldWeightCutoff, Set.indicator, hj]
  rw [he] at hf
  exact hE.unique hf

end Fock

end
