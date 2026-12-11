module

public import StrongCoupling.Classical.Hessian.Trace
public import StrongCoupling.Fock.Quadratic.Variational

/-!
# The internal Bogoliubov quadratic form

The translation weights vanish. On the other modes the field weights
are the eigenvalues of K. The number term acts on every mode.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys StrongCoupling.Pekar
open Filter
open Fock
open scoped InnerProductSpace Topology
namespace StrongCoupling.Bogoliubov

/-- L = K − Π vanishes on translations and has internal eigenvalues κⱼ. -/
def quadraticFieldWeight : Fin 3 ⊕ ℕ → ℝ :=
  Sum.elim (fun _ => 0) internalResponseEigenvalue

def quadraticTrace : ℝ := ∑' n, internalResponseEigenvalue n

lemma quadraticFieldWeight_nonneg (i : Fin 3 ⊕ ℕ) : 0 ≤ quadraticFieldWeight i := by
  cases i with
  | inl j => exact le_rfl
  | inr n => exact (internalResponseEigenvalue_pos n).le

lemma quadraticFieldWeight_le (i : Fin 3 ⊕ ℕ) :
    quadraticFieldWeight i ≤ internalResponseEigenvalue 0 := by
  cases i with
  | inl j => exact (internalResponseEigenvalue_pos 0).le
  | inr n => exact internalResponseEigenvalue_antitone (Nat.zero_le n)

/-- The trace omits exactly the three translation directions, with no change of normalization. -/
theorem quadraticFieldWeight_hasSum : HasSum quadraticFieldWeight quadraticTrace := by
  have h0 : HasSum (quadraticFieldWeight ∘ Sum.inl) (0 : ℝ) := hasSum_zero
  have hk : HasSum (quadraticFieldWeight ∘ Sum.inr) quadraticTrace :=
    internalResponseEigenvalue_summable.hasSum
  simpa only [zero_add] using h0.sum hk

lemma quadraticFieldWeight_summable : Summable quadraticFieldWeight :=
  quadraticFieldWeight_hasSum.summable

lemma quadraticFieldWeight_tsum : (∑' i, quadraticFieldWeight i) = quadraticTrace :=
  quadraticFieldWeight_hasSum.tsum_eq

/-- The b₀ uses the unscaled number and field maps. -/
def quadraticEnergy (u : Space) : ℝ :=
  numberQuadraticEnergy hessianComplexBasis quadraticFieldWeight u

/-- The first M internal modes and residual translation and higher modes are not discarded. -/
def quadraticCutoff (M : ℕ) : Finset (Fin 3 ⊕ ℕ) := (Finset.range M).image Sum.inr

def quadraticTail (M : ℕ) : ℝ := fieldTraceTail quadraticFieldWeight (quadraticCutoff M)

def truncatedQuadraticEnergy (M : ℕ) (u : Space) : ℝ :=
  truncatedNumberQuadraticEnergy hessianComplexBasis quadraticFieldWeight (quadraticCutoff M) u

/-- Exact trace-tail formula with the zero-based Lean indexing of the positive modes. -/
theorem quadraticTail_eq (M : ℕ) :
    quadraticTail M = quadraticTrace - ∑ n ∈ Finset.range M, internalResponseEigenvalue n := by
  rw [quadraticTail, fieldTraceTail_eq _ quadraticFieldWeight_summable,
    quadraticFieldWeight_tsum, quadraticCutoff, Finset.sum_image]
  · rfl
  · intro i _ j _ h
    exact Sum.inr.inj h

lemma quadraticTail_nonneg (M : ℕ) : 0 ≤ quadraticTail M :=
  fieldTraceTail_nonneg _ quadraticFieldWeight_nonneg _

/-- Summability of the internal eigenvalues of K gives the vanishing tail for min–max convergence. -/
theorem quadraticTail_tendsto_zero : Tendsto quadraticTail atTop (nhds 0) := by
  have hp : Tendsto (fun M => ∑ n ∈ Finset.range M, internalResponseEigenvalue n)
      atTop (nhds quadraticTrace) := internalResponseEigenvalue_summable.hasSum.tendsto_sum_nat
  have he : quadraticTail =
      (fun M => quadraticTrace - ∑ n ∈ Finset.range M, internalResponseEigenvalue n) :=
    funext quadraticTail_eq
  rw [he]
  have hc : Tendsto (fun _ : ℕ => quadraticTrace) atTop (nhds quadraticTrace) :=
    tendsto_const_nhds
  simpa only [sub_self] using hc.sub hp

/-- Coercivity follows from the internal spectral gap. -/
theorem quadraticEnergy_lower (u : Space) :
    internalHessianFrequency ^ 2 * ‖numberRootMap u‖ ^ 2 -
      (1/2 : ℝ) * quadraticTrace * ‖numberEmbedding u‖ ^ 2 ≤
      quadraticEnergy u := by
  have h := numberQuadraticEnergy_lower hessianComplexBasis quadraticFieldWeight
    quadraticFieldWeight_nonneg quadraticFieldWeight_summable
    (internalResponseEigenvalue 0) (internalResponseEigenvalue_pos 0).le quadraticFieldWeight_le u
  simpa only [quadraticEnergy, internalHessianFrequency,
    Real.sq_sqrt (sub_pos.mpr (internalResponseEigenvalue_lt_one 0)).le,
    quadraticFieldWeight_tsum] using h

/-- The bounds on the internal eigenvalues of K give closedness. -/
def quadraticCoerciveForm : CoerciveForm Space Space :=
  numberQuadraticCoerciveForm hessianComplexBasis quadraticFieldWeight
    quadraticFieldWeight_nonneg quadraticFieldWeight_summable
    (internalResponseEigenvalue 0) (internalResponseEigenvalue_pos 0).le
    (internalResponseEigenvalue_lt_one 0) quadraticFieldWeight_le

theorem quadraticEnergySpace_complete : CompleteSpace (CoerciveForm.EnergySpace quadraticCoerciveForm) :=
  inferInstance

theorem quadraticCoerciveForm_domain :
    quadraticCoerciveForm.domain = (numberPower (1/2)).domain :=
  numberQuadraticCoerciveForm_domain hessianComplexBasis quadraticFieldWeight
    quadraticFieldWeight_nonneg quadraticFieldWeight_summable
    (internalResponseEigenvalue 0) (internalResponseEigenvalue_pos 0).le
    (internalResponseEigenvalue_lt_one 0) quadraticFieldWeight_le

/-- The truncated quadratic forms are ordered on the common domain. -/
theorem quadraticEnergy_order (M : ℕ) (u : Space) :
    quadraticEnergy u ≤ truncatedQuadraticEnergy M u ∧
      truncatedQuadraticEnergy M u ≤ ‖numberRootMap u‖ ^ 2 :=
  numberQuadraticEnergy_order hessianComplexBasis quadraticFieldWeight
    quadraticFieldWeight_nonneg quadraticFieldWeight_summable (quadraticCutoff M) u

/-- The trace-tail estimate, with no extra spectral or domain assumption. -/
theorem quadraticEnergy_tail (M : ℕ) (u : Space) :
    0 ≤ truncatedQuadraticEnergy M u - quadraticEnergy u ∧
      truncatedQuadraticEnergy M u - quadraticEnergy u ≤ quadraticTail M *
        (‖numberRootMap u‖ ^ 2 + ‖numberEmbedding u‖ ^ 2) :=
  numberQuadraticEnergy_tail hessianComplexBasis quadraticFieldWeight
    quadraticFieldWeight_nonneg quadraticFieldWeight_summable (quadraticCutoff M) u

/-- Finite cutoffs have complete form graphs on the very same domain. -/
def truncatedQuadraticCoerciveForm (M : ℕ) :
    CoerciveForm Space Space :=
  numberQuadraticCoerciveForm hessianComplexBasis
    (fieldWeightCutoff quadraticFieldWeight (quadraticCutoff M))
    (fieldWeightCutoff_nonneg _ quadraticFieldWeight_nonneg _)
    (fieldWeightCutoff_summable _ quadraticFieldWeight_nonneg quadraticFieldWeight_summable _)
    (internalResponseEigenvalue 0) (internalResponseEigenvalue_pos 0).le
    (internalResponseEigenvalue_lt_one 0)
    (fun i => (fieldWeightCutoff_le _ quadraticFieldWeight_nonneg _ i).trans (quadraticFieldWeight_le i))

theorem truncatedQuadraticEnergySpace_complete (M : ℕ) :
    CompleteSpace (CoerciveForm.EnergySpace (truncatedQuadraticCoerciveForm M)) := inferInstance

theorem truncatedQuadraticCoerciveForm_domain (M : ℕ) :
    (truncatedQuadraticCoerciveForm M).domain = (numberPower (1/2)).domain :=
  numberQuadraticCoerciveForm_domain hessianComplexBasis
    (fieldWeightCutoff quadraticFieldWeight (quadraticCutoff M))
    (fieldWeightCutoff_nonneg _ quadraticFieldWeight_nonneg _)
    (fieldWeightCutoff_summable _ quadraticFieldWeight_nonneg quadraticFieldWeight_summable _)
    (internalResponseEigenvalue 0) (internalResponseEigenvalue_pos 0).le
    (internalResponseEigenvalue_lt_one 0)
    (fun i => (fieldWeightCutoff_le _ quadraticFieldWeight_nonneg _ i).trans (quadraticFieldWeight_le i))

/-- The diagonal of the truncated form equals the finite field sum. -/
theorem truncatedQuadraticCoerciveForm_diagonal (M : ℕ) (u : Space) :
    ((truncatedQuadraticCoerciveForm M).form u u).re = truncatedQuadraticEnergy M u := by
  change (numberQuadraticPairing hessianComplexBasis
    (fieldWeightCutoff quadraticFieldWeight (quadraticCutoff M)) u u).re = _
  rw [numberQuadraticPairing_self hessianComplexBasis _
    (fieldWeightCutoff_nonneg _ quadraticFieldWeight_nonneg _)
    (fieldWeightCutoff_summable _ quadraticFieldWeight_nonneg quadraticFieldWeight_summable _),
    Complex.ofReal_re]
  unfold numberQuadraticEnergy truncatedQuadraticEnergy truncatedNumberQuadraticEnergy
  rw [weightedFieldEnergy_cutoff _ _ quadraticFieldWeight_nonneg quadraticFieldWeight_summable]

/-- The quadratic form on square-root number with the inherited ambient Fock norm. -/
def quadraticForm : Form NumberRoot :=
  quadraticFormOnRoot hessianComplexBasis quadraticFieldWeight

def truncatedQuadraticForm (M : ℕ) : Form NumberRoot :=
  truncatedQuadraticFormOnRoot hessianComplexBasis quadraticFieldWeight (quadraticCutoff M)

/-- Two-sided bounds on the truncated min–max values in terms of the gap and trace. -/
theorem quadratic_value_bounds (M n : ℕ) (hn : 0 < n) :
    StrongCoupling.MinMax.value quadraticForm n ≤ StrongCoupling.MinMax.value (truncatedQuadraticForm M) n ∧
    StrongCoupling.MinMax.value (truncatedQuadraticForm M) n ≤
      (1 + quadraticTail M / internalHessianFrequency ^ 2) *
        StrongCoupling.MinMax.value quadraticForm n +
      quadraticTail M * (1 + quadraticTrace / (2 * internalHessianFrequency ^ 2)) := by
  have h := quadraticFormOnRoot_value_bounds hessianComplexBasis (Sum.inr 0)
    quadraticFieldWeight quadraticFieldWeight_nonneg quadraticFieldWeight_summable
    (quadraticCutoff M) (internalResponseEigenvalue 0) (internalResponseEigenvalue_pos 0).le
    (internalResponseEigenvalue_lt_one 0) quadraticFieldWeight_le n hn
  simpa only [quadraticForm, truncatedQuadraticForm, quadraticTail,
    internalHessianFrequency, Real.sq_sqrt (sub_pos.mpr (internalResponseEigenvalue_lt_one 0)).le,
    quadraticFieldWeight_tsum] using h

/-- Convergence of the truncated quadratic min–max values at every positive index. -/
theorem quadratic_value_tendsto (n : ℕ) (hn : 0 < n) :
    Tendsto (fun M => StrongCoupling.MinMax.value (truncatedQuadraticForm M) n) atTop
      (nhds (StrongCoupling.MinMax.value quadraticForm n)) :=
  quadraticFormOnRoot_value_tendsto hessianComplexBasis (Sum.inr 0)
    quadraticFieldWeight quadraticFieldWeight_nonneg quadraticFieldWeight_summable
    (internalResponseEigenvalue 0) (internalResponseEigenvalue_pos 0).le
    (internalResponseEigenvalue_lt_one 0) quadraticFieldWeight_le
    quadraticCutoff quadraticTail_tendsto_zero n hn

/-- The defining number and field series for the internal quadratic form. -/
theorem quadraticForm_diagonal_eq_series (u : NumberRoot) :
    Form.diagonal quadraticForm u = ‖numberPower (1/2) u‖ ^ 2 -
      (1/4 : ℝ) * ∑' i, quadraticFieldWeight i * ‖field (hessianComplexBasis i) u‖ ^ 2 :=
  quadraticFormOnRoot_diagonal_eq_series _ _ quadraticFieldWeight_nonneg quadraticFieldWeight_summable u

/-- The finite number and field expression for the truncation. -/
theorem truncatedQuadraticForm_diagonal_eq_sum (M : ℕ) (u : NumberRoot) :
    Form.diagonal (truncatedQuadraticForm M) u = ‖numberPower (1/2) u‖ ^ 2 -
      (1/4 : ℝ) * ∑ i ∈ quadraticCutoff M,
        quadraticFieldWeight i * ‖field (hessianComplexBasis i) u‖ ^ 2 :=
  truncatedQuadraticFormOnRoot_diagonal_eq_sum _ _ quadraticFieldWeight_nonneg
    quadraticFieldWeight_summable _ u

/-- The graph and ambient-domain energies represent the exact same physical vector. -/
theorem quadraticForm_diagonal (u : NumberRoot) :
    Form.diagonal quadraticForm u = quadraticEnergy (numberRootEquiv u) :=
  quadraticFormOnRoot_diagonal _ _ quadraticFieldWeight_nonneg quadraticFieldWeight_summable u

theorem truncatedQuadraticForm_diagonal (M : ℕ) (u : NumberRoot) :
    Form.diagonal (truncatedQuadraticForm M) u =
      truncatedQuadraticEnergy M (numberRootEquiv u) :=
  truncatedQuadraticFormOnRoot_diagonal _ _ quadraticFieldWeight_nonneg
    quadraticFieldWeight_summable _ u

/-- The coercivity inequality in the unscaled number operator. -/
theorem quadraticForm_coercive (u : NumberRoot) :
    internalHessianFrequency ^ 2 * ‖numberPower (1/2) u‖ ^ 2 -
      (1/2 : ℝ) * quadraticTrace * ‖u.val‖ ^ 2 ≤ Form.diagonal quadraticForm u := by
  rw [quadraticForm_diagonal]
  have h := quadraticEnergy_lower (numberRootEquiv u)
  rw [numberRootMap_equiv, numberEmbedding_equiv] at h
  exact h

/-- The complete order in the ambient-norm form domain. -/
theorem quadraticForm_order (M : ℕ) (u : NumberRoot) :
    Form.diagonal quadraticForm u ≤ Form.diagonal (truncatedQuadraticForm M) u ∧
      Form.diagonal (truncatedQuadraticForm M) u ≤ ‖numberPower (1/2) u‖ ^ 2 := by
  rw [quadraticForm_diagonal, truncatedQuadraticForm_diagonal]
  have h := quadraticEnergy_order M (numberRootEquiv u)
  rw [numberRootMap_equiv] at h
  exact h

/-- The trace-tail estimate on the physical vector, with the exact stated constants. -/
theorem quadraticForm_tail (M : ℕ) (u : NumberRoot) :
    0 ≤ Form.diagonal (truncatedQuadraticForm M) u - Form.diagonal quadraticForm u ∧
      Form.diagonal (truncatedQuadraticForm M) u - Form.diagonal quadraticForm u ≤
        quadraticTail M * (‖numberPower (1/2) u‖ ^ 2 + ‖u.val‖ ^ 2) := by
  rw [quadraticForm_diagonal, truncatedQuadraticForm_diagonal]
  have h := quadraticEnergy_tail M (numberRootEquiv u)
  rw [numberRootMap_equiv, numberEmbedding_equiv] at h
  exact h

end StrongCoupling.Bogoliubov

end
