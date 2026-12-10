import StrongCoupling.Spatial.Fock.CanonicalCommutationRelations
import StrongCoupling.Spatial.Fock.FieldSelfAdjointness
import StrongCoupling.Spatial.Occupation.FiniteModeQuadraticForm
import StrongCoupling.Spatial.Operators.Polarization

/-!
# Hilbert Square Sums
-/

section

/-! Modal number Parseval and the field estimate needed for quadratic coercivity. -/
noncomputable section
open scoped InnerProductSpace
namespace Spatial.Bosons
variable {L : Type*}

private theorem occupation_count_hasSum (m : L →₀ ℕ) :
    HasSum (fun j : L => (m j : ℝ)) (((m.sum (fun _ n => n) : ℕ) : ℝ)) := by
  classical
  have h : HasSum (fun j : L => (m j : ℝ)) (∑ j ∈ m.support, (m j : ℝ)) :=
    hasSum_sum_of_ne_finset_zero (fun j hj => by
      have hz : m j = 0 := by simpa only [Finsupp.mem_support_iff, not_not] using hj
      rw [hz, Nat.cast_zero])
  simpa only [Finsupp.sum, Nat.cast_sum] using h

/-- Modal annihilator norms sum exactly to the original unscaled number form.
The proof uses the actual occupation coefficients and nonnegative Tonelli. -/
theorem occupation_annihilation_sum_hasSum (b : HilbertBasis L ℂ OneBoson)
    (u : (numberPower Sector (1/2)).domain) :
    HasSum (fun j : L => ‖ordinaryAnnihilation (b j) (ordinaryAnnihilationRootInput (b j) u)‖ ^ 2)
      (‖numberPower Sector (1/2) u‖ ^ 2) := by
  classical
  let f : (L →₀ ℕ) × L → ℝ := fun p => (p.1 p.2 : ℝ) *
    ‖(occupationFockHilbertBasis b).repr u.val p.1‖ ^ 2
  have hrow (m : L →₀ ℕ) : HasSum (fun j : L => f (m,j))
      ((((m.sum (fun _ n => n) : ℕ) : ℝ)) * ‖(occupationFockHilbertBasis b).repr u.val m‖ ^ 2) :=
    (occupation_count_hasSum m).mul_right _
  have hN := occupationNumberHalf_hasSum b u
  have hs : Summable (fun m : L →₀ ℕ => ∑' j : L, f (m,j)) := by
    have he : (fun m : L →₀ ℕ => ∑' j : L, f (m,j)) =
        (fun m : L →₀ ℕ => (((m.sum (fun _ n => n) : ℕ) : ℝ)) *
          ‖(occupationFockHilbertBasis b).repr u.val m‖ ^ 2) :=
      funext (fun m => (hrow m).tsum_eq)
    rw [he]
    exact hN.summable
  have hf : Summable f :=
    (summable_prod_of_nonneg (fun p => by dsimp [f]; positivity)).mpr
      ⟨fun m => (hrow m).summable, hs⟩
  have he : (∑' p, f p) = ‖numberPower Sector (1/2) u‖ ^ 2 :=
    (hf.hasSum.prod_fiberwise hrow).unique hN
  have hprod : HasSum f (‖numberPower Sector (1/2) u‖ ^ 2) := by
    rw [← he]
    exact hf.hasSum
  have hswap : HasSum (fun p : L × (L →₀ ℕ) => f p.swap) (‖numberPower Sector (1/2) u‖ ^ 2) :=
    (Equiv.prodComm L (L →₀ ℕ)).hasSum_iff.mpr hprod
  exact hswap.prod_fiberwise (fun j => occupation_annihilation_number_hasSum b j u)

/-- The source unit-mode field estimate, using the existing maximal-domain CCR norm identity. -/
theorem occupation_field_norm_sq_le (b : HilbertBasis L ℂ OneBoson)
    (j : L) (u : (numberPower Sector (1/2)).domain) :
    ‖ordinaryField (b j) u‖ ^ 2 ≤
      4 * ‖ordinaryAnnihilation (b j) (ordinaryAnnihilationRootInput (b j) u)‖ ^ 2 +
        2 * ‖u.val‖ ^ 2 := by
  let A := ordinaryAnnihilation (b j) (ordinaryAnnihilationRootInput (b j) u)
  let C := ordinaryCreation (b j) (ordinaryCreationRootInput (b j) u)
  have hC := ordinaryCreation_norm_identity (b j) (ordinaryAnnihilationRootInput (b j) u)
    (ordinaryCreationRootInput (b j) u).property
  change ‖C‖ ^ 2 = ‖A‖ ^ 2 + ‖b j‖ ^ 2 * ‖u.val‖ ^ 2 at hC
  rw [b.orthonormal.norm_eq_one j, one_pow, one_mul] at hC
  have hfield : ordinaryField (b j) u = A + C := ordinaryField_action (b j) u
  rw [hfield]
  change ‖A+C‖ ^ 2 ≤ 4 * ‖A‖ ^ 2 + 2 * ‖u.val‖ ^ 2
  have hs := (sq_le_sq₀ (norm_nonneg (A+C))
    (add_nonneg (norm_nonneg A) (norm_nonneg C))).mpr (norm_add_le A C)
  nlinarith [sq_nonneg (‖A‖ - ‖C‖)]

end Spatial.Bosons

end
end

section

/-! Summable quadratic fields on the original complete number graph. -/
noncomputable section
open scoped InnerProductSpace
namespace Spatial.Bosons
variable {L : Type*}

private def fieldGraphPairing (f : OneBoson) : Spatial.Operators.AlgebraicForm PhononNumberFormGraph :=
  ((innerₛₗ ℂ).comp (ordinaryFieldHalfMap f).toLinearMap).compl₂ (ordinaryFieldHalfMap f).toLinearMap

private theorem fieldGraphPairing_bound (f : OneBoson) (u v : PhononNumberFormGraph) :
    ‖fieldGraphPairing f u v‖ ≤ (4 * ‖f‖ ^ 2) * ‖u‖ * ‖v‖ := by
  change ‖inner ℂ (ordinaryFieldHalfMap f u) (ordinaryFieldHalfMap f v)‖ ≤ _
  calc
    _ ≤ ‖ordinaryFieldHalfMap f u‖ * ‖ordinaryFieldHalfMap f v‖ := norm_inner_le_norm _ _
    _ ≤ ((2 * ‖f‖) * ‖u‖) * ((2 * ‖f‖) * ‖v‖) := by
      exact mul_le_mul (ordinaryFieldHalfLinear_norm f u) (ordinaryFieldHalfLinear_norm f v)
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The actual field Gram form on the original number graph, in the existing bounded-form space. -/
def fieldNumberGraphForm (f : OneBoson) : Spatial.Analysis.BoundedForm PhononNumberFormGraph :=
  Spatial.Operators.boundedAlgebraicForm (fieldGraphPairing f) (by positivity) (fieldGraphPairing_bound f)

@[simp] theorem fieldNumberGraphForm_apply (f : OneBoson) (u v : PhononNumberFormGraph) :
    fieldNumberGraphForm f u v = inner ℂ (ordinaryFieldHalfMap f u) (ordinaryFieldHalfMap f v) := rfl

theorem fieldNumberGraphForm_norm_le (f : OneBoson) : ‖fieldNumberGraphForm f‖ ≤ 4 * ‖f‖ ^ 2 := by
  apply (Spatial.Analysis.form_norm_le_iff _ (by positivity)).mpr
  intro u v
  exact fieldGraphPairing_bound f u v

private def weightedFieldTerm (b : HilbertBasis L ℂ OneBoson) (t : L → ℝ) (j : L) :
    Spatial.Analysis.BoundedForm PhononNumberFormGraph := (t j : ℂ) • fieldNumberGraphForm (b j)

private theorem weightedFieldTerm_norm_le (b : HilbertBasis L ℂ OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (j : L) :
    ‖weightedFieldTerm b t j‖ ≤ 4 * t j := by
  apply (Spatial.Analysis.form_norm_le_iff _ (mul_nonneg (by norm_num) (ht j))).mpr
  intro u v
  change ‖(t j : ℂ) * inner ℂ (ordinaryFieldHalfMap (b j) u) (ordinaryFieldHalfMap (b j) v)‖ ≤ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ht j)]
  have h : ‖inner ℂ (ordinaryFieldHalfMap (b j) u) (ordinaryFieldHalfMap (b j) v)‖ ≤ 4 * ‖u‖ * ‖v‖ := by
    have hb := fieldGraphPairing_bound (b j) u v
    change ‖inner ℂ (ordinaryFieldHalfMap (b j) u) (ordinaryFieldHalfMap (b j) v)‖ ≤
      (4 * ‖b j‖ ^ 2) * ‖u‖ * ‖v‖ at hb
    simpa only [b.orthonormal.norm_eq_one j, one_pow, mul_one] using hb
  calc
    _ ≤ t j * (4 * ‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_left h (ht j)
    _ = _ := by ring

/-- Absolute convergence in bounded-form norm, using the trace-summable mode weights. -/
theorem weightedFieldForm_summable (b : HilbertBasis L ℂ OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) :
    Summable (fun j => (t j : ℂ) • fieldNumberGraphForm (b j)) := by
  change Summable (weightedFieldTerm b t)
  exact Summable.of_norm_bounded (f := weightedFieldTerm b t)
    (g := fun j => 4 * t j) (hs.mul_left 4) (weightedFieldTerm_norm_le b t ht)

/-- The literal weighted field series, in the project's existing bounded sesquilinear-form space. -/
def weightedFieldForm (b : HilbertBasis L ℂ OneBoson) (t : L → ℝ) :
    Spatial.Analysis.BoundedForm PhononNumberFormGraph :=
  ∑' j, weightedFieldTerm b t j

/-- The uniform graph-form bound; the sharper number/trace bound is proved separately. -/
theorem weightedFieldForm_norm_le (b : HilbertBasis L ℂ OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) :
    ‖weightedFieldForm b t‖ ≤ 4 * ∑' j, t j :=
  tsum_of_norm_bounded (f := weightedFieldTerm b t) (g := fun j => 4 * t j)
    (hs.hasSum.mul_left 4) (weightedFieldTerm_norm_le b t ht)

private def numberGraphFormEvaluation (u v : PhononNumberFormGraph) :
    Spatial.Analysis.BoundedForm PhononNumberFormGraph →L[ℂ] ℂ :=
  (ContinuousLinearMap.apply ℂ ℂ v).comp
    (ContinuousLinearMap.apply' (PhononNumberFormGraph →L[ℂ] ℂ) (starRingEnd ℂ) u)

/-- Actual mixed coefficient series, obtained by continuous evaluation of the convergent form sum. -/
theorem weightedFieldForm_hasSum (b : HilbertBasis L ℂ OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (u v : PhononNumberFormGraph) :
    HasSum (fun j => (t j : ℂ) * inner ℂ (ordinaryFieldHalfMap (b j) u) (ordinaryFieldHalfMap (b j) v))
      (weightedFieldForm b t u v) := by
  have h := (weightedFieldForm_summable b t ht hs).hasSum.mapL (numberGraphFormEvaluation u v)
  simpa only [numberGraphFormEvaluation, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.apply_apply', smul_apply,
    smul_eq_mul, fieldNumberGraphForm_apply, weightedFieldForm, weightedFieldTerm] using h

/-- The literal mixed scalar series of the bounded quadratic field. -/
theorem weightedFieldForm_apply (b : HilbertBasis L ℂ OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (u v : PhononNumberFormGraph) :
    weightedFieldForm b t u v = ∑' j, (t j : ℂ) *
      inner ℂ (ordinaryFieldHalfMap (b j) u) (ordinaryFieldHalfMap (b j) v) :=
  (weightedFieldForm_hasSum b t ht hs u v).tsum_eq.symm

/-- Real mode weights give the required Hermitian form. -/
theorem weightedFieldForm_hermitian (b : HilbertBasis L ℂ OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (u v : PhononNumberFormGraph) :
    weightedFieldForm b t u v = star (weightedFieldForm b t v u) := by
  rw [weightedFieldForm_apply b t ht hs u v, weightedFieldForm_apply b t ht hs v u, tsum_star]
  apply tsum_congr
  intro j
  simp only [← starRingEnd_apply, map_mul, Complex.conj_ofReal, inner_conj_symm]

/-- The real diagonal of the actual weighted field form. -/
def weightedFieldEnergy (b : HilbertBasis L ℂ OneBoson) (t : L → ℝ)
    (u : PhononNumberFormGraph) : ℝ := (weightedFieldForm b t u u).re

private theorem fock_inner_self (x : BosonicFockSpace) :
    inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

/-- Exact norm-square series for the real energy. -/
theorem weightedFieldEnergy_hasSum (b : HilbertBasis L ℂ OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (u : PhononNumberFormGraph) :
    HasSum (fun j => t j * ‖ordinaryFieldHalfMap (b j) u‖ ^ 2) (weightedFieldEnergy b t u) := by
  have h := (weightedFieldForm_hasSum b t ht hs u u).mapL Complex.reCLM
  apply h.congr_fun
  intro j
  change t j * ‖ordinaryFieldHalfMap (b j) u‖ ^ 2 =
    ((t j : ℂ) * inner ℂ (ordinaryFieldHalfMap (b j) u) (ordinaryFieldHalfMap (b j) u)).re
  rw [fock_inner_self]
  simp only [← Complex.ofReal_mul, Complex.ofReal_re]

theorem weightedFieldEnergy_nonneg (b : HilbertBasis L ℂ OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (u : PhononNumberFormGraph) :
    0 ≤ weightedFieldEnergy b t u := by
  rw [← (weightedFieldEnergy_hasSum b t ht hs u).tsum_eq]
  exact tsum_nonneg (fun j => mul_nonneg (ht j) (sq_nonneg _))

/-- Continuity on the complete original number graph, inherited from the bounded form. -/
theorem weightedFieldEnergy_continuous (b : HilbertBasis L ℂ OneBoson) (t : L → ℝ) :
    Continuous (weightedFieldEnergy b t) := by
  have h : Continuous (fun u : PhononNumberFormGraph => weightedFieldForm b t u u) :=
    (weightedFieldForm b t).continuous.clm_apply continuous_id
  exact Complex.continuous_re.comp h

/-- The source sharp number/trace bound, with any proved upper bound on the mode weights. -/
theorem weightedFieldEnergy_le_number_trace (b : HilbertBasis L ℂ OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t)
    (c : ℝ) (hc : 0 ≤ c) (htc : ∀ j, t j ≤ c) (u : PhononNumberFormGraph) :
    weightedFieldEnergy b t u ≤ 4 * c * ‖numberHalfMap u‖ ^ 2 +
      2 * (∑' j, t j) * ‖numberDomainEmbedding (1/2) (by norm_num) u‖ ^ 2 := by
  let A : L → ℝ := fun j =>
    ‖ordinaryAnnihilation (b j) (ordinaryAnnihilationRootInput (b j) (numberHalfWeightedInput u))‖ ^ 2
  let s : ℝ := ‖numberDomainEmbedding (1/2) (by norm_num) u‖ ^ 2
  have hA : HasSum A (‖numberHalfMap u‖ ^ 2) :=
    occupation_annihilation_sum_hasSum b (numberHalfWeightedInput u)
  have hphi (j : L) : ‖ordinaryFieldHalfMap (b j) u‖ ^ 2 ≤ 4 * A j + 2 * s :=
    occupation_field_norm_sq_le b j (numberHalfWeightedInput u)
  have hD := (hA.mul_left (4*c)).add (hs.hasSum.mul_left (2*s))
  have hterm (j : L) : t j * ‖ordinaryFieldHalfMap (b j) u‖ ^ 2 ≤ (4*c) * A j + (2*s) * t j := by
    have ha : 0 ≤ A j := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_right (htc j) ha
    calc
      _ ≤ t j * (4 * A j + 2 * s) := mul_le_mul_of_nonneg_left (hphi j) (ht j)
      _ ≤ _ := by nlinarith
  have hE := weightedFieldEnergy_hasSum b t ht hs u
  have hle := hE.summable.tsum_le_tsum hterm hD.summable
  rw [hE.tsum_eq, hD.tsum_eq] at hle
  calc
    _ ≤ (4*c) * ‖numberHalfMap u‖ ^ 2 + (2*s) * (∑' j, t j) := hle
    _ = _ := by dsimp [s]; ring

/-- Explicit absolute convergence of the mixed coefficient series. -/
theorem weightedFieldForm_summable_norm (b : HilbertBasis L ℂ OneBoson)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t) (u v : PhononNumberFormGraph) :
    Summable (fun j => ‖(t j : ℂ) *
      inner ℂ (ordinaryFieldHalfMap (b j) u) (ordinaryFieldHalfMap (b j) v)‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun j => ?_) (((hs.mul_left 4).mul_right ‖u‖).mul_right ‖v‖)
  have h := Spatial.Analysis.form_bound (weightedFieldTerm b t j) u v
  change ‖(t j : ℂ) * inner ℂ (ordinaryFieldHalfMap (b j) u) (ordinaryFieldHalfMap (b j) v)‖ ≤
    ‖weightedFieldTerm b t j‖ * ‖u‖ * ‖v‖ at h
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (weightedFieldTerm_norm_le b t ht j) (norm_nonneg u)) (norm_nonneg v))

end Spatial.Bosons

end
end

section

/-! Parseval--Tonelli basis independence used by quadratic fields. -/
noncomputable section
open scoped InnerProductSpace ENNReal
namespace Spatial.Analysis
variable {E F I J K : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace E] in
private theorem real_basis_norm_hasSum (b : HilbertBasis I ℝ E) (u : E) :
    HasSum (fun i => ‖inner ℝ (b i) u‖ ^ 2) (‖u‖ ^ 2) := by
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (b.repr u)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, HilbertBasis.repr_apply_apply,
    LinearIsometryEquiv.norm_map] using h

/-- Parseval in the output space and nonnegative Tonelli exchange the squared
column sum of a real bounded map with the squared column sum of its adjoint. -/
theorem hilbertBasis_adjoint_norm_hasSum (A : E →L[ℝ] F)
    (e : HilbertBasis I ℝ E) (r : HilbertBasis K ℝ F)
    (hA : Summable (fun i => ‖A (e i)‖ ^ 2)) :
    HasSum (fun k => ‖A.adjoint (r k)‖ ^ 2) (∑' i, ‖A (e i)‖ ^ 2) := by
  let f : I × K → ℝ := fun p => ‖inner ℝ (r p.2) (A (e p.1))‖ ^ 2
  have hrow (i : I) : HasSum (fun k => f (i,k)) (‖A (e i)‖ ^ 2) :=
    real_basis_norm_hasSum r (A (e i))
  have hs : Summable (fun i => ∑' k, f (i,k)) := by
    simpa only [(fun i => (hrow i).tsum_eq)] using hA
  have hf : Summable f :=
    (summable_prod_of_nonneg (fun p => sq_nonneg _)).mpr ⟨fun i => (hrow i).summable, hs⟩
  have he : (∑' p, f p) = ∑' i, ‖A (e i)‖ ^ 2 :=
    (hf.hasSum.prod_fiberwise hrow).unique hA.hasSum
  have hprod : HasSum f (∑' i, ‖A (e i)‖ ^ 2) := he ▸ hf.hasSum
  have hswap : HasSum (fun p : K × I => f p.swap) (∑' i, ‖A (e i)‖ ^ 2) :=
    (Equiv.prodComm K I).hasSum_iff.mpr hprod
  apply hswap.prod_fiberwise
  intro k
  apply (real_basis_norm_hasSum e (A.adjoint (r k))).congr_fun
  intro i
  dsimp [f]
  rw [← ContinuousLinearMap.adjoint_inner_left]
  rw [real_inner_comm]

/-- The quadratic column sum is independent of the input Hilbert basis.
Summability for the second basis follows from the same Parseval--Tonelli proof. -/
theorem hilbertBasis_norm_square_hasSum (A : E →L[ℝ] F)
    (e : HilbertBasis I ℝ E) (g : HilbertBasis J ℝ E)
    (hA : Summable (fun i => ‖A (e i)‖ ^ 2)) :
    HasSum (fun j => ‖A (g j)‖ ^ 2) (∑' i, ‖A (e i)‖ ^ 2) := by
  obtain ⟨s,r,_⟩ := exists_hilbertBasis ℝ F
  have hr := hilbertBasis_adjoint_norm_hasSum A e r hA
  have hg := hilbertBasis_adjoint_norm_hasSum A.adjoint r g hr.summable
  simpa only [ContinuousLinearMap.adjoint_adjoint, hr.tsum_eq] using hg

end Spatial.Analysis

end
end
