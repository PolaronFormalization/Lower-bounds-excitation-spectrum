import ExcitationLowerBound.Coherent.Ordering.GroupedWickOrdering
import ExcitationLowerBound.Coherent.Ordering.WickExtraction
import StrongCoupling.Spatial.Fock.CreationSymmetrization

/-!
# Symmetric Wick Operators
-/

section

/-! Source Wick correction bounds for the actual original partial traces.
This estimate bounds the correction sum. -/
noncomputable section
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d : ℕ}

/-- Identity transport of an original sector operator; only its degree changes
by a proved equality. No new operator or carrier is substituted. -/
def ambientSectorOperatorTransport {k l : ℕ} (h : k=l)
    (B : AmbientSector k →L[ℂ] AmbientSector k) :
    AmbientSector l →L[ℂ] AmbientSector l := h ▸ B

theorem ambientSectorOperatorTransport_norm {k l : ℕ} (h : k=l)
    (B : AmbientSector k →L[ℂ] AmbientSector k) :
    ‖ambientSectorOperatorTransport h B‖ = ‖B‖ := by
  cases h
  rfl

/-- The source r-fold trace, on the original degree k-r sector. The branch
r>k is zero and never contributes to the source correction sum. -/
def retainedDegreePartialTrace
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k r : ℕ)
    (B : AmbientSector k →L[ℂ] AmbientSector k) :
    AmbientSector (k-r) →L[ℂ] AmbientSector (k-r) :=
  if h : r ≤ k then retainedConfigurationPartialTrace b (k-r) r
    (ambientSectorOperatorTransport (Nat.sub_add_cancel h).symm B) else 0

theorem retainedDegreePartialTrace_norm_le
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k r : ℕ)
    (B : AmbientSector k →L[ℂ] AmbientSector k) :
    ‖retainedDegreePartialTrace b k r B‖ ≤ (d:ℝ)^r * ‖B‖ := by
  unfold retainedDegreePartialTrace
  split_ifs with h
  · simpa only [ambientSectorOperatorTransport_norm] using
      retainedConfigurationPartialTrace_norm_le b (k-r) r
        (ambientSectorOperatorTransport (Nat.sub_add_cancel h).symm B)
  · simp only [norm_zero]
    positivity

/-- All nonzero source contractions, with their exact multiplicities and
alpha scalings, evaluated using actual Wick expressions and partial traces. -/
def finiteModeWickCorrectionRemainder
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (k : ℕ)
    (B : AmbientSector k →L[ℂ] AmbientSector k) (u : finiteSectorDomain Sector) : ℂ :=
  ∑ r ∈ Finset.Ico 1 (k+1),
    ((coherentContractionMultiplicity k r * α⁻¹^(2*r):ℝ):ℂ) *
      ⟪u.val,(finiteModeWickExpression b α (k-r) (retainedDegreePartialTrace b k r B) u).val⟫_ℂ

/-- The entire native correction sum has the manuscript O(d alpha^{-2})
bound on the original hard cutoff, with its explicit audited constant. -/
theorem finiteModeWickCorrectionRemainder_norm_le
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α C D : ℝ) (k N : ℕ)
    (hα : 0 < α) (hC : 0 ≤ C) (hN : (N:ℝ) ≤ C*α^2)
    (hD : (d:ℝ)*α⁻¹^2 ≤ D)
    (B : AmbientSector k →L[ℂ] AmbientSector k) (u : finiteSectorDomain Sector)
    (hu : cutoff Sector N u.val = u.val) :
    ‖finiteModeWickCorrectionRemainder b α k B u‖ ≤
      coherentOrderingErrorConstant k C D * ‖B‖ * ((d:ℝ)*α⁻¹^2) * ‖u.val‖^2 := by
  have hpoint (r : ℕ) :
      ‖((coherentContractionMultiplicity k r * α⁻¹^(2*r):ℝ):ℂ) *
        ⟪u.val,(finiteModeWickExpression b α (k-r) (retainedDegreePartialTrace b k r B) u).val⟫_ℂ‖ ≤
      (‖B‖*‖u.val‖^2) * (coherentContractionMultiplicity k r *
        ((d:ℝ)*α⁻¹^2)^r * C^(k-r)) := by
    have hc : 0 ≤ coherentContractionMultiplicity k r * α⁻¹^(2*r) :=
      mul_nonneg (coherentContractionMultiplicity_nonneg _ _) (by positivity)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
    have hw := finiteModeWickExpression_cutoff_quadratic_norm_le b α C (k-r) N
      hα hC hN (retainedDegreePartialTrace b k r B) u hu
    have ht := retainedDegreePartialTrace_norm_le b k r B
    calc
      _ ≤ (coherentContractionMultiplicity k r * α⁻¹^(2*r)) *
          (C^(k-r) * ((d:ℝ)^r * ‖B‖) * ‖u.val‖^2) :=
        mul_le_mul_of_nonneg_left
          (hw.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ht (pow_nonneg hC _)) (sq_nonneg _))) hc
      _ = _ := by rw [mul_pow,←pow_mul]; ring
  unfold finiteModeWickCorrectionRemainder
  calc
    _ ≤ ∑ r ∈ Finset.Ico 1 (k+1),
        (‖B‖*‖u.val‖^2) * (coherentContractionMultiplicity k r *
          ((d:ℝ)*α⁻¹^2)^r * C^(k-r)) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum (fun r _ => hpoint r))
    _ = (‖B‖*‖u.val‖^2) * ∑ r ∈ Finset.Ico 1 (k+1),
        coherentContractionMultiplicity k r * ((d:ℝ)*α⁻¹^2)^r * C^(k-r) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (‖B‖*‖u.val‖^2) * (coherentOrderingErrorConstant k C D * ((d:ℝ)*α⁻¹^2)) :=
      mul_le_mul_of_nonneg_left
        (coherentOrderingCorrectionSum_le k C D _ hC (by positivity) hD)
        (mul_nonneg (norm_nonneg _) (sq_nonneg _))
    _ = _ := by ring

end Spatial.Analysis

end
end

section

/-! The source grouped finite-dimensional ordering formula, derived from the
actual native CCR histories and their exact positional counts. -/
noncomputable section
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d : ℕ}

/-- Native trace Wick is invariant under a proved remaining-degree identity. -/
theorem finiteModeWickExpression_partialTrace_transport
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (n m r : ℕ) (h : n=m)
    (B : AmbientSector (m+r) →L[ℂ] AmbientSector (m+r)) :
    finiteModeWickExpression b α n (retainedConfigurationPartialTrace b n r
      (ambientSectorOperatorTransport (congrArg (fun t => t+r) h).symm B)) =
      finiteModeWickExpression b α m (retainedConfigurationPartialTrace b m r B) := by
  cases h
  rfl

/-- Identity degree transport in the source partial trace disappears from
the actual native Wick endomorphism when the degree is written n+r. -/
theorem finiteModeWickExpression_degreePartialTrace_add
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (n r : ℕ)
    (B : AmbientSector (n+r) →L[ℂ] AmbientSector (n+r)) :
    finiteModeWickExpression b α ((n+r)-r) (retainedDegreePartialTrace b (n+r) r B) =
      finiteModeWickExpression b α n (retainedConfigurationPartialTrace b n r B) := by
  unfold retainedDegreePartialTrace
  rw [dite_eq_left (show r ≤ n+r by omega)]
  exact finiteModeWickExpression_partialTrace_transport b α ((n+r)-r) n r (Nat.add_sub_cancel n r) B

/-- Every actual original-mode history gives the source partial-trace Wick
at its actual order, on the original degree k operator. -/
theorem finiteModePositionalContraction_orderWick
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (k : ℕ)
    (B : AmbientSector k →L[ℂ] AmbientSector k)
    (hleft : ∀ (σ : Equiv.Perm (Fin k)) v, permutationL2 k σ (B v) = B v)
    (hright : ∀ (σ : Equiv.Perm (Fin k)) v, B (permutationL2 k σ v) = B v)
    (c : FinitePositionalContraction k k) :
    ((α:ℂ)⁻¹)^(2*k) • finiteModePositionalContraction b k B c =
      let r := finitePositionalContractionOrder k k c
      ((α:ℂ)⁻¹)^(2*r) • finiteModeWickExpression b α (k-r) (retainedDegreePartialTrace b k r B) := by
  dsimp only
  generalize hr : finitePositionalContractionOrder k k c = r
  have hle := (finitePositionalContractionOrder_le k k c).1
  rw [hr] at hle
  obtain ⟨n,hk⟩ : ∃ n : ℕ, k=n+r := ⟨k-r,(Nat.sub_add_cancel hle).symm⟩
  subst k
  rw [finiteModeWickExpression_degreePartialTrace_add]
  exact finiteModePositionalContraction_partialTraceWick b α n r B hleft hright c hr

/-- Group the contraction histories by contraction order; all values
of the summand are allowed, not only scalar powers or positive terms. -/
theorem finitePositionalContraction_sum_by_order {M : Type*} [AddCommMonoid M]
    (k : ℕ) (F : ℕ → M) :
    (∑ c : FinitePositionalContraction k k, F (finitePositionalContractionOrder k k c)) =
      ∑ r ∈ Finset.range (k+1), (k.choose r*k.choose r*r.factorial) • F r := by
  calc
    _ = ∑ c : FinitePositionalContraction k k, ∑ r ∈ Finset.range (k+1),
        if finitePositionalContractionOrder k k c = r then F r else 0 := by
      apply Finset.sum_congr rfl
      intro c hc
      symm
      rw [Finset.sum_ite_eq]
      rw [ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_le (finitePositionalContractionOrder_le k k c).1))]
    _ = ∑ r ∈ Finset.range (k+1), ∑ c : FinitePositionalContraction k k,
        if finitePositionalContractionOrder k k c = r then F r else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [←finitePositionalContraction_count_order k k r,←Finset.sum_nsmul_assoc]
      apply Finset.sum_congr rfl
      intro c hc
      by_cases h : finitePositionalContractionOrder k k c = r <;> simp [h]

/-- full source finite-dimensional symmetric ordering formula on native
endomorphisms: all r, exact choose(k,r)^2 r!, and exact alpha^{-2r}.
B remains the original operator with explicit independent slot symmetries. -/
theorem finiteModeAntinormalExpression_grouped_ordering
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (k : ℕ)
    (B : AmbientSector k →L[ℂ] AmbientSector k)
    (hleft : ∀ (σ : Equiv.Perm (Fin k)) v, permutationL2 k σ (B v) = B v)
    (hright : ∀ (σ : Equiv.Perm (Fin k)) v, B (permutationL2 k σ v) = B v) :
    finiteModeAntinormalExpression b α k B =
      ∑ r ∈ Finset.range (k+1), ((k.choose r)^2*r.factorial) •
        (((α:ℂ)⁻¹)^(2*r) • finiteModeWickExpression b α (k-r) (retainedDegreePartialTrace b k r B)) := by
  calc
    _ = ∑ c : FinitePositionalContraction k k,
        ((α:ℂ)⁻¹)^(2*finitePositionalContractionOrder k k c) •
          finiteModeWickExpression b α (k-finitePositionalContractionOrder k k c)
            (retainedDegreePartialTrace b k (finitePositionalContractionOrder k k c) B) := by
      rw [finiteModeAntinormalExpression_sum_positional,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro c hc
      exact finiteModePositionalContraction_orderWick b α k B hleft hright c
    _ = _ := by
      simpa only [pow_two] using finitePositionalContraction_sum_by_order k
        (fun r => ((α:ℂ)⁻¹)^(2*r) •
          finiteModeWickExpression b α (k-r) (retainedDegreePartialTrace b k r B))

end Spatial.Analysis

end
end

section

/-! The exact original coherent ordering error, with all native contractions
and the explicit constant. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d : ℕ}

theorem coherentContractionMultiplicity_cast_smul {M : Type*}
    [AddCommMonoid M] [Module ℂ M] (k r : ℕ) (v : M) :
    ((coherentContractionMultiplicity k r:ℝ):ℂ) • v = ((k.choose r)^2*r.factorial) • v := by
  have he : ((coherentContractionMultiplicity k r:ℝ):ℂ) = (((k.choose r)^2*r.factorial:ℕ):ℂ) := by
    simp [coherentContractionMultiplicity]
  rw [he,Nat.cast_smul_eq_nsmul ℂ]

theorem finiteModeWickExpression_degreePartialTrace_zero
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (k : ℕ)
    (B : AmbientSector k →L[ℂ] AmbientSector k) :
    finiteModeWickExpression b α (k-0) (retainedDegreePartialTrace b k 0 B) =
      finiteModeWickExpression b α k B := by
  simp [retainedDegreePartialTrace,ambientSectorOperatorTransport,retainedConfigurationPartialTrace_zero]

/-- The source r=0 term is the original Wick expression; the remainder is
all actual nonzero partial-trace Wick terms with their original coefficients. -/
theorem finiteModeAntinormalExpression_eq_wick_add_corrections
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (k : ℕ)
    (B : AmbientSector k →L[ℂ] AmbientSector k)
    (hleft : ∀ (σ : Equiv.Perm (Fin k)) v, permutationL2 k σ (B v) = B v)
    (hright : ∀ (σ : Equiv.Perm (Fin k)) v, B (permutationL2 k σ v) = B v) :
    finiteModeAntinormalExpression b α k B = finiteModeWickExpression b α k B +
      ∑ r ∈ Finset.Ico 1 (k+1),
        ((coherentContractionMultiplicity k r * α⁻¹^(2*r):ℝ):ℂ) •
          finiteModeWickExpression b α (k-r) (retainedDegreePartialTrace b k r B) := by
  let F (r : ℕ) := ((coherentContractionMultiplicity k r * α⁻¹^(2*r):ℝ):ℂ) •
    finiteModeWickExpression b α (k-r) (retainedDegreePartialTrace b k r B)
  have he : finiteModeAntinormalExpression b α k B = ∑ r ∈ Finset.range (k+1), F r := by
    rw [finiteModeAntinormalExpression_grouped_ordering b α k B hleft hright]
    apply Finset.sum_congr rfl
    intro r hr
    dsimp only [F]
    rw [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_inv,
      ←coherentContractionMultiplicity_cast_smul k r
        (((α:ℂ)⁻¹)^(2*r) • finiteModeWickExpression b α (k-r) (retainedDegreePartialTrace b k r B)),
      smul_smul]
  have hz : F 0 = finiteModeWickExpression b α k B := by
    calc
      _ = finiteModeWickExpression b α (k-0) (retainedDegreePartialTrace b k 0 B) := by
        simp [F,coherentContractionMultiplicity]
      _ = _ := finiteModeWickExpression_degreePartialTrace_zero b α k B
  have hs := Finset.sum_Ico_consecutive F (by omega : (0:ℕ) ≤ 1) (by omega : 1 ≤ k+1)
  rw [Nat.Ico_zero_eq_range (k+1)] at hs
  have h0 : (∑ r ∈ Finset.Ico 0 1, F r) = F 0 := by simp
  rw [h0,hz] at hs
  exact he.trans hs.symm

theorem finiteModeAntinormalExpression_pairing_eq_wick_add_remainder
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (k : ℕ)
    (B : AmbientSector k →L[ℂ] AmbientSector k)
    (hleft : ∀ (σ : Equiv.Perm (Fin k)) v, permutationL2 k σ (B v) = B v)
    (hright : ∀ (σ : Equiv.Perm (Fin k)) v, B (permutationL2 k σ v) = B v)
    (u : finiteSectorDomain Sector) :
    ⟪u.val,(finiteModeAntinormalExpression b α k B u).val⟫_ℂ =
      ⟪u.val,(finiteModeWickExpression b α k B u).val⟫_ℂ +
        finiteModeWickCorrectionRemainder b α k B u := by
  rw [finiteModeAntinormalExpression_eq_wick_add_corrections b α k B hleft hright]
  simp only [LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    Submodule.coe_add,Submodule.coe_sum,Submodule.coe_smul,inner_add_right,inner_sum,inner_smul_right,
    finiteModeWickCorrectionRemainder]

/-- Exact native coherent averaging minus Wick expectation obeys the source
O(d alpha^{-2}) bound on the original hard cutoff. -/
theorem retainedField_coherent_ordering_error_norm_le
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α C D : ℝ) (k N : ℕ)
    (hα : 0 < α) (hC : 0 ≤ C) (hN : (N:ℝ) ≤ C*α^2)
    (hD : (d:ℝ)*α⁻¹^2 ≤ D)
    (B : AmbientSector k →L[ℂ] AmbientSector k)
    (hleft : ∀ (σ : Equiv.Perm (Fin k)) v, permutationL2 k σ (B v) = B v)
    (hright : ∀ (σ : Equiv.Perm (Fin k)) v, B (permutationL2 k σ v) = B v)
    (u : finiteSectorDomain Sector) (hu : cutoff Sector N u.val = u.val) :
    let H := fun z : Fin d → ℂ =>
      let f := rawTensor k (fun _ => ∑ j : Fin d, z j • b (Sum.inl j))
      ⟪f,B f⟫_ℂ * (‖finiteModeCoherentEvaluation b α u.val z‖^2:ℂ)
    Integrable H ∧
      ‖((α^2/Real.pi)^d:ℂ)*(∫ z, H z) - ⟪u.val,(finiteModeWickExpression b α k B u).val⟫_ℂ‖ ≤
        coherentOrderingErrorConstant k C D * ‖B‖ * ((d:ℝ)*α⁻¹^2) * ‖u.val‖^2 := by
  have hm := retainedField_coherent_antinormal_expectation b α hα k B u
  refine ⟨hm.1,?_⟩
  dsimp only
  rw [hm.2,finiteModeAntinormalExpression_pairing_eq_wick_add_remainder b α k B hleft hright,
    add_sub_cancel_left]
  exact finiteModeWickCorrectionRemainder_norm_le b α C D k N hα hC hN hD B u hu

end Spatial.Analysis

end
end

section

/-! The symmetric tensor embedding, on the original configuration
space. Native independent slot symmetry is derived, not added as MAIN input. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d : ℕ}

/-- Original symmetric compression of a bounded configuration operator. -/
def symmetricWickOperator (k : ℕ) (B : AmbientSector k →L[ℂ] AmbientSector k) :
    AmbientSector k →L[ℂ] AmbientSector k :=
  (symmetrizer k).comp (B.comp (symmetrizer k))

theorem symmetricWickOperator_left (k : ℕ) (B : AmbientSector k →L[ℂ] AmbientSector k)
    (σ : Equiv.Perm (Fin k)) (v : AmbientSector k) :
    permutationL2 k σ (symmetricWickOperator k B v) = symmetricWickOperator k B v :=
  symmetrizer_fixed k σ _

theorem symmetricWickOperator_right (k : ℕ) (B : AmbientSector k →L[ℂ] AmbientSector k)
    (σ : Equiv.Perm (Fin k)) (v : AmbientSector k) :
    symmetricWickOperator k B (permutationL2 k σ v) = symmetricWickOperator k B v := by
  unfold symmetricWickOperator
  simp only [ContinuousLinearMap.comp_apply,creationSymmetrizer_permutation_right]

theorem symmetricWickOperator_norm_le (k : ℕ) (B : AmbientSector k →L[ℂ] AmbientSector k) :
    ‖symmetricWickOperator k B‖ ≤ ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B)
  intro v
  calc
    _ ≤ ‖B (symmetrizer k v)‖ := symmetrizer_norm_le k _
    _ ≤ ‖B‖ * ‖symmetrizer k v‖ := B.le_opNorm _
    _ ≤ ‖B‖ * ‖v‖ := mul_le_mul_of_nonneg_left (symmetrizer_norm_le k v) (norm_nonneg B)

theorem symmetricWickOperator_adjoint (k : ℕ) (B : AmbientSector k →L[ℂ] AmbientSector k) :
    (symmetricWickOperator k B).adjoint = symmetricWickOperator k B.adjoint := by
  simp only [symmetricWickOperator,ContinuousLinearMap.adjoint_comp,symmetrizer_selfadjoint,
    ContinuousLinearMap.comp_assoc]

/-- The original tensor of one repeated physical field is symmetric. -/
theorem rawTensor_repeated_symmetric (k : ℕ) (f : OneBoson) :
    rawTensor k (fun _ => f) ∈ symmetricSector k := by
  intro σ
  rw [permutationL2_rawTensor]

/-- Compression by the source symmetric embedding preserves the actual
classical tensor polynomial, with no symmetry condition on the input B. -/
theorem symmetricWickOperator_repeated_quadratic (k : ℕ)
    (B : AmbientSector k →L[ℂ] AmbientSector k) (f : OneBoson) :
    ⟪rawTensor k (fun _ => f),symmetricWickOperator k B (rawTensor k (fun _ => f))⟫_ℂ =
      ⟪rawTensor k (fun _ => f),B (rawTensor k (fun _ => f))⟫_ℂ := by
  change ⟪rawTensor k (fun _ => f),symmetrizer k (B (symmetrizer k (rawTensor k (fun _ => f))))⟫_ℂ = _
  rw [←symmetrizer_pairing]
  simp only [symmetrizer_of_fixed k _ (rawTensor_repeated_symmetric k f)]

/-- Exact source ordering error for the symmetric tensor embedding. All
native slot symmetries are supplied by the proved compression identities. -/
theorem symmetricWickOperator_coherent_error_norm_le
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α C D : ℝ) (k N : ℕ)
    (hα : 0 < α) (hC : 0 ≤ C) (hN : (N:ℝ) ≤ C*α^2) (hD : (d:ℝ)*α⁻¹^2 ≤ D)
    (B : AmbientSector k →L[ℂ] AmbientSector k)
    (u : finiteSectorDomain Sector) (hu : cutoff Sector N u.val = u.val) :
    let H := fun z : Fin d → ℂ =>
      let f := rawTensor k (fun _ => ∑ j : Fin d, z j • b (Sum.inl j))
      ⟪f,B f⟫_ℂ * (‖finiteModeCoherentEvaluation b α u.val z‖^2:ℂ)
    MeasureTheory.Integrable H ∧
      ‖((α^2/Real.pi)^d:ℂ)*(∫ z, H z) -
        ⟪u.val,(finiteModeWickExpression b α k (symmetricWickOperator k B) u).val⟫_ℂ‖ ≤
        coherentOrderingErrorConstant k C D * ‖B‖ * ((d:ℝ)*α⁻¹^2) * ‖u.val‖^2 := by
  have h := retainedField_coherent_ordering_error_norm_le b α C D k N hα hC hN hD
    (symmetricWickOperator k B) (symmetricWickOperator_left k B) (symmetricWickOperator_right k B) u hu
  simp only [symmetricWickOperator_repeated_quadratic] at h
  refine ⟨h.1,h.2.trans ?_⟩
  have hc := coherentOrderingErrorConstant_nonneg k C D hC
  gcongr
  exact symmetricWickOperator_norm_le k B

/-- The actual cutoff vector belongs to the original invariant finite-sector
space, by its proved cutoff equality rather than an additional domain input. -/
def unshiftedCutoffFiniteVector (N : ℕ) (u : BosonicFockSpace)
    (hu : cutoff Sector N u = u) : finiteSectorDomain Sector :=
  ⟨u,by
    have h := cutoff_mem_finiteSectorDomain Sector N u
    rw [hu] at h
    exact h⟩

/-- Source ordering estimate for an arbitrary original Fock cutoff vector;
both symmetric operator invariance and finite-particle membership are derived. -/
theorem symmetricWickOperator_coherent_cutoff_error_norm_le
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α C D : ℝ) (k N : ℕ)
    (hα : 0 < α) (hC : 0 ≤ C) (hN : (N:ℝ) ≤ C*α^2) (hD : (d:ℝ)*α⁻¹^2 ≤ D)
    (B : AmbientSector k →L[ℂ] AmbientSector k)
    (u : BosonicFockSpace) (hu : cutoff Sector N u = u) :
    let v := unshiftedCutoffFiniteVector N u hu
    let H := fun z : Fin d → ℂ =>
      let f := rawTensor k (fun _ => ∑ j : Fin d, z j • b (Sum.inl j))
      ⟪f,B f⟫_ℂ * (‖finiteModeCoherentEvaluation b α u z‖^2:ℂ)
    Integrable H ∧
      ‖((α^2/Real.pi)^d:ℂ)*(∫ z, H z) -
        ⟪u,(finiteModeWickExpression b α k (symmetricWickOperator k B) v).val⟫_ℂ‖ ≤
        coherentOrderingErrorConstant k C D * ‖B‖ * ((d:ℝ)*α⁻¹^2) * ‖u‖^2 :=
  symmetricWickOperator_coherent_error_norm_le b α C D k N hα hC hN hD B
    (unshiftedCutoffFiniteVector N u hu) hu

/-- The source partial trace of the original symmetric embedding obeys the
exact d^r bound, measured against the original input operator norm. -/
theorem symmetricWickOperator_partialTrace_norm_le
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k r : ℕ)
    (B : AmbientSector k →L[ℂ] AmbientSector k) :
    ‖retainedDegreePartialTrace b k r (symmetricWickOperator k B)‖ ≤ (d:ℝ)^r * ‖B‖ :=
  (retainedDegreePartialTrace_norm_le b k r _).trans
    (mul_le_mul_of_nonneg_left (symmetricWickOperator_norm_le k B) (by positivity))

/-- full original coherent averaging identity for the source symmetric tensor
embedding, on an arbitrary actual cutoff vector. All contraction orders,
source real multiplicities, alpha factors and original partial traces appear.
No native symmetry or finite-particle domain assumption is added. -/
theorem symmetricWickOperator_coherent_grouped_identity
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (hα : 0 < α) (k N : ℕ)
    (B : AmbientSector k →L[ℂ] AmbientSector k)
    (u : BosonicFockSpace) (hu : cutoff Sector N u = u) :
    let v := unshiftedCutoffFiniteVector N u hu
    let H := fun z : Fin d → ℂ =>
      let f := rawTensor k (fun _ => ∑ j : Fin d, z j • b (Sum.inl j))
      ⟪f,B f⟫_ℂ * (‖finiteModeCoherentEvaluation b α u z‖^2:ℂ)
    Integrable H ∧ ((α^2/Real.pi)^d:ℂ)*(∫ z, H z) =
      ∑ r ∈ Finset.range (k+1), ((coherentContractionMultiplicity k r:ℝ):ℂ) *
        (((α:ℂ)⁻¹)^(2*r) *
          ⟪u,(finiteModeWickExpression b α (k-r)
            (retainedDegreePartialTrace b k r (symmetricWickOperator k B)) v).val⟫_ℂ) := by
  let v := unshiftedCutoffFiniteVector N u hu
  have hm := retainedField_coherent_antinormal_expectation b α hα k (symmetricWickOperator k B) v
  simp only [symmetricWickOperator_repeated_quadratic] at hm
  have hg : finiteModeAntinormalExpression b α k (symmetricWickOperator k B) =
      ∑ r ∈ Finset.range (k+1), ((coherentContractionMultiplicity k r:ℝ):ℂ) •
        (((α:ℂ)⁻¹)^(2*r) • finiteModeWickExpression b α (k-r)
          (retainedDegreePartialTrace b k r (symmetricWickOperator k B))) := by
    rw [finiteModeAntinormalExpression_grouped_ordering b α k (symmetricWickOperator k B)
      (symmetricWickOperator_left k B) (symmetricWickOperator_right k B)]
    apply Finset.sum_congr rfl
    intro r hr
    exact (coherentContractionMultiplicity_cast_smul k r _).symm
  refine ⟨hm.1,hm.2.trans ?_⟩
  rw [hg]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,Submodule.coe_sum,
    Submodule.coe_smul,inner_sum,inner_smul_right]
  rfl

end Spatial.Analysis

end
end
