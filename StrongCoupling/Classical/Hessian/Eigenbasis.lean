module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Spectral.OrderedEigenbasis
public import StrongCoupling.Classical.Functional.Polarization
public import StrongCoupling.Classical.Hessian.Covariance
public import StrongCoupling.Classical.Hessian.Gap
public import StrongCoupling.Classical.Hessian.Operator.Basis
public import StrongCoupling.Classical.Hessian.Operator.Definition
public import StrongCoupling.Classical.Hessian.Operator.Injectivity
public import StrongCoupling.Classical.Hessian.Operator.Trace
public import StrongCoupling.Classical.Hessian.Operator.Variations
public import StrongCoupling.Classical.Hessian.Operator.ZeroModes

/-!
# The internal field eigenbasis and its ordered eigenvalues
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz StrongCoupling.Analysis.Spectral

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Set
open scoped InnerProductSpace
namespace StrongCoupling.Pekar
local notation "F" => Lp ℝ 2 (volume : Measure ℝ³)

abbrev internalFieldSpace := hessianTranslationSpaceᗮ

lemma internalFieldSpace_invariant (x : F) (hx : x ∈ internalFieldSpace) :
    responseOperator x ∈ internalFieldSpace := by
  rw [Submodule.mem_orthogonal] at hx ⊢
  intro w hw
  have hs : ⟪responseOperator w,x⟫_ℝ = ⟪w,responseOperator x⟫_ℝ :=
    responseOperator_traceEstimate.2.1.isSymmetric w x
  rw [← hs,responseOperator_eq_self_on_translationSpace w hw]
  exact hx w hw

/-- Restriction of the chosen field operator, not a supplied spectrum. -/
def internalResponseOperator : internalFieldSpace →L[ℝ] internalFieldSpace :=
  responseOperator.restrict internalFieldSpace_invariant

lemma internalResponseOperator_positive : internalResponseOperator.IsPositive :=
  ⟨responseOperator_traceEstimate.2.1.isSymmetric.restrict_invariant
    internalFieldSpace_invariant,
    fun x => responseOperator_traceEstimate.2.1.2 x.val⟩

lemma internalResponseOperator_compact : IsCompactOperator internalResponseOperator :=
  responseOperator_traceEstimate.1.restrict' internalFieldSpace_invariant

lemma internalResponseOperator_injective : Function.Injective internalResponseOperator := by
  intro x y h
  exact Subtype.ext (responseOperator_injective (congrArg Subtype.val h))

/-- Removing the finite translation span preserves infinite dimension. -/
theorem internalFieldSpace_not_finiteDimensional :
    ¬ FiniteDimensional ℝ internalFieldSpace := by
  intro hf
  let := hf
  let S := hessianTranslationSpace
  let : FiniteDimensional ℝ S :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range centeredFieldRealTranslationDerivative)
  have hsup : S ⊔ Sᗮ = ⊤ := S.sup_orthogonal_of_hasOrthogonalProjection
  have htop : FiniteDimensional ℝ (⊤ : Submodule ℝ F) := by
    rw [← hsup]
    infer_instance
  let := htop
  let : FiniteDimensional ℝ F := Submodule.topEquiv.finiteDimensional
  exact Module.Finite.not_linearIndependent_of_infinite (R := ℝ) _
    orthonormal_rationalFieldBasis.linearIndependent

/-- The total internal Hilbert basis with recursive decreasing eigenvalues. -/
def internalHessianBasis : HilbertBasis ℕ ℝ internalFieldSpace :=
  PositiveCompactEigenfamily.hilbertBasis
    internalResponseOperator_positive internalResponseOperator_compact
    internalResponseOperator_injective internalFieldSpace_not_finiteDimensional

/-- The κ sequence, indexed from zero in Lean. -/
def internalResponseEigenvalue : ℕ → ℝ :=
  PositiveCompactEigenfamily.valueSequence
    internalResponseOperator_positive internalResponseOperator_compact
    internalResponseOperator_injective internalFieldSpace_not_finiteDimensional

lemma internalResponseEigenvalue_pos (n : ℕ) :
    0 < internalResponseEigenvalue n :=
  PositiveCompactEigenfamily.valueSequence_pos _ _ _ _ n

lemma internalResponseEigenvalue_antitone : Antitone internalResponseEigenvalue :=
  PositiveCompactEigenfamily.valueSequence_antitone _ _ _ _

lemma internalResponseEigenvalue_tendsto_zero :
    Filter.Tendsto internalResponseEigenvalue Filter.atTop (nhds 0) :=
  PositiveCompactEigenfamily.valueSequence_tendsto_zero _ _ _ _

lemma internalResponseOperator_basis (n : ℕ) :
    responseOperator (internalHessianBasis n).val =
      internalResponseEigenvalue n • (internalHessianBasis n).val := by
  have h := PositiveCompactEigenfamily.vectorSequence_eigenvector
    internalResponseOperator_positive internalResponseOperator_compact
    internalResponseOperator_injective internalFieldSpace_not_finiteDimensional n
  have hb : internalResponseOperator (internalHessianBasis n) =
      internalResponseEigenvalue n • internalHessianBasis n := by
    simpa only [internalHessianBasis,
      PositiveCompactEigenfamily.hilbertBasis_apply,
      internalResponseEigenvalue] using h
  exact congrArg Subtype.val hb

lemma internalHessianBasis_orthonormal :
    Orthonormal ℝ (fun n => (internalHessianBasis n).val) :=
  ⟨fun n => internalHessianBasis.orthonormal.norm_eq_one n,
    fun _ _ h => internalHessianBasis.orthonormal.inner_eq_zero h⟩

/-- No internal eigenvalue can be the translation eigenvalue one. -/
theorem internalResponseEigenvalue_lt_one (n : ℕ) :
    internalResponseEigenvalue n < 1 := by
  let u := (internalHessianBasis n).val
  have hu : ‖u‖ = 1 := internalHessianBasis.orthonormal.norm_eq_one n
  have he : responseOperator u = internalResponseEigenvalue n • u :=
    internalResponseOperator_basis n
  have hb := responseOperator_quadratic_le_norm u
  rw [he,inner_smul_right,real_inner_self_eq_norm_sq,hu] at hb
  have hle : internalResponseEigenvalue n ≤ 1 := by simpa using hb
  by_contra hnot
  have hvalue : internalResponseEigenvalue n = 1 := le_antisymm hle (le_of_not_gt hnot)
  have hk : u ∈ hessian.ker := by
    change u - responseOperator u = 0
    rw [he,hvalue,one_smul,sub_self]
  rw [hessian_kernel_eq_translationSpace] at hk
  have horth := (hessianTranslationSpace.mem_orthogonal u).mp
    (internalHessianBasis n).property u hk
  rw [real_inner_self_eq_norm_sq,hu] at horth
  norm_num at horth

/-- The first internal frequency. Lean indexes the internal modes from zero. -/
def internalHessianFrequency : ℝ := Real.sqrt (1-internalResponseEigenvalue 0)

lemma internalHessianFrequency_pos : 0 < internalHessianFrequency :=
  Real.sqrt_pos.mpr (sub_pos.mpr (internalResponseEigenvalue_lt_one 0))

/-- The precise largest-eigenvalue gap, not merely an unspecified coercivity constant. -/
theorem internalHessian_frequency_gap (x : internalFieldSpace) :
    internalHessianFrequency ^ 2 * ‖x‖ ^ 2 ≤
      ‖x‖ ^ 2 - ⟪x.val,responseOperator x.val⟫_ℝ := by
  have hb := PositiveCompactEigenfamily.vectorSequence_maximal
    internalResponseOperator_positive internalResponseOperator_compact
    internalResponseOperator_injective internalFieldSpace_not_finiteDimensional 0 x
    (fun j hj => by omega)
  change ⟪x.val,responseOperator x.val⟫_ℝ ≤
    internalResponseEigenvalue 0 * ‖x‖ ^ 2 at hb
  rw [internalHessianFrequency,Real.sq_sqrt
    (sub_nonneg.mpr (internalResponseEigenvalue_lt_one 0).le)]
  nlinarith

/-- Summability follows from the column estimate for the real response operator K. -/
theorem internalResponseEigenvalue_summable : Summable internalResponseEigenvalue :=
  (responseOperator_eigenvalues_summable
    (fun n => (internalHessianBasis n).val) internalHessianBasis_orthonormal
    internalResponseEigenvalue internalResponseOperator_basis).2.1

/-- An orthonormal basis of the three translation modes for computing their
trace contribution. The trace is independent of this choice. -/
def translationTraceBasis : OrthonormalBasis (Fin 3) ℝ hessianTranslationSpace := by
  letI : FiniteDimensional ℝ hessianTranslationSpace :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range centeredFieldRealTranslationDerivative)
  exact (stdOrthonormalBasis ℝ hessianTranslationSpace).reindex
    (finCongr finrank_hessianTranslationSpace)

private lemma internal_trace_finite (N : ℕ) :
    3 + ∑ j ∈ Finset.range N, internalResponseEigenvalue j ≤
      (hessianPositiveTrace responseOperator).toReal := by
  classical
  let e : Fin 3 ⊕ Fin N → F := Sum.elim
    (fun i => (translationTraceBasis i).val)
    (fun j => (internalHessianBasis j.val).val)
  have hon : Orthonormal ℝ e := by
    apply orthonormal_iff_ite.mpr
    rintro (i|i) (j|j)
    · have h := orthonormal_iff_ite.mp translationTraceBasis.orthonormal i j
      change ⟪(translationTraceBasis i).val,(translationTraceBasis j).val⟫_ℝ = _ at h
      simpa only [e,Sum.elim_inl,Sum.inl.injEq] using h
    · have hzero := (hessianTranslationSpace.mem_orthogonal
        (internalHessianBasis j.val).val).mp
        (internalHessianBasis j.val).property _ (translationTraceBasis i).property
      simpa only [e,Sum.elim_inl,Sum.elim_inr,Sum.inl_ne_inr,ite_false] using hzero
    · have hzero := (hessianTranslationSpace.mem_orthogonal
        (internalHessianBasis i.val).val).mp
        (internalHessianBasis i.val).property _ (translationTraceBasis j).property
      have hz := (real_inner_comm (internalHessianBasis i.val).val
        (translationTraceBasis j).val).symm.trans hzero
      simpa only [e,Sum.elim_inl,Sum.elim_inr,Sum.inr_ne_inl,ite_false] using hz
    · have h := orthonormal_iff_ite.mp internalHessianBasis_orthonormal i.val j.val
      simpa only [e,Sum.elim_inr,Sum.inr.injEq,Fin.val_inj] using h
  let q := (Fintype.equivFin (Fin 3 ⊕ Fin N)).symm
  have hp := hessianPositiveTrace_family_le responseOperator (e ∘ q)
    (hon.comp q q.injective)
  have hp' : ENNReal.ofReal (∑ i, ⟪e i,responseOperator (e i)⟫_ℝ) ≤
      hessianPositiveTrace responseOperator := by
    have hq := q.sum_comp (fun i => ⟪e i,responseOperator (e i)⟫_ℝ)
    simpa only [Function.comp_apply,hq] using hp
  have hleft (i : Fin 3) :
      ⟪e (Sum.inl i),responseOperator (e (Sum.inl i))⟫_ℝ = 1 := by
    change ⟪(translationTraceBasis i).val,
      responseOperator (translationTraceBasis i).val⟫_ℝ = 1
    have hn : ‖(translationTraceBasis i).val‖ = 1 :=
      translationTraceBasis.orthonormal.norm_eq_one i
    rw [responseOperator_eq_self_on_translationSpace _ (translationTraceBasis i).property,
      real_inner_self_eq_norm_sq,hn]
    norm_num
  have hright (i : Fin N) :
      ⟪e (Sum.inr i),responseOperator (e (Sum.inr i))⟫_ℝ = internalResponseEigenvalue i.val := by
    change ⟪(internalHessianBasis i.val).val,
      responseOperator (internalHessianBasis i.val).val⟫_ℝ = _
    have hn : ‖(internalHessianBasis i.val).val‖ = 1 :=
      internalHessianBasis.orthonormal.norm_eq_one i.val
    rw [internalResponseOperator_basis,inner_smul_right,real_inner_self_eq_norm_sq,hn]
    simp
  rw [Fintype.sum_sum_type] at hp'
  simp_rw [hleft,hright] at hp'
  have hsum : (∑ i : Fin 3, (1 : ℝ)) = 3 := by norm_num
  rw [hsum,Fin.sum_univ_eq_sum_range] at hp'
  have hnon : 0 ≤ 3 + ∑ j ∈ Finset.range N, internalResponseEigenvalue j := by
    exact add_nonneg (by norm_num) (Finset.sum_nonneg fun j _ =>
      (internalResponseEigenvalue_pos j).le)
  have ht := ENNReal.toReal_mono responseOperator_traceEstimate.2.2 hp'
  rwa [ENNReal.toReal_ofReal hnon] at ht

/-- All three translation modes contribute one to the same positive trace. -/
theorem internalResponseOperator_trace_with_translation_modes :
    3 + ∑' j, internalResponseEigenvalue j ≤
      (hessianPositiveTrace responseOperator).toReal := by
  have hsum : (∑' j, internalResponseEigenvalue j) ≤
      (hessianPositiveTrace responseOperator).toReal - 3 := by
    apply Real.tsum_le_of_sum_range_le (fun j => (internalResponseEigenvalue_pos j).le)
    intro N
    have h := internal_trace_finite N
    linarith
  linarith

/-- The literal normalized translation modes belong to the K=1 space. -/
lemma fieldTranslationMode_eigenvector (j : Fin 3) :
    responseOperator (fieldTranslationMode j) = fieldTranslationMode j := by
  apply responseOperator_eq_self_on_translationSpace
  rw [← span_fieldTranslationMode]
  exact Submodule.subset_span ⟨j,rfl⟩

lemma internalHessianBasis_translation_orthogonal (j : Fin 3) (n : ℕ) :
    ⟪fieldTranslationMode j,(internalHessianBasis n).val⟫_ℝ = 0 := by
  have hm : fieldTranslationMode j ∈ hessianTranslationSpace := by
    rw [← span_fieldTranslationMode]
    exact Submodule.subset_span ⟨j,rfl⟩
  exact (hessianTranslationSpace.mem_orthogonal _).mp
    (internalHessianBasis n).property _ hm

/-- The three translation vectors together with the internal vectors
are total in the real field; no replacement translation basis occurs. -/
theorem hessian_translation_internal_total (x : F)
    (ht : ∀ j, ⟪fieldTranslationMode j,x⟫_ℝ = 0)
    (hi : ∀ n, ⟪(internalHessianBasis n).val,x⟫_ℝ = 0) : x = 0 := by
  have hx : x ∈ internalFieldSpace := by
    change x ∈ hessianTranslationSpaceᗮ
    rw [← span_fieldTranslationMode]
    apply (Submodule.mem_orthogonal' _ _).mpr
    have hle : Submodule.span ℝ (Set.range fieldTranslationMode) ≤ (innerSL ℝ x).ker := by
      apply Submodule.span_le.mpr
      rintro y ⟨j,rfl⟩
      change ⟪x,fieldTranslationMode j⟫_ℝ = 0
      have hc : ⟪x,fieldTranslationMode j⟫_ℝ = ⟪fieldTranslationMode j,x⟫_ℝ :=
        real_inner_comm _ _
      exact hc.trans (ht j)
    exact fun y hy => hle hy
  let y : internalFieldSpace := ⟨x,hx⟩
  have hy : y = 0 := by
    apply internalHessianBasis.repr.injective
    ext n
    rw [internalHessianBasis.repr_apply_apply]
    have hh : ⟪internalHessianBasis n,y⟫_ℝ = 0 := hi n
    simpa using hh
  exact congrArg Subtype.val hy

/-- The manuscript's literal three-mode orthogonal projection. -/
def fieldTranslationProjection : F →L[ℝ] F :=
  ∑ j : Fin 3, (innerSL ℝ (fieldTranslationMode j)).smulRight (fieldTranslationMode j)

lemma fieldTranslationProjection_apply (x : F) :
    fieldTranslationProjection x =
      ∑ j : Fin 3, ⟪fieldTranslationMode j,x⟫_ℝ • fieldTranslationMode j := by
  simp only [fieldTranslationProjection,sum_apply,
    ContinuousLinearMap.smulRight_apply,innerSL_apply_apply]

lemma fieldTranslationProjection_inner (j : Fin 3) (x : F) :
    ⟪fieldTranslationMode j,fieldTranslationProjection x⟫_ℝ =
      ⟪fieldTranslationMode j,x⟫_ℝ := by
  rw [fieldTranslationProjection_apply]
  exact fieldTranslationMode_orthonormal.inner_right_fintype _ j

lemma mem_internalFieldSpace_iff (x : F) :
    x ∈ internalFieldSpace ↔ ∀ j, ⟪fieldTranslationMode j,x⟫_ℝ = 0 := by
  change x ∈ hessianTranslationSpaceᗮ ↔ _
  rw [← span_fieldTranslationMode]
  constructor
  · intro hx j
    exact (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span ⟨j,rfl⟩)
  · intro hx
    apply (Submodule.mem_orthogonal' _ _).mpr
    have hle : Submodule.span ℝ (Set.range fieldTranslationMode) ≤ (innerSL ℝ x).ker := by
      apply Submodule.span_le.mpr
      rintro y ⟨j,rfl⟩
      change ⟪x,fieldTranslationMode j⟫_ℝ = 0
      have hc : ⟪x,fieldTranslationMode j⟫_ℝ = ⟪fieldTranslationMode j,x⟫_ℝ := real_inner_comm _ _
      exact hc.trans (hx j)
    exact fun y hy => hle hy

/-- The original internal subspace is exactly the kernel of the literal Π. -/
theorem fieldTranslationProjection_kernel :
    fieldTranslationProjection.ker = internalFieldSpace := by
  ext x
  change fieldTranslationProjection x = 0 ↔ x ∈ internalFieldSpace
  rw [mem_internalFieldSpace_iff]
  constructor
  · intro hx j
    have h := fieldTranslationProjection_inner j x
    rw [hx,inner_zero_right] at h
    exact h.symm
  · intro hx
    simp only [fieldTranslationProjection_apply,hx,zero_smul,Finset.sum_const_zero]

lemma responseOperator_translationProjection (x : F) :
    responseOperator (fieldTranslationProjection x) = fieldTranslationProjection x := by
  simp only [fieldTranslationProjection_apply,map_sum,map_smul,
    fieldTranslationMode_eigenvector]

lemma fieldTranslationProjection_responseOperator (x : F) :
    fieldTranslationProjection (responseOperator x) = fieldTranslationProjection x := by
  simp only [fieldTranslationProjection_apply]
  apply Finset.sum_congr rfl
  intro j _
  have hs : ⟪responseOperator (fieldTranslationMode j),x⟫_ℝ =
      ⟪fieldTranslationMode j,responseOperator x⟫_ℝ :=
    responseOperator_traceEstimate.2.1.isSymmetric _ _
  rw [fieldTranslationMode_eigenvector] at hs
  rw [← hs]

lemma fieldTranslationProjection_mode (j : Fin 3) :
    fieldTranslationProjection (fieldTranslationMode j) = fieldTranslationMode j := by
  simp only [fieldTranslationProjection_apply,
    orthonormal_iff_ite.mp fieldTranslationMode_orthonormal,ite_smul,one_smul,zero_smul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

lemma fieldTranslationProjection_range :
    fieldTranslationProjection.range = hessianTranslationSpace := by
  apply le_antisymm
  · rintro y ⟨x,rfl⟩
    change fieldTranslationProjection x ∈ hessianTranslationSpace
    rw [fieldTranslationProjection_apply]
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    rw [← span_fieldTranslationMode]
    exact Submodule.subset_span ⟨j,rfl⟩
  · rw [← span_fieldTranslationMode]
    apply Submodule.span_le.mpr
    rintro y ⟨j,rfl⟩
    exact ⟨fieldTranslationMode j,fieldTranslationProjection_mode j⟩

lemma fieldTranslationProjection_idempotent (x : F) :
    fieldTranslationProjection (fieldTranslationProjection x) = fieldTranslationProjection x := by
  rw [fieldTranslationProjection_apply (fieldTranslationProjection x)]
  simp only [fieldTranslationProjection_inner]
  exact (fieldTranslationProjection_apply x).symm

lemma sub_fieldTranslationProjection_mem (x : F) :
    x-fieldTranslationProjection x ∈ internalFieldSpace := by
  rw [mem_internalFieldSpace_iff]
  intro j
  rw [inner_sub_right,fieldTranslationProjection_inner,sub_self]

end StrongCoupling.Pekar

end
