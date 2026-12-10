module

public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Ordered eigenbases of positive compact operators

Start with a nonzero positive compact operator on a real Hilbert space.
Its norm is an eigenvalue. Restricting to each successive orthogonal
complement yields the next maximum of the Rayleigh quotient. In infinite
dimension, injectivity ensures that this process continues indefinitely.

The resulting `PositiveCompactEigenfamily.hilbertBasis` is ordered by
nonincreasing eigenvalues, counted with multiplicity. The norm of the
restriction to the complement of the first `n` vectors is the next eigenvalue.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace NNReal
open Module ContinuousLinearMap

namespace StrongCoupling.Analysis.Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] {A : H →L[ℝ] H}

/-- A nonzero positive compact operator attains its norm at an eigenvalue. -/
theorem hasEigenvalue_norm_of_compact
    (hA : A.IsPositive) (hc : IsCompactOperator A) (hne : A ≠ 0) :
    Module.End.HasEigenvalue A.toLinearMap ‖A‖ := by
  classical
  have hex : ∃ μ : ℝ, Module.End.HasEigenvalue A.toLinearMap μ ∧ μ ≠ 0 := by
    by_contra! hn
    exact hne ((A.eq_zero_of_forall_hasEigenvalue_eq_zero hc hA.isSymmetric).mp hn)
  obtain ⟨ν, hν, hν0⟩ := hex
  have hs : (spectrum ℝ A).Nonempty :=
    ⟨ν, (hc.hasEigenvalue_iff_mem_spectrum hν0).mp hν⟩
  obtain ⟨μ, hμ, heq⟩ := spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty hs
  rw [A.spectralRadius_eq_nnNorm hA.isSelfAdjoint] at heq
  have hn : ‖μ‖ = ‖A‖ := by
    exact congrArg (fun r : ℝ≥0 => (r : ℝ)) (ENNReal.coe_inj.mp heq)
  have hμ0 : μ ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hn
    exact hne (norm_eq_zero.mp hn.symm)
  have hev := (hc.hasEigenvalue_iff_mem_spectrum hμ0).mpr hμ
  have hpos : 0 ≤ μ := eigenvalue_nonneg_of_nonneg hev hA.re_inner_nonneg_right
  have hμeq : μ = ‖A‖ := by simpa only [Real.norm_eq_abs, abs_of_nonneg hpos] using hn
  exact hμeq ▸ hev

/-- The first recursive extraction is a unit norm-eigenvector and maximizes
its Rayleigh value on the unit sphere. -/
theorem exists_unit_eigenvector_norm_of_compact
    (hA : A.IsPositive) (hc : IsCompactOperator A) (hne : A ≠ 0) :
    ∃ u : H, ‖u‖ = 1 ∧ A u = ‖A‖ • u ∧
      ∀ x : H, ‖x‖ = 1 → ⟪x, A x⟫_ℝ ≤ ⟪u, A u⟫_ℝ := by
  obtain ⟨v, hv⟩ := (hasEigenvalue_norm_of_compact hA hc hne).exists_hasEigenvector
  let u : H := ‖v‖⁻¹ • v
  have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv.2
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hv0]
  have hve : A v = ‖A‖ • v := hv.apply_eq_smul
  have he : A u = ‖A‖ • u := by
    dsimp only [u]
    rw [map_smul, hve, smul_comm]
  refine ⟨u, hu, he, ?_⟩
  intro x hx
  have hi : ⟪u, A u⟫_ℝ = ‖A‖ := by rw [he, inner_smul_right, real_inner_self_eq_norm_sq, hu]; ring
  rw [hi]
  calc
    ⟪x, A x⟫_ℝ ≤ ‖x‖ * ‖A x‖ := real_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖A‖ * ‖x‖) := mul_le_mul_of_nonneg_left (A.le_opNorm x) (norm_nonneg x)
    _ = ‖A‖ := by rw [hx]; ring

omit [CompleteSpace H] in
/-- Every eigenvalue of an injective positive operator is positive. -/
theorem eigenvalue_pos_of_injective
    (hA : A.IsPositive) (hi : Function.Injective A) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue A.toLinearMap μ) : 0 < μ := by
  have hn := eigenvalue_nonneg_of_nonneg hμ hA.re_inner_nonneg_right
  have hz : μ ≠ 0 := by
    intro hzero
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have he : A v = 0 := by simpa [hzero] using hv.apply_eq_smul
    exact hv.2 (hi (by simpa using he))
  exact lt_of_le_of_ne hn (Ne.symm hz)

/-- The positive eigenspaces of an injective positive compact operator are total. -/
theorem orthogonalComplement_iSup_positive_eigenspaces_eq_bot
    (hA : A.IsPositive) (hc : IsCompactOperator A) (hi : Function.Injective A) :
    (⨆ μ : {r : ℝ // 0 < r}, Module.End.eigenspace A.toLinearMap μ.val)ᗮ = ⊥ := by
  have hs : (⨆ μ : ℝ, Module.End.eigenspace A.toLinearMap μ) =
      ⨆ μ : {r : ℝ // 0 < r}, Module.End.eigenspace A.toLinearMap μ.val := by
    apply le_antisymm
    · refine iSup_le fun μ => ?_
      by_cases he : Module.End.HasEigenvalue A.toLinearMap μ
      · exact le_iSup_of_le ⟨μ, eigenvalue_pos_of_injective hA hi he⟩ le_rfl
      · have hb : Module.End.eigenspace A.toLinearMap μ = ⊥ := by
          simpa only [Module.End.hasEigenvalue_iff, not_not] using he
        rw [hb]
        exact bot_le
    · exact iSup_le fun μ => le_iSup_of_le μ.val le_rfl
  rw [← hs]
  exact A.orthogonalComplement_iSup_eigenspaces_eq_bot hc hA.isSymmetric

/-- Each extracted positive eigenvalue has finite multiplicity. -/
theorem finiteDimensional_positive_eigenspace
    (_hA : A.IsPositive) (hc : IsCompactOperator A) (μ : ℝ) (hμ : 0 < μ) :
    FiniteDimensional ℝ (Module.End.eigenspace A.toLinearMap μ) :=
  A.finite_dimensional_eigenspace hc μ (ne_of_gt hμ)

omit [CompleteSpace H] in
/-- On a nontrivial closed invariant subspace the restriction norm is an eigenvalue. -/
theorem exists_unit_eigenvector_restriction
    (hA : A.IsPositive) (hc : IsCompactOperator A) (hi : Function.Injective A)
    (M : Submodule ℝ H) [CompleteSpace M] [Nontrivial M]
    (hM : ∀ x ∈ M, A x ∈ M) :
    ∃ u : M, ‖u‖ = 1 ∧ A u.val = ‖A.restrict hM‖ • u.val ∧
      0 < ‖A.restrict hM‖ ∧
      ∀ x : M, ⟪x.val, A x.val⟫_ℝ ≤ ‖A.restrict hM‖ * ‖x‖ ^ 2 := by
  let R : M →L[ℝ] M := A.restrict hM
  have hR : R.IsPositive :=
    ⟨hA.isSymmetric.restrict_invariant hM, fun x => hA.2 x.val⟩
  have hRc : IsCompactOperator R := hc.restrict' hM
  have hRi : Function.Injective R := by
    intro x y he
    exact Subtype.ext (hi (congrArg Subtype.val he))
  have hRne : R ≠ 0 := by
    intro hz
    obtain ⟨u, hu⟩ := exists_ne (0 : M)
    apply hu
    apply hRi
    simp [hz]
  obtain ⟨u, hu, he, _⟩ := exists_unit_eigenvector_norm_of_compact hR hRc hRne
  have hnorm : 0 < ‖R‖ := eigenvalue_pos_of_injective hR hRi
    (hasEigenvalue_norm_of_compact hR hRc hRne)
  refine ⟨u, hu, congrArg Subtype.val he, hnorm, ?_⟩
  intro x
  change ⟪x, R x⟫_ℝ ≤ ‖R‖ * ‖x‖ ^ 2
  calc
    ⟪x, R x⟫_ℝ ≤ ‖x‖ * ‖R x‖ := real_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖R‖ * ‖x‖) := mul_le_mul_of_nonneg_left (R.le_opNorm x) (norm_nonneg x)
    _ = ‖R‖ * ‖x‖ ^ 2 := by ring

/-- A finite extracted eigenfamily leaves a nonzero invariant complement in
an infinite-dimensional space, so the recursive extraction cannot terminate. -/
theorem exists_next_unit_eigenvector
    (hA : A.IsPositive) (hc : IsCompactOperator A) (hi : Function.Injective A)
    (hInf : ¬ FiniteDimensional ℝ H) {n : ℕ} (e : Fin n → H) (ρ : Fin n → ℝ)
    (he : ∀ i, A (e i) = ρ i • e i) :
    ∃ u : H, ‖u‖ = 1 ∧ (∀ i, ⟪e i, u⟫_ℝ = 0) ∧
      ∃ r : ℝ, 0 < r ∧ A u = r • u ∧
        ∀ x : H, (∀ i, ⟪e i, x⟫_ℝ = 0) → ⟪x, A x⟫_ℝ ≤ r * ‖x‖ ^ 2 := by
  classical
  let S := Submodule.span ℝ (Set.range e)
  let : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range e)
  have hS : S ≠ ⊤ := by
    intro hz
    have hfin : FiniteDimensional ℝ (⊤ : Submodule ℝ H) := by rw [← hz]; infer_instance
    let := hfin
    exact hInf (Submodule.topEquiv.finiteDimensional)
  have hMne : Sᗮ ≠ ⊥ := fun hz => hS ((S.orthogonal_eq_bot_iff).mp hz)
  let : Nontrivial Sᗮ := Submodule.nontrivial_iff_ne_bot.mpr hMne
  have hM : ∀ x ∈ Sᗮ, A x ∈ Sᗮ := by
    intro x hx
    apply (S.mem_orthogonal' (A x)).mpr
    have hle : S ≤ (innerSL ℝ (A x)).ker := by
      apply Submodule.span_le.mpr
      rintro y ⟨i, rfl⟩
      change ⟪A x, e i⟫_ℝ = 0
      have hsymm : ⟪A x, e i⟫_ℝ = ⟪x, A (e i)⟫_ℝ := hA.isSymmetric x (e i)
      rw [hsymm, he i, inner_smul_right]
      rw [(S.mem_orthogonal' x).mp hx (e i) (Submodule.subset_span ⟨i, rfl⟩), mul_zero]
    exact fun y hy => hle hy
  obtain ⟨u, hu, heig, hr, hbound⟩ := exists_unit_eigenvector_restriction hA hc hi Sᗮ hM
  refine ⟨u.val, hu, ?_, ‖A.restrict hM‖, hr, heig, ?_⟩
  · intro i
    exact (S.mem_orthogonal u.val).mp u.property (e i) (Submodule.subset_span ⟨i, rfl⟩)
  · intro x hx
    have hxm : x ∈ Sᗮ := by
      apply (S.mem_orthogonal' x).mpr
      have hle : S ≤ (innerSL ℝ x).ker := by
        apply Submodule.span_le.mpr
        rintro y ⟨i, rfl⟩
        change ⟪x, e i⟫_ℝ = 0
        rw [real_inner_comm]
        exact hx i
      exact fun y hy => hle hy
    exact hbound ⟨x, hxm⟩

omit [CompleteSpace H] in
private theorem orthonormal_snoc {n : ℕ} (e : Fin n → H)
    (he : Orthonormal ℝ e) (u : H) (hu : ‖u‖ = 1)
    (ho : ∀ i, ⟪e i, u⟫_ℝ = 0) : Orthonormal ℝ (Fin.snoc e u) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [hu]
    · rw [Fin.snoc_last, Fin.snoc_castSucc, ite_eq_right (Ne.symm j.castSucc_ne_last), real_inner_comm]
      exact ho j
  · intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp [ho i]
    · simpa using (orthonormal_iff_ite.mp he i j)

/-- An ordered finite family of unit eigenvectors. Each maximizes the Rayleigh
quotient on the orthogonal complement of its predecessors. -/
structure PositiveCompactEigenfamily (A : H →L[ℝ] H) (n : ℕ) where
  vector : Fin n → H
  value : Fin n → ℝ
  orthonormal : Orthonormal ℝ vector
  positive : ∀ i, 0 < value i
  eigenvector : ∀ i, A (vector i) = value i • vector i
  maximal : ∀ i x, (∀ j, j < i → ⟪vector j, x⟫_ℝ = 0) →
    ⟪x, A x⟫_ℝ ≤ value i * ‖x‖ ^ 2

/-- Extend any finite stage by one eigenvector in infinite dimension. -/
theorem exists_eigenfamily_successor
    (hA : A.IsPositive) (hc : IsCompactOperator A) (hi : Function.Injective A)
    (hInf : ¬ FiniteDimensional ℝ H) {n : ℕ} (f : PositiveCompactEigenfamily A n) :
    ∃ g : PositiveCompactEigenfamily A (n+1),
      (∀ i, g.vector i.castSucc = f.vector i) ∧
      (∀ i, g.value i.castSucc = f.value i) := by
  classical
  obtain ⟨u, hu, ho, r, hr, he, hmax⟩ := exists_next_unit_eigenvector hA hc hi hInf
    f.vector f.value f.eigenvector
  let g : PositiveCompactEigenfamily A (n+1) := {
    vector := Fin.snoc f.vector u
    value := Fin.snoc f.value r
    orthonormal := orthonormal_snoc f.vector f.orthonormal u hu ho
    positive := by
      intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hr
      · simpa using f.positive i
    eigenvector := by
      intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using he
      · simpa using f.eigenvector i
    maximal := by
      intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · intro x hx
        simp only [Fin.snoc_last]
        apply hmax x
        intro j
        simpa using hx j.castSucc j.castSucc_lt_last
      · intro x hx
        simp only [Fin.snoc_castSucc]
        apply f.maximal i x
        intro j hj
        simpa using hx j.castSucc (by simpa using hj) }
  exact ⟨g, by intro i; simp [g], by intro i; simp [g]⟩

namespace PositiveCompactEigenfamily

/-- The initial stage, before choosing the first eigenvector. -/
def empty : PositiveCompactEigenfamily A 0 where
  vector := Fin.elim0
  value := Fin.elim0
  orthonormal := Orthonormal.of_isEmpty _
  positive := by intro i; exact Fin.elim0 i
  eigenvector := by intro i; exact Fin.elim0 i
  maximal := by intro i; exact Fin.elim0 i

variable (hA : A.IsPositive) (hc : IsCompactOperator A) (hi : Function.Injective A)
  (hInf : ¬ FiniteDimensional ℝ H)

/-- Choose a compatible next stage by maximizing on the orthogonal complement. -/
def successor {n : ℕ} (f : PositiveCompactEigenfamily A n) :
    PositiveCompactEigenfamily A (n+1) :=
  Classical.choose (exists_eigenfamily_successor hA hc hi hInf f)

private theorem successor_vector {n : ℕ} (f : PositiveCompactEigenfamily A n) (i : Fin n) :
    (successor hA hc hi hInf f).vector i.castSucc = f.vector i :=
  (Classical.choose_spec (exists_eigenfamily_successor hA hc hi hInf f)).1 i

private theorem successor_value {n : ℕ} (f : PositiveCompactEigenfamily A n) (i : Fin n) :
    (successor hA hc hi hInf f).value i.castSucc = f.value i :=
  (Classical.choose_spec (exists_eigenfamily_successor hA hc hi hInf f)).2 i

/-- Compatible finite stages of the exact Rayleigh-maximizing extraction. -/
def stages : (n : ℕ) → PositiveCompactEigenfamily A n
  | 0 => empty
  | n+1 => successor hA hc hi hInf (stages n)

/-- The newly extracted vector at each stage. -/
def vectorSequence (n : ℕ) : H :=
  (stages hA hc hi hInf (n+1)).vector (Fin.last n)

/-- Its eigenvalue, including multiplicity through the vector index. -/
def valueSequence (n : ℕ) : ℝ :=
  (stages hA hc hi hInf (n+1)).value (Fin.last n)

theorem stages_vector_eq {m n : ℕ} (h : m < n) :
    (stages hA hc hi hInf n).vector ⟨m, h⟩ = vectorSequence hA hc hi hInf m := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hm : m < n
    · exact (successor_vector hA hc hi hInf (stages hA hc hi hInf n) ⟨m, hm⟩).trans (ih hm)
    · have hmn : m = n := by omega
      subst m
      rfl

theorem stages_value_eq {m n : ℕ} (h : m < n) :
    (stages hA hc hi hInf n).value ⟨m, h⟩ = valueSequence hA hc hi hInf m := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hm : m < n
    · exact (successor_value hA hc hi hInf (stages hA hc hi hInf n) ⟨m, hm⟩).trans (ih hm)
    · have hmn : m = n := by omega
      subst m
      rfl

/-- The infinite extraction is orthonormal because all finite stages agree. -/
theorem vectorSequence_orthonormal : Orthonormal ℝ (vectorSequence hA hc hi hInf) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro i j
  let n := max i j + 1
  have hiN : i < n := by dsimp [n]; omega
  have hjN : j < n := by dsimp [n]; omega
  have he := orthonormal_iff_ite.mp (stages hA hc hi hInf n).orthonormal ⟨i, hiN⟩ ⟨j, hjN⟩
  rw [stages_vector_eq hA hc hi hInf hiN, stages_vector_eq hA hc hi hInf hjN] at he
  simpa only [Fin.mk.injEq] using he

theorem valueSequence_pos (n : ℕ) : 0 < valueSequence hA hc hi hInf n :=
  (stages hA hc hi hInf (n+1)).positive (Fin.last n)

theorem vectorSequence_eigenvector (n : ℕ) :
    A (vectorSequence hA hc hi hInf n) =
      valueSequence hA hc hi hInf n • vectorSequence hA hc hi hInf n :=
  (stages hA hc hi hInf (n+1)).eigenvector (Fin.last n)

/-- The global recursive sequence retains every finite-stage maximum. -/
theorem vectorSequence_maximal (i : ℕ) (x : H)
    (hx : ∀ j : ℕ, j < i → ⟪vectorSequence hA hc hi hInf j, x⟫_ℝ = 0) :
    ⟪x, A x⟫_ℝ ≤ valueSequence hA hc hi hInf i * ‖x‖ ^ 2 := by
  apply (stages hA hc hi hInf (i+1)).maximal (Fin.last i) x
  intro j hj
  have hjlt : j.val < i := hj
  rw [stages_vector_eq hA hc hi hInf j.isLt]
  exact hx j.val hjlt

/-- The recursive Rayleigh maxima decrease, including multiplicities. -/
theorem valueSequence_antitone : Antitone (valueSequence hA hc hi hInf) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with heq | hij
  · exact heq ▸ le_rfl
  have hon := vectorSequence_orthonormal hA hc hi hInf
  have hb := vectorSequence_maximal hA hc hi hInf i (vectorSequence hA hc hi hInf j)
    (fun k hk => hon.inner_eq_zero (by omega))
  rw [vectorSequence_eigenvector hA hc hi hInf j, inner_smul_right,
    real_inner_self_eq_norm_sq, hon.norm_eq_one] at hb
  simpa only [one_pow, mul_one] using hb

/-- Compactness forbids an infinite separated image of the extracted unit
vectors, hence every positive threshold is eventually passed. -/
theorem exists_valueSequence_lt (ε : ℝ) (hε : 0 < ε) :
    ∃ n, valueSequence hA hc hi hInf n < ε := by
  classical
  by_contra! hbelow
  let e := vectorSequence hA hc hi hInf
  let r := valueSequence hA hc hi hInf
  have hon : Orthonormal ℝ e := vectorSequence_orthonormal hA hc hi hInf
  have heig : ∀ n, A (e n) = r n • e n := vectorSequence_eigenvector hA hc hi hInf
  obtain ⟨K, hK, hK'⟩ := hc.image_closedBall_subset_compact 1
  obtain ⟨y, _, φ, hφ, hlim⟩ := hK.tendsto_subseq (fun n => hK' ⟨e n, by
    simp [Metric.mem_closedBall, dist_zero_right, hon.norm_eq_one], rfl⟩)
  have hC := hlim.cauchySeq
  rw [Metric.cauchySeq_iff'] at hC
  obtain ⟨N, hN⟩ := hC ε hε
  have hclose : ‖A (e (φ (N+1))) - A (e (φ N))‖ < ε := by
    simpa [dist_eq_norm_sub] using hN (N+1)
  have hne : φ (N+1) ≠ φ N := hφ.injective.ne (by omega)
  have horth := hon.inner_eq_zero hne
  have hpair : ⟪e (φ (N+1)), A (e (φ (N+1))) - A (e (φ N))⟫_ℝ = r (φ (N+1)) := by
    rw [inner_sub_right, heig, heig, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hon.norm_eq_one, horth]
    ring
  have hlower : ε ≤ ‖A (e (φ (N+1))) - A (e (φ N))‖ := by
    calc
      ε ≤ r (φ (N+1)) := hbelow _
      _ = ⟪e (φ (N+1)), A (e (φ (N+1))) - A (e (φ N))⟫_ℝ := hpair.symm
      _ ≤ ‖e (φ (N+1))‖ * ‖A (e (φ (N+1))) - A (e (φ N))‖ := real_inner_le_norm _ _
      _ = _ := by rw [hon.norm_eq_one, one_mul]
  exact hclose.not_ge hlower

/-- The recursively extracted positive eigenvalues tend to zero. -/
theorem valueSequence_tendsto_zero :
    Filter.Tendsto (valueSequence hA hc hi hInf) Filter.atTop (nhds 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall (fun n => ha.trans_le (valueSequence_pos hA hc hi hInf n).le)
  · intro b hb
    obtain ⟨N, hN⟩ := exists_valueSequence_lt hA hc hi hInf b hb
    exact Filter.eventually_atTop.mpr ⟨N, fun n hn =>
      (valueSequence_antitone hA hc hi hInf hn).trans_lt hN⟩

/-- The eigenvectors are total. A nonzero orthogonal
complement would itself have a positive norm eigenvalue below every extracted
maximum, contradicting their convergence to zero. -/
theorem vectorSequence_total :
    (Submodule.span ℝ (Set.range (vectorSequence hA hc hi hInf)))ᗮ = ⊥ := by
  classical
  let e := vectorSequence hA hc hi hInf
  let r := valueSequence hA hc hi hInf
  let S := Submodule.span ℝ (Set.range e)
  change Sᗮ = ⊥
  by_contra hne
  let : Nontrivial Sᗮ := Submodule.nontrivial_iff_ne_bot.mpr hne
  have hM : ∀ x ∈ Sᗮ, A x ∈ Sᗮ := by
    intro x hx
    apply (S.mem_orthogonal' (A x)).mpr
    have hle : S ≤ (innerSL ℝ (A x)).ker := by
      apply Submodule.span_le.mpr
      rintro y ⟨i, rfl⟩
      change ⟪A x, e i⟫_ℝ = 0
      have hs : ⟪A x, e i⟫_ℝ = ⟪x, A (e i)⟫_ℝ := hA.isSymmetric x (e i)
      rw [hs, vectorSequence_eigenvector hA hc hi hInf i, inner_smul_right]
      rw [(S.mem_orthogonal' x).mp hx (e i) (Submodule.subset_span ⟨i, rfl⟩), mul_zero]
    exact fun y hy => hle hy
  obtain ⟨u, hu, he, hr, _⟩ := exists_unit_eigenvector_restriction hA hc hi Sᗮ hM
  have huH : ‖u.val‖ = 1 := hu
  have hb (n : ℕ) : ‖A.restrict hM‖ ≤ r n := by
    have hmax := vectorSequence_maximal hA hc hi hInf n u.val (fun j _ =>
      (S.mem_orthogonal u.val).mp u.property (e j) (Submodule.subset_span ⟨j, rfl⟩))
    rw [he, inner_smul_right, real_inner_self_eq_norm_sq, huH] at hmax
    simpa only [one_pow, mul_one] using hmax
  have hsmall := (tendsto_order.mp (valueSequence_tendsto_zero hA hc hi hInf)).2
    ‖A.restrict hM‖ hr
  obtain ⟨n, hn⟩ := hsmall.exists
  exact hn.not_ge (hb n)

/-- The Hilbert basis in order of extraction. -/
def hilbertBasis : HilbertBasis ℕ ℝ H :=
  HilbertBasis.mkOfOrthogonalEqBot (vectorSequence_orthonormal hA hc hi hInf)
    (vectorSequence_total hA hc hi hInf)

@[simp] theorem hilbertBasis_apply (n : ℕ) :
    hilbertBasis hA hc hi hInf n = vectorSequence hA hc hi hInf n := by
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot
    (vectorSequence_orthonormal hA hc hi hInf) (vectorSequence_total hA hc hi hInf)) n

/-- The orthogonal complement of the first `n` eigenvectors. -/
def finiteComplement (n : ℕ) : Submodule ℝ H :=
  (Submodule.span ℝ (Set.range (fun i : Fin n => vectorSequence hA hc hi hInf i.val)))ᗮ

theorem mem_finiteComplement (n : ℕ) (x : H) :
    x ∈ finiteComplement hA hc hi hInf n ↔
      ∀ j : ℕ, j < n → ⟪vectorSequence hA hc hi hInf j, x⟫_ℝ = 0 := by
  constructor
  · intro hx j hj
    exact (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
  · intro hx
    apply (Submodule.mem_orthogonal' _ _).mpr
    have hle : Submodule.span ℝ (Set.range (fun i : Fin n => vectorSequence hA hc hi hInf i.val)) ≤
        (innerSL ℝ x).ker := by
      apply Submodule.span_le.mpr
      rintro y ⟨i, rfl⟩
      change ⟪x, vectorSequence hA hc hi hInf i.val⟫_ℝ = 0
      rw [real_inner_comm]
      exact hx i.val i.isLt
    exact fun y hy => hle hy

theorem finiteComplement_invariant (n : ℕ) :
    ∀ x ∈ finiteComplement hA hc hi hInf n, A x ∈ finiteComplement hA hc hi hInf n := by
  intro x hx
  apply (mem_finiteComplement hA hc hi hInf n (A x)).mpr
  intro j hj
  have hs : ⟪vectorSequence hA hc hi hInf j, A x⟫_ℝ =
      ⟪A (vectorSequence hA hc hi hInf j), x⟫_ℝ :=
    (hA.isSymmetric (vectorSequence hA hc hi hInf j) x).symm
  rw [hs, vectorSequence_eigenvector hA hc hi hInf j, real_inner_smul_left,
    (mem_finiteComplement hA hc hi hInf n x).mp hx j hj, mul_zero]

/-- Restriction to the orthogonal complement of the first `n` vectors. -/
def finiteComplementRestriction (n : ℕ) :
    finiteComplement hA hc hi hInf n →L[ℝ] finiteComplement hA hc hi hInf n :=
  A.restrict (finiteComplement_invariant hA hc hi hInf n)

/-- Each recursive maximum is exactly the corresponding restriction norm. -/
theorem finiteComplementRestriction_norm (n : ℕ) :
    ‖finiteComplementRestriction hA hc hi hInf n‖ = valueSequence hA hc hi hInf n := by
  let M := finiteComplement hA hc hi hInf n
  let : CompleteSpace M := by
    exact (Submodule.span ℝ (Set.range (fun i : Fin n => vectorSequence hA hc hi hInf i.val))).isClosed_orthogonal.completeSpace_coe
  let R := finiteComplementRestriction hA hc hi hInf n
  have hon := vectorSequence_orthonormal hA hc hi hInf
  have hem : vectorSequence hA hc hi hInf n ∈ M := by
    apply (mem_finiteComplement hA hc hi hInf n _).mpr
    intro j hj
    exact hon.inner_eq_zero (by omega)
  let v : M := ⟨vectorSequence hA hc hi hInf n, hem⟩
  have hv : ‖v‖ = 1 := hon.norm_eq_one n
  have hvne : v ≠ 0 := by intro hz; simp [hz] at hv
  let : Nontrivial M := ⟨⟨v, 0, hvne⟩⟩
  have hR : R.IsPositive := ⟨hA.isSymmetric.restrict_invariant
    (finiteComplement_invariant hA hc hi hInf n), fun x => hA.2 x.val⟩
  have hRc : IsCompactOperator R := hc.restrict'
    (finiteComplement_invariant hA hc hi hInf n)
  have hRne : R ≠ 0 := by
    intro hz
    apply hvne
    apply Subtype.ext
    apply hi
    have he0 := congrArg (fun T : M →L[ℝ] M => (T v).val) hz
    simpa only [R, finiteComplementRestriction, ContinuousLinearMap.restrict_apply,
      zero_apply, Submodule.coe_zero, map_zero] using he0
  obtain ⟨u, hu, heu, _⟩ := exists_unit_eigenvector_norm_of_compact hR hRc hRne
  have he : A u.val = ‖R‖ • u.val := congrArg Subtype.val heu
  have huH : ‖u.val‖ = 1 := hu
  have hupper : ‖R‖ ≤ valueSequence hA hc hi hInf n := by
    have hb := vectorSequence_maximal hA hc hi hInf n u.val
      ((mem_finiteComplement hA hc hi hInf n u.val).mp u.property)
    rw [he, inner_smul_right, real_inner_self_eq_norm_sq, huH] at hb
    with_unfolding_all simpa only [one_pow, mul_one] using hb
  have hnorm : ‖R v‖ = valueSequence hA hc hi hInf n := by
    change ‖A (vectorSequence hA hc hi hInf n)‖ = _
    rw [vectorSequence_eigenvector hA hc hi hInf n, norm_smul,
      Real.norm_eq_abs, abs_of_pos (valueSequence_pos hA hc hi hInf n), hon.norm_eq_one, mul_one]
  have hlower := R.le_opNorm v
  rw [hnorm, hv, mul_one] at hlower
  exact le_antisymm hupper hlower

/-- The ordered eigenbasis theorem, including the Rayleigh characterization,
restriction norms and finite multiplicity. -/
theorem ordered_eigenbasis :
    Antitone (valueSequence hA hc hi hInf) ∧
    (∀ n, 0 < valueSequence hA hc hi hInf n) ∧
    Filter.Tendsto (valueSequence hA hc hi hInf) Filter.atTop (nhds 0) ∧
    (∀ n, A (hilbertBasis hA hc hi hInf n) =
      valueSequence hA hc hi hInf n • hilbertBasis hA hc hi hInf n) ∧
    (∀ n, ‖finiteComplementRestriction hA hc hi hInf n‖ = valueSequence hA hc hi hInf n) ∧
    (∀ n x, (∀ j, j < n → ⟪hilbertBasis hA hc hi hInf j, x⟫_ℝ = 0) →
      ⟪x, A x⟫_ℝ ≤ valueSequence hA hc hi hInf n * ‖x‖ ^ 2) ∧
    (∀ μ : ℝ, 0 < μ → FiniteDimensional ℝ (Module.End.eigenspace A.toLinearMap μ)) := by
  refine ⟨valueSequence_antitone hA hc hi hInf, valueSequence_pos hA hc hi hInf,
    valueSequence_tendsto_zero hA hc hi hInf, ?_, finiteComplementRestriction_norm hA hc hi hInf, ?_, ?_⟩
  · intro n
    simpa only [hilbertBasis_apply] using vectorSequence_eigenvector hA hc hi hInf n
  · intro n x hx
    apply vectorSequence_maximal hA hc hi hInf n x
    simpa only [hilbertBasis_apply] using hx
  · intro μ hμ
    exact A.finite_dimensional_eigenspace hc μ (ne_of_gt hμ)

end PositiveCompactEigenfamily

end StrongCoupling.Analysis.Spectral
