module

public import StrongCoupling.Analysis.Oscillator.OneMode.Vacuum
public import StrongCoupling.Analysis.Spectral.MatrixLimit
public import StrongCoupling.Analysis.Spectral.UnitaryLimit
public import StrongCoupling.Bogoliubov.FiniteModes
public import StrongCoupling.Fock.Occupation.Reindex

/-!
# Strong convergence of the squeezing unitaries

The occupation matrix of each finite squeezing factors over the first
internal modes. Its residual occupations, including the translation
directions, are unchanged. Beyond the support of a fixed input occupation,
each extension of the cutoff multiplies the existing coefficients by a
product of vacuum overlaps. Summability of the internal eigenvalues of K
controls these products in both directions.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MathPhys Fock Filter
open StrongCoupling.Pekar StrongCoupling.Oscillator StrongCoupling.Analysis.Spectral
open scoped Topology InnerProductSpace Classical ComplexConjugate

namespace StrongCoupling.Bogoliubov

/-- Translation occupations and internal modes starting from the cutoff. -/
def residualOccupation (M : ℕ) (x : (Fin 3 ⊕ ℕ) →₀ ℕ) : (Fin 3 ⊕ ℕ) →₀ ℕ :=
  x.comapDomain (fun j => finiteModeIndex M (Sum.inr j))
    (((finiteModeIndex M).injective.comp Sum.inr_injective).injOn)

@[simp] theorem residualOccupation_translation (M : ℕ) (x : (Fin 3 ⊕ ℕ) →₀ ℕ) (j : Fin 3) :
    residualOccupation M x (Sum.inl j) = x (Sum.inl j) := rfl

@[simp] theorem residualOccupation_internal (M : ℕ) (x : (Fin 3 ⊕ ℕ) →₀ ℕ) (n : ℕ) :
    residualOccupation M x (Sum.inr n) = x (Sum.inr (M + n)) := rfl

/-- The first internal modes and the residual occupations together recover
the original Fock vector after reindexing the one-particle basis. -/
theorem finiteModeBasis_occupation (M : ℕ) (x : (Fin 3 ⊕ ℕ) →₀ ℕ) :
    occupationFockVector (finiteModeBasis M) ((finiteModeOccupationEquiv M (Fin 3 ⊕ ℕ)).symm
      (fun i => x (Sum.inr i.val), residualOccupation M x)) =
        occupationFockVector hessianComplexBasis x := by
  apply occupationFockVector_reindex hessianComplexBasis (finiteModeBasis M)
    (finiteModeIndex M) (finiteModeBasis_apply M)
  rintro (i | j) <;> rfl

/-- Matrix coefficients in a single occupation basis independent of the cutoff. -/
theorem finiteSqueezing_coefficient (M : ℕ) (x y : (Fin 3 ⊕ ℕ) →₀ ℕ) :
    (occupationFockHilbertBasis hessianComplexBasis).repr
      (finiteSqueezing M (occupationFockHilbertBasis hessianComplexBasis x)) y =
    (if residualOccupation M y = residualOccupation M x then (1 : ℂ) else 0) *
      ∏ n ∈ Finset.range M, oneModeDilationUnitary (internalResponseEigenvalue n)
        (internalResponseEigenvalue_lt_one n) (lp.single 2 (x (Sum.inr n)) (1 : ℂ))
          (y (Sum.inr n)) := by
  have h := finiteModePhysicalDilation_occupation_profile (finiteModeBasis M)
    (finiteModeCoupling M) (finiteModeCoupling_lt_one M)
    (fun i => x (Sum.inr i.val)) (residualOccupation M x)
    (fun i => y (Sum.inr i.val)) (residualOccupation M y)
  rw [finiteModeCoordinateUnitary_apply, HilbertBasis.repr_apply_apply,
    occupationFockHilbertBasis_apply, finiteModeBasis_occupation, finiteModeBasis_occupation] at h
  rw [HilbertBasis.repr_apply_apply, occupationFockHilbertBasis_apply, occupationFockHilbertBasis_apply,
    Finset.prod_range]
  by_cases he : residualOccupation M y = residualOccupation M x
  · rw [ite_eq_left he] at h ⊢
    exact h
  · rw [ite_eq_right he] at h ⊢
    exact h

private theorem conjugate_oneMode_coefficient (D : OneModeCoordinates ≃ₗᵢ[ℂ] OneModeCoordinates)
    (i j : ℕ) :
    conj (D (lp.single 2 j (1 : ℂ)) i) = D.symm (lp.single 2 i (1 : ℂ)) j := by
  have hc (k : ℕ) (u : OneModeCoordinates) : ⟪lp.single 2 k (1 : ℂ), u⟫_ℂ = u k := by
    simp [lp.inner_single_left]
  rw [← hc i, ← hc j, inner_conj_symm, D.inner_map_eq_flip]

/-- The inverse has the same product formula with the inverse one-mode dilations. -/
theorem finiteSqueezing_symm_coefficient (M : ℕ) (x y : (Fin 3 ⊕ ℕ) →₀ ℕ) :
    (occupationFockHilbertBasis hessianComplexBasis).repr
      ((finiteSqueezing M).symm (occupationFockHilbertBasis hessianComplexBasis x)) y =
    (if residualOccupation M y = residualOccupation M x then (1 : ℂ) else 0) *
      ∏ n ∈ Finset.range M, (oneModeDilationUnitary (internalResponseEigenvalue n)
        (internalResponseEigenvalue_lt_one n)).symm (lp.single 2 (x (Sum.inr n)) (1 : ℂ))
          (y (Sum.inr n)) := by
  have h := congrArg (starRingEnd ℂ) (finiteSqueezing_coefficient M y x)
  rw [HilbertBasis.repr_apply_apply, inner_conj_symm, LinearIsometryEquiv.inner_map_eq_flip,
    map_mul, map_prod] at h
  rw [HilbertBasis.repr_apply_apply, h]
  simp only [conjugate_oneMode_coefficient, apply_ite, map_one, map_zero,
    eq_comm (a := residualOccupation M x)]

theorem residualOccupation_eq_iff (M : ℕ) (x y : (Fin 3 ⊕ ℕ) →₀ ℕ) :
    residualOccupation M x = residualOccupation M y ↔
      (∀ i : Fin 3, x (Sum.inl i) = y (Sum.inl i)) ∧
        ∀ n : ℕ, M ≤ n → x (Sum.inr n) = y (Sum.inr n) := by
  constructor
  · intro h
    refine ⟨fun i => DFunLike.congr_fun h (Sum.inl i), ?_⟩
    intro n hn
    simpa only [residualOccupation_internal, Nat.add_sub_of_le hn] using
      DFunLike.congr_fun h (Sum.inr (n - M))
  · rintro ⟨hleft, hright⟩
    ext (i | n)
    · exact hleft i
    · exact hright (M + n) (Nat.le_add_right _ _)

private theorem eventually_internal_vacuum (x : (Fin 3 ⊕ ℕ) →₀ ℕ) :
    ∀ᶠ M : ℕ in atTop, ∀ n, M ≤ n → x (Sum.inr n) = 0 := by
  let index : Fin 3 ⊕ ℕ → ℕ := Sum.elim (fun _ => 0) id
  filter_upwards [eventually_ge_atTop (x.support.sup index + 1)] with M hM
  intro n hn
  apply Finsupp.notMem_support_iff.mp
  intro h
  have hle : n ≤ x.support.sup index := Finset.le_sup (f := index) h
  omega

/-- The argument is identical for the dilation and its inverse. -/
private theorem cauchySeq_of_squeezing_profile
    (D : ℕ → OneModeCoordinates ≃ₗᵢ[ℂ] OneModeCoordinates)
    (U : ℕ → Space ≃ₗᵢ[ℂ] Space)
    (hD : ∀ n, ‖1 - D n (lp.single 2 0 (1 : ℂ)) 0‖ ≤ internalResponseEigenvalue n)
    (hU : ∀ (M : ℕ) (x y : (Fin 3 ⊕ ℕ) →₀ ℕ),
      (occupationFockHilbertBasis hessianComplexBasis).repr
        (U M (occupationFockHilbertBasis hessianComplexBasis x)) y =
      (if residualOccupation M y = residualOccupation M x then (1 : ℂ) else 0) *
        ∏ n ∈ Finset.range M, D n (lp.single 2 (x (Sum.inr n)) (1 : ℂ)) (y (Sum.inr n)))
    (x : (Fin 3 ⊕ ℕ) →₀ ℕ) :
    CauchySeq (fun M => U M (occupationFockHilbertBasis hessianComplexBasis x)) := by
  let a : ℕ → ℂ := fun n => D n (lp.single 2 0 (1 : ℂ)) 0
  have ha (n : ℕ) : ‖a n‖ ≤ 1 := by
    unfold a
    apply le_trans (lp.norm_apply_le_norm (by norm_num) _ _)
    rw [LinearIsometryEquiv.norm_map, lp.norm_single (by norm_num), norm_one]
  have hsum : Summable (fun n => ‖1 - a n‖) :=
    internalResponseEigenvalue_summable.of_nonneg_of_le (fun _ => norm_nonneg _) hD
  obtain ⟨r, hr, hz⟩ := exists_prod_tail_bound a ha hsum
  apply cauchySeq_of_matrix_tail _ U x (fun M N => ∏ n ∈ Finset.Ico M N, a n) r hr hz
  filter_upwards [eventually_internal_vacuum x] with M hx
  refine ⟨{y | residualOccupation M y = residualOccupation M x}, ?_, ?_⟩
  · intro y hy
    change residualOccupation M y ≠ residualOccupation M x at hy
    rw [hU, ite_eq_right hy, zero_mul]
  · intro N hMN y hy
    change residualOccupation M y = residualOccupation M x at hy
    obtain ⟨htrans, htail⟩ := (residualOccupation_eq_iff M y x).1 hy
    have hyN := (residualOccupation_eq_iff N y x).2
      ⟨htrans, fun n hn => htail n (hMN.trans hn)⟩
    rw [hU, hU M, ite_eq_left hy, ite_eq_left hyN, one_mul, one_mul,
      ← Finset.prod_range_mul_prod_Ico _ hMN, mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro n hn
    have hMn := (Finset.mem_Ico.mp hn).1
    rw [htail n hMn, hx n hMn]

/-- Strong convergence in both directions gives a unitary limit. -/
theorem exists_squeezing :
    ∃ W : Space ≃ₗᵢ[ℂ] Space,
      (∀ u, Tendsto (fun M => finiteSqueezing M u) atTop (𝓝 (W u))) ∧
        (∀ u, Tendsto (fun M => (finiteSqueezing M).symm u) atTop (𝓝 (W.symm u))) := by
  apply exists_unitary_limit_of_cauchy_basis
    (occupationFockHilbertBasis hessianComplexBasis) finiteSqueezing
  · exact cauchySeq_of_squeezing_profile
      (fun n => oneModeDilationUnitary (internalResponseEigenvalue n)
        (internalResponseEigenvalue_lt_one n)) finiteSqueezing
      (fun n => oneModeDilation_vacuum_bound _ (internalResponseEigenvalue_pos n).le _)
      finiteSqueezing_coefficient
  · exact cauchySeq_of_squeezing_profile
      (fun n => (oneModeDilationUnitary (internalResponseEigenvalue n)
        (internalResponseEigenvalue_lt_one n)).symm) (fun M => (finiteSqueezing M).symm)
      (fun n => oneModeInverseDilation_vacuum_bound _ (internalResponseEigenvalue_pos n).le _)
      finiteSqueezing_symm_coefficient

/-- The squeezing unitary acting on all internal modes of the physical Fock space. -/
def squeezing : Space ≃ₗᵢ[ℂ] Space := exists_squeezing.choose

theorem finiteSqueezing_tendsto (u : Space) :
    Tendsto (fun M => finiteSqueezing M u) atTop (𝓝 (squeezing u)) :=
  exists_squeezing.choose_spec.1 u

theorem finiteSqueezing_symm_tendsto (u : Space) :
    Tendsto (fun M => (finiteSqueezing M).symm u) atTop (𝓝 (squeezing.symm u)) :=
  exists_squeezing.choose_spec.2 u

end StrongCoupling.Bogoliubov

end
