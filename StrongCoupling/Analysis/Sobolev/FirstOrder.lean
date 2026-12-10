module

public import StrongCoupling.Analysis.Sobolev.Embedding

/-!
# First-order coordinates

The multiindices of order at most one consist of zero and three first derivatives. A
witness for each weak derivative constructs an element of H¹.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

open Finset
namespace StrongCoupling.Analysis.Sobolev

@[simp] lemma firstIndex_apply (i j : Fin 3) :
    (firstIndex i).val j = if j = i then 1 else 0 := by
  change 0 + (if j = i then 1 else 0) = _
  simp only [zero_add]

/-- Order one consists exactly of the zeroth and three first-derivative coordinates. -/
def firstOrderIndexMap : Option (Fin 3) → MultiIndex 1
  | none => MultiIndex.zero 1
  | some j => firstIndex j

lemma firstOrderIndexMap_injective : Function.Injective firstOrderIndexMap := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j =>
      have he := congrArg (fun β : MultiIndex 1 => β.val j) h
      simp [firstOrderIndexMap, MultiIndex.zero] at he
  | some i =>
    cases b with
    | none =>
      have he := congrArg (fun β : MultiIndex 1 => β.val i) h
      simp [firstOrderIndexMap, MultiIndex.zero] at he
    | some j =>
      have he := congrArg (fun β : MultiIndex 1 => β.val i) h
      simp only [firstOrderIndexMap, firstIndex_apply, ite_true] at he
      by_cases hij : i = j
      · exact congrArg some hij
      · simp [hij] at he

lemma firstOrderIndexMap_surjective : Function.Surjective firstOrderIndexMap := by
  intro β
  have hb := β.property
  rw [Fin.sum_univ_three] at hb
  have hc : (β.val 0 = 0 ∧ β.val 1 = 0 ∧ β.val 2 = 0) ∨
      (β.val 0 = 1 ∧ β.val 1 = 0 ∧ β.val 2 = 0) ∨
      (β.val 0 = 0 ∧ β.val 1 = 1 ∧ β.val 2 = 0) ∨
      (β.val 0 = 0 ∧ β.val 1 = 0 ∧ β.val 2 = 1) := by omega
  rcases hc with h | h | h | h
  · refine ⟨none, Subtype.ext (funext fun j => ?_)⟩
    fin_cases j <;> simp [firstOrderIndexMap, MultiIndex.zero, h.1, h.2.1, h.2.2]
  · refine ⟨some 0, Subtype.ext (funext fun j => ?_)⟩
    fin_cases j <;> simp [firstOrderIndexMap, h.1, h.2.1, h.2.2]
  · refine ⟨some 1, Subtype.ext (funext fun j => ?_)⟩
    fin_cases j <;> simp [firstOrderIndexMap, h.1, h.2.1, h.2.2]
  · refine ⟨some 2, Subtype.ext (funext fun j => ?_)⟩
    fin_cases j <;> simp [firstOrderIndexMap, h.1, h.2.1, h.2.2]

/-- Enumerate the zero and first derivative indices using `Option (Fin 3)`. -/
def firstOrderIndexEquiv : Option (Fin 3) ≃ MultiIndex 1 :=
  Equiv.ofBijective firstOrderIndexMap
    ⟨firstOrderIndexMap_injective, firstOrderIndexMap_surjective⟩

lemma sum_firstOrderIndex {A : Type*} [AddCommMonoid A]
    (f : MultiIndex 1 → A) :
    (∑ β, f β) = f (MultiIndex.zero 1) + ∑ j : Fin 3, f (firstIndex j) := by
  rw [← firstOrderIndexEquiv.sum_comp]
  change (∑ o : Option (Fin 3), f (firstOrderIndexMap o)) = _
  simp [firstOrderIndexMap]

lemma firstOrder_norm_sq (g : WeakSpace 1) :
    ‖g‖ ^ 2 = ‖g.val (MultiIndex.zero 1)‖ ^ 2 + gradientNorm g ^ 2 := by
  rw [weakSpace_norm_sq, sum_firstOrderIndex]
  unfold gradientNorm
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]

end StrongCoupling.Analysis.Sobolev

open MeasureTheory
open scoped InnerProductSpace
namespace StrongCoupling.Analysis.Sobolev

def firstOrderCoordinates (u : L²₃) (d : Fin 3 → L²₃) :
    Ambient 1 :=
  WithLp.toLp 2 (fun β => match firstOrderIndexEquiv.symm β with
    | none => u
    | some j => d j)

@[simp] lemma firstOrderCoordinates_zero (u : L²₃)
    (d : Fin 3 → L²₃) :
    firstOrderCoordinates u d (MultiIndex.zero 1) = u := by
  change (match firstOrderIndexEquiv.symm (firstOrderIndexEquiv none) with
    | none => u | some j => d j) = u
  simp only [Equiv.symm_apply_apply]

@[simp] lemma firstOrderCoordinates_first (u : L²₃)
    (d : Fin 3 → L²₃) (j : Fin 3) :
    firstOrderCoordinates u d (firstIndex j) = d j := by
  change (match firstOrderIndexEquiv.symm (firstOrderIndexEquiv (some j)) with
    | none => u | some i => d i) = d j
  simp only [Equiv.symm_apply_apply]

theorem firstOrderCoordinates_mem (u : L²₃)
    (d : Fin 3 → L²₃)
    (h : ∀ j : Fin 3, ∀ φ : Test,
      ⟪Test.toLp 2 φ, d j⟫_ℂ =
        -⟪Test.toLp 2 (Test.coordinateDerivative j φ), u⟫_ℂ) :
    firstOrderCoordinates u d ∈ weakGraph 1 := by
  apply (mem_weakGraph_iff _).mpr
  intro β φ
  obtain ⟨o, rfl⟩ := firstOrderIndexEquiv.surjective β
  cases o with
  | none =>
    change ⟪Test.toLp 2 φ,
      firstOrderCoordinates u d (MultiIndex.zero 1)⟫_ℂ =
      (-1 : ℂ) ^ (MultiIndex.zero 1).degree *
        ⟪Test.toLp 2 (testDerivative (MultiIndex.zero 1) φ),
          firstOrderCoordinates u d (MultiIndex.zero 1)⟫_ℂ
    rw [firstOrderCoordinates_zero, testDerivative_zero]
    simp [MultiIndex.degree, MultiIndex.zero]
  | some j =>
    change ⟪Test.toLp 2 φ,
      firstOrderCoordinates u d (firstIndex j)⟫_ℂ =
      (-1 : ℂ) ^ (firstIndex j).degree *
        ⟪Test.toLp 2 (testDerivative (firstIndex j) φ),
          firstOrderCoordinates u d (MultiIndex.zero 1)⟫_ℂ
    rw [firstOrderCoordinates_first, firstOrderCoordinates_zero,
      testDerivative_firstIndex]
    have hd : (firstIndex j).degree = 1 := by
      unfold firstIndex
      rw [MultiIndex.degree_increment]
      simp [MultiIndex.degree, MultiIndex.zero]
    simpa only [hd, pow_one, neg_one_mul] using h j φ

def firstOrderOfWeakDerivatives (u : L²₃)
    (d : Fin 3 → L²₃)
    (h : ∀ j : Fin 3, ∀ φ : Test,
      ⟪Test.toLp 2 φ, d j⟫_ℂ =
        -⟪Test.toLp 2 (Test.coordinateDerivative j φ), u⟫_ℂ) :
    WeakSpace 1 :=
  ⟨firstOrderCoordinates u d, firstOrderCoordinates_mem u d h⟩

theorem gradientNorm_nonneg (u : WeakSpace 1) : 0 ≤ gradientNorm u :=
  Real.sqrt_nonneg _

theorem gradientNorm_pos (u : WeakSpace 1) (hu : u ≠ 0) : 0 < gradientNorm u := by
  apply lt_of_le_of_ne (gradientNorm_nonneg _)
  intro hz
  have h := toLpSix_norm_le u
  rw [← hz, mul_zero] at h
  have he := toLpSix_ae u
  rw [norm_le_zero_iff.mp h] at he
  exact hu (weakSpace_zero_of_zeroth_zero u
    (Lp.eq_zero_iff_ae_eq_zero.mpr (he.symm.trans (Lp.coeFn_zero ℂ 6 volume))))

theorem gradientNorm_real_smul_sq (c : ℝ) (u : WeakSpace 1) :
    gradientNorm (c • u) ^ 2 = c ^ 2 * gradientNorm u ^ 2 := by
  have hn (v : WeakSpace 1) : gradientNorm v ^ 2 =
      ∑ j : Fin 3, ‖v.val (firstIndex j)‖ ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  rw [hn, hn]
  change (∑ j : Fin 3, ‖c • u.val (firstIndex j)‖ ^ 2) =
    c ^ 2 * ∑ j : Fin 3, ‖u.val (firstIndex j)‖ ^ 2
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Finset.mul_sum]

theorem gradientNorm_real_smul (c : ℝ) (u : WeakSpace 1) :
    gradientNorm (c • u) = |c| * gradientNorm u := by
  apply (sq_eq_sq₀ (gradientNorm_nonneg _) (mul_nonneg (abs_nonneg _) (gradientNorm_nonneg _))).mp
  rw [gradientNorm_real_smul_sq, mul_pow, sq_abs]

end StrongCoupling.Analysis.Sobolev
