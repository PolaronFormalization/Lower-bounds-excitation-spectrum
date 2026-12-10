module

public import StrongCoupling.Analysis.Sobolev.WeakGraph
public import StrongCoupling.Analysis.Sobolev.Derivatives
public import Mathlib.Data.List.Count
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Integration by parts and adjacent derivative identities

Neighboring multiindices suffice to test membership in the graph. Integration by
parts embeds each smooth compactly supported function into this graph.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

open MeasureTheory Finset
open scoped Topology InnerProductSpace

namespace StrongCoupling.Analysis.Sobolev
namespace MultiIndex

/-- Add one derivative in coordinate `j` within the same bounded-order index set. -/
def increment {m : ℕ} (β : MultiIndex m) (j : Fin 3)
    (horder : β.degree + 1 ≤ m) : MultiIndex m :=
  ⟨fun i => β.val i + if i = j then 1 else 0, by
    simpa [degree, Finset.sum_add_distrib] using horder⟩

@[simp] lemma increment_apply {m : ℕ} (β : MultiIndex m) (j i : Fin 3)
    (horder : β.degree + 1 ≤ m) :
    (β.increment j horder).val i = β.val i + if i = j then 1 else 0 := rfl

@[simp] lemma degree_increment {m : ℕ} (β : MultiIndex m) (j : Fin 3)
    (horder : β.degree + 1 ≤ m) : (β.increment j horder).degree = β.degree + 1 := by
  simp [degree, increment, Finset.sum_add_distrib]

/-- The canonical replicated word contains each coordinate with its exact multiplicity. -/
lemma word_count {m : ℕ} (β : MultiIndex m) (i : Fin 3) :
    β.word.count i = β.val i := by
  fin_cases i <;> simp [word, List.count_replicate]

/-- Appending one coordinate produces precisely the incremented multiindex word,
up to a permutation justified by its exact coordinate counts. -/
lemma word_increment_perm {m : ℕ} (β : MultiIndex m) (j : Fin 3)
    (horder : β.degree + 1 ≤ m) :
    (β.increment j horder).word.Perm (β.word ++ [j]) := by
  apply List.perm_iff_count.mpr
  intro i
  rw [word_count, List.count_append, word_count, increment_apply]
  by_cases h : i = j
  · subst i
    simp
  · simp [h, Ne.symm h]

end MultiIndex

namespace Test

/-- Concatenating words means applying the right-hand word first. -/
lemma coordinateWordDerivative_append (w z : List (Fin 3)) (φ : Test) :
    coordinateWordDerivative (w ++ z) φ =
      coordinateWordDerivative w (coordinateWordDerivative z φ) := by
  simp only [coordinateWordDerivative, List.foldr_append]

end Test

/-- The zeroth canonical test derivative is exactly the test. -/
lemma testDerivative_zero (m : ℕ) (φ : Test) :
    testDerivative (MultiIndex.zero m) φ = φ := by
  rw [testDerivative, ← Test.coordinateWordDerivative_eq_iterated]
  simp [MultiIndex.zero, MultiIndex.word,
    Test.coordinateWordDerivative]

/-- Smooth coordinate commutation allows the new derivative to act first on the test. -/
lemma testDerivative_increment {m : ℕ} (β : MultiIndex m) (j : Fin 3)
    (horder : β.degree + 1 ≤ m) (φ : Test) :
    testDerivative (β.increment j horder) φ =
      testDerivative β (Test.coordinateDerivative j φ) := by
  unfold testDerivative
  rw [← Test.coordinateWordDerivative_eq_iterated,
    ← Test.coordinateWordDerivative_eq_iterated]
  rw [Test.coordinateWordDerivative_perm (β.word_increment_perm j horder),
    Test.coordinateWordDerivative_append]
  rfl

/-- Every adjacent pair in the graph satisfies the first-order weak equation.
The sign uses the established convention that the inner product is linear in its
second argument. -/
lemma weakGraph_adjacent_identity {m : ℕ} {g : Ambient m}
    (hg : g ∈ weakGraph m) (β : MultiIndex m) (j : Fin 3)
    (horder : β.degree + 1 ≤ m) (φ : Test) :
    ⟪Test.toLp 2 φ, g (β.increment j horder)⟫_ℂ =
      -⟪Test.toLp 2 (Test.coordinateDerivative j φ), g β⟫_ℂ := by
  have hnext := (mem_weakGraph_iff g).mp hg (β.increment j horder) φ
  have hbase := (mem_weakGraph_iff g).mp hg β
    (Test.coordinateDerivative j φ)
  rw [testDerivative_increment, MultiIndex.degree_increment] at hnext
  rw [hnext, hbase, pow_succ]
  ring

lemma weakSpace_adjacent_identity {m : ℕ} (g : WeakSpace m)
    (β : MultiIndex m) (j : Fin 3) (horder : β.degree + 1 ≤ m)
    (φ : Test) :
    ⟪Test.toLp 2 φ, g.val (β.increment j horder)⟫_ℂ =
      -⟪Test.toLp 2 (Test.coordinateDerivative j φ), g.val β⟫_ℂ :=
  weakGraph_adjacent_identity g.property β j horder φ

end StrongCoupling.Analysis.Sobolev

open MeasureTheory Finset
open scoped Topology InnerProductSpace

namespace StrongCoupling.Analysis.Sobolev
namespace MultiIndex

lemma eq_zero_of_degree_eq_zero {m : ℕ} (β : MultiIndex m)
    (hβ : β.degree = 0) : β = zero m := by
  apply Subtype.ext
  funext j
  have hj : β.val j ≤ β.degree :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (β.val i)) (Finset.mem_univ j)
  change β.val j = 0
  exact Nat.eq_zero_of_le_zero (hj.trans_eq hβ)

lemma exists_positive_coordinate {m : ℕ} (β : MultiIndex m)
    (hβ : 0 < β.degree) : ∃ j : Fin 3, 0 < β.val j := by
  by_contra hn
  have hz : ∀ j, β.val j = 0 := fun j => Nat.eq_zero_of_not_pos (not_exists.mp hn j)
  simp [degree, hz] at hβ

/-- Remove one occurrence of coordinate `j`, retaining the same bounded-order index set. -/
def decrement {m : ℕ} (β : MultiIndex m) (j : Fin 3) : MultiIndex m :=
  ⟨fun i => β.val i - if i = j then 1 else 0,
    (Finset.sum_le_sum (fun i _ => Nat.sub_le (β.val i) _)).trans β.property⟩

@[simp] lemma decrement_apply {m : ℕ} (β : MultiIndex m) (j i : Fin 3) :
    (β.decrement j).val i = β.val i - if i = j then 1 else 0 := rfl

lemma degree_decrement_add_one {m : ℕ} (β : MultiIndex m) (j : Fin 3)
    (hj : 0 < β.val j) : (β.decrement j).degree + 1 = β.degree := by
  have hval : ∀ i, β.val i = (β.decrement j).val i + if i = j then 1 else 0 := by
    intro i
    by_cases hi : i = j
    · subst i
      simp only [decrement_apply]
      split_ifs <;> omega
    · simp [decrement_apply, hi]
  calc
    (β.decrement j).degree + 1 =
        ∑ i : Fin 3, ((β.decrement j).val i + if i = j then 1 else 0) := by
      simp [degree, Finset.sum_add_distrib]
    _ = β.degree := by
      unfold degree
      apply Finset.sum_congr rfl
      intro i _
      exact (hval i).symm

lemma increment_decrement {m : ℕ} (β : MultiIndex m) (j : Fin 3)
    (hj : 0 < β.val j) (horder : (β.decrement j).degree + 1 ≤ m) :
    (β.decrement j).increment j horder = β := by
  apply Subtype.ext
  funext i
  simp only [increment_apply, decrement_apply]
  by_cases hi : i = j
  · subst i
    split_ifs <;> omega
  · simp [hi]

end MultiIndex

/-- The adjacent first-order equations imply every canonical higher-order
weak equation in the graph definition. -/
theorem mem_weakGraph_of_adjacent_identities {m : ℕ} (g : Ambient m)
    (h : ∀ β : MultiIndex m, ∀ j : Fin 3, ∀ horder : β.degree + 1 ≤ m,
      ∀ φ : Test,
      ⟪Test.toLp 2 φ, g (β.increment j horder)⟫_ℂ =
        -⟪Test.toLp 2 (Test.coordinateDerivative j φ), g β⟫_ℂ) :
    g ∈ weakGraph m := by
  apply (mem_weakGraph_iff g).mpr
  suffices hall : ∀ d : ℕ, ∀ β : MultiIndex m, β.degree = d →
      ∀ φ : Test,
      ⟪Test.toLp 2 φ, g β⟫_ℂ = (-1 : ℂ) ^ β.degree *
        ⟪Test.toLp 2 (testDerivative β φ),
          g (MultiIndex.zero m)⟫_ℂ by
    intro β φ
    exact hall β.degree β rfl φ
  intro d
  induction d with
  | zero =>
    intro β hdegree φ
    have hzero := β.eq_zero_of_degree_eq_zero hdegree
    subst β
    rw [testDerivative_zero, hdegree]
    simp
  | succ d ih =>
    intro β hdegree φ
    obtain ⟨j, hj⟩ := β.exists_positive_coordinate (by omega)
    let γ := β.decrement j
    have hdeg : γ.degree + 1 = β.degree := β.degree_decrement_add_one j hj
    have hγdegree : γ.degree = d := by omega
    have horder : γ.degree + 1 ≤ m := hdeg.trans_le β.property
    have hrec : γ.increment j horder = β := β.increment_decrement j hj horder
    have hadj := h γ j horder φ
    rw [hrec] at hadj
    have hprev := ih γ hγdegree (Test.coordinateDerivative j φ)
    have htest : testDerivative β φ =
        testDerivative γ (Test.coordinateDerivative j φ) := by
      rw [← hrec, testDerivative_increment]
    rw [hadj, hprev, htest, hdegree, hγdegree, pow_succ]
    ring

/-- The coordinate criterion in both directions, with the first-order sign
coming from the fixed inner-product convention. -/
theorem mem_weakGraph_iff_adjacent_identities {m : ℕ} (g : Ambient m) :
    g ∈ weakGraph m ↔
      ∀ β : MultiIndex m, ∀ j : Fin 3, ∀ horder : β.degree + 1 ≤ m,
      ∀ φ : Test,
      ⟪Test.toLp 2 φ, g (β.increment j horder)⟫_ℂ =
        -⟪Test.toLp 2 (Test.coordinateDerivative j φ), g β⟫_ℂ := by
  constructor
  · intro hg β j horder φ
    exact weakGraph_adjacent_identity hg β j horder φ
  · exact mem_weakGraph_of_adjacent_identities g

end StrongCoupling.Analysis.Sobolev

open MeasureTheory
open scoped InnerProductSpace LineDeriv
namespace StrongCoupling.Analysis.Sobolev
namespace Test

lemma inner_toLp_coordinateDerivative (j : Fin 3) (φ f : Test) :
    ⟪toLp 2 φ, toLp 2 (coordinateDerivative j f)⟫_ℂ =
      -⟪toLp 2 (coordinateDerivative j φ), toLp 2 f⟫_ℂ := by
  have he := SchwartzMap.integral_bilinear_lineDerivOp_right_eq_neg_left
    (μ := (volume : Measure ℝ³)) φ.val f.val
    ((ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap)
    (axis j)
  change ⟪φ.val.toLp 2 volume,
    (LineDeriv.lineDerivOp (axis j) f.val).toLp 2 volume⟫_ℂ =
    -⟪(LineDeriv.lineDerivOp (axis j) φ.val).toLp 2 volume, f.val.toLp 2 volume⟫_ℂ
  rw [SchwartzMap.inner_toL2_toL2_eq φ.val (LineDeriv.lineDerivOp (axis j) f.val) volume,
    SchwartzMap.inner_toL2_toL2_eq (LineDeriv.lineDerivOp (axis j) φ.val) f.val volume]
  have hL (z w : ℂ) :
      ((ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap) z w =
        ⟪z, w⟫_ℂ := by
    change star z * w = w * star z
    exact mul_comm _ _
  simpa only [hL] using he


lemma inner_toLp_coordinateWordDerivative_reverse (w : List (Fin 3))
    (φ f : Test) :
    ⟪toLp 2 φ, toLp 2 (coordinateWordDerivative w f)⟫_ℂ =
      (-1 : ℂ) ^ w.length *
        ⟪toLp 2 (coordinateWordDerivative w.reverse φ), toLp 2 f⟫_ℂ := by
  induction w generalizing φ with
  | nil => simp [coordinateWordDerivative]
  | cons j w ih =>
    change ⟪toLp 2 φ, toLp 2 (coordinateDerivative j (coordinateWordDerivative w f))⟫_ℂ = _
    rw [inner_toLp_coordinateDerivative, ih]
    have hrev : coordinateWordDerivative ((j :: w).reverse) φ =
        coordinateWordDerivative w.reverse (coordinateDerivative j φ) := by
      simp only [List.reverse_cons, coordinateWordDerivative, List.foldr_append,
        List.foldr_cons, List.foldr_nil]
    rw [hrev, List.length_cons, pow_succ]
    ring

lemma inner_toLp_coordinateWordDerivative (w : List (Fin 3))
    (φ f : Test) :
    ⟪toLp 2 φ, toLp 2 (coordinateWordDerivative w f)⟫_ℂ =
      (-1 : ℂ) ^ w.length *
        ⟪toLp 2 (coordinateWordDerivative w φ), toLp 2 f⟫_ℂ := by
  rw [inner_toLp_coordinateWordDerivative_reverse,
    coordinateWordDerivative_perm (List.reverse_perm w) φ]

end Test

/-- The finite derivative tuple of a compact smooth test function. -/
def testCoordinates (m : ℕ) (f : Test) : Ambient m :=
  WithLp.toLp 2 (fun β => Test.toLp 2 (testDerivative β f))

lemma testCoordinates_mem (m : ℕ) (f : Test) :
    testCoordinates m f ∈ weakGraph m := by
  rw [mem_weakGraph_iff]
  intro β φ
  have he := Test.inner_toLp_coordinateWordDerivative β.word φ f
  rw [MultiIndex.word_length] at he
  simpa only [testCoordinates, testDerivative,
    ← Test.coordinateWordDerivative_eq_iterated,
    MultiIndex.zero, MultiIndex.word,
    List.replicate_zero, List.nil_append,
    Test.coordinateWordDerivative, List.foldr_nil] using he

/-- Canonical compact tests embedded in the closed weak Sobolev graph. -/
def ofTest (m : ℕ) (f : Test) : WeakSpace m :=
  ⟨testCoordinates m f, testCoordinates_mem m f⟩

end StrongCoupling.Analysis.Sobolev
