module

public import StrongCoupling.Analysis.Sobolev.Identities
public import Mathlib.Data.Nat.Choose.Basic

/-!
# The multiindex Leibniz recurrence

Binomial coefficients count how a derivative word splits between two factors. The
recurrence reindexes the lower boxes when a coordinate is incremented.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Finset
namespace StrongCoupling.Analysis.Sobolev.MultiIndex

variable {m : ℕ}

/-- The exact componentwise bounded multiindex box inside the finite carrier. -/
def lowerBox (β : MultiIndex m) : Finset (MultiIndex m) := by
  classical
  exact univ.filter (fun γ => ∀ i : Fin 3, γ.val i ≤ β.val i)

@[simp] lemma mem_lowerBox (β γ : MultiIndex m) :
    γ ∈ β.lowerBox ↔ ∀ i : Fin 3, γ.val i ≤ β.val i := by
  classical
  simp [lowerBox]

lemma mem_lowerBox_self (β : MultiIndex m) : β ∈ β.lowerBox :=
  (mem_lowerBox _ _).mpr (fun _ => le_rfl)

lemma zero_mem_lowerBox (β : MultiIndex m) : zero m ∈ β.lowerBox :=
  (mem_lowerBox _ _).mpr (fun _ => Nat.zero_le _)

lemma degree_le_of_mem_lowerBox {β γ : MultiIndex m} (hγ : γ ∈ β.lowerBox) :
    γ.degree ≤ β.degree :=
  Finset.sum_le_sum (fun i _ => (mem_lowerBox β γ).mp hγ i)

/-- Pointwise truncated subtraction always remains in the same bounded-order carrier. -/
def subIndex (β γ : MultiIndex m) : MultiIndex m :=
  ⟨fun i => β.val i - γ.val i,
    (Finset.sum_le_sum (fun i _ => Nat.sub_le (β.val i) (γ.val i))).trans β.property⟩

@[simp] lemma subIndex_apply (β γ : MultiIndex m) (i : Fin 3) :
    (β.subIndex γ).val i = β.val i - γ.val i := rfl

lemma subIndex_mem_lowerBox (β γ : MultiIndex m) : β.subIndex γ ∈ β.lowerBox :=
  (mem_lowerBox _ _).mpr (fun _i => Nat.sub_le _ _)

lemma degree_subIndex_le (β γ : MultiIndex m) : (β.subIndex γ).degree ≤ β.degree :=
  degree_le_of_mem_lowerBox (subIndex_mem_lowerBox β γ)

lemma subIndex_add_eq {β γ : MultiIndex m} (hγ : γ ∈ β.lowerBox) (i : Fin 3) :
    (β.subIndex γ).val i + γ.val i = β.val i :=
  Nat.sub_add_cancel ((mem_lowerBox β γ).mp hγ i)

lemma degree_subIndex_add {β γ : MultiIndex m} (hγ : γ ∈ β.lowerBox) :
    (β.subIndex γ).degree + γ.degree = β.degree := by
  rw [degree, degree, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => subIndex_add_eq hγ i)

@[simp] lemma subIndex_zero (β : MultiIndex m) : β.subIndex (zero m) = β := by
  apply Subtype.ext
  funext i
  change (β.subIndex (zero m)).val i = β.val i
  rw [subIndex_apply]
  simp [zero]

@[simp] lemma subIndex_self (β : MultiIndex m) : β.subIndex β = zero m := by
  apply Subtype.ext
  funext i
  simp [subIndex_apply, zero]

lemma lowerBox_zero : (zero m).lowerBox = {zero m} := by
  classical
  ext γ
  rw [mem_lowerBox, mem_singleton]
  constructor
  · intro h
    apply Subtype.ext
    funext i
    exact Nat.eq_zero_of_le_zero (h i)
  · rintro rfl
    exact fun _ => le_rfl

/-- The natural coefficient multiplies the three ordinary binomial choices. -/
def chooseCoeff (β γ : MultiIndex m) : ℕ :=
  ∏ i : Fin 3, (β.val i).choose (γ.val i)

@[simp] lemma chooseCoeff_zero (β : MultiIndex m) : β.chooseCoeff (zero m) = 1 := by
  simp [chooseCoeff, zero]

@[simp] lemma chooseCoeff_self (β : MultiIndex m) : β.chooseCoeff β = 1 := by
  simp [chooseCoeff]

lemma chooseCoeff_eq_zero_of_not_mem {β γ : MultiIndex m} (hγ : γ ∉ β.lowerBox) :
    β.chooseCoeff γ = 0 := by
  classical
  have hn : ¬ ∀ i : Fin 3, γ.val i ≤ β.val i := by simpa only [mem_lowerBox] using hγ
  obtain ⟨j, hj⟩ := not_forall.mp hn
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  exact Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hj)

/-- Every lower-box coefficient index can be incremented when the target can be. -/
lemma increment_admissible {β γ : MultiIndex m} (hγ : γ ∈ β.lowerBox)
    (horder : β.degree + 1 ≤ m) : γ.degree + 1 ≤ m :=
  (Nat.add_le_add_right (degree_le_of_mem_lowerBox hγ) 1).trans horder

lemma subIndex_increment_admissible (β γ : MultiIndex m)
    (horder : β.degree + 1 ≤ m) : (β.subIndex γ).degree + 1 ≤ m :=
  (Nat.add_le_add_right (degree_subIndex_le β γ) 1).trans horder

lemma increment_mem_lowerBox {β γ : MultiIndex m} (hγ : γ ∈ β.lowerBox)
    (j : Fin 3) (horder : β.degree + 1 ≤ m) :
    γ.increment j (increment_admissible hγ horder) ∈ (β.increment j horder).lowerBox := by
  apply (mem_lowerBox _ _).mpr
  intro i
  simp only [increment_apply]
  exact Nat.add_le_add_right ((mem_lowerBox β γ).mp hγ i) _

/-- Incrementing both indices neither creates nor removes box membership. -/
lemma increment_mem_lowerBox_iff (β γ : MultiIndex m) (j : Fin 3)
    (hβ : β.degree + 1 ≤ m) (hγ : γ.degree + 1 ≤ m) :
    γ.increment j hγ ∈ (β.increment j hβ).lowerBox ↔ γ ∈ β.lowerBox := by
  simp only [mem_lowerBox, increment_apply, Nat.add_le_add_iff_right]

lemma increment_injective (j : Fin 3) {β γ : MultiIndex m}
    (hβ : β.degree + 1 ≤ m) (hγ : γ.degree + 1 ≤ m)
    (h : β.increment j hβ = γ.increment j hγ) : β = γ := by
  apply Subtype.ext
  funext i
  have hi := congrArg (fun δ : MultiIndex m => δ.val i) h
  simp only [increment_apply] at hi
  exact Nat.add_right_cancel hi

lemma decrement_increment (β : MultiIndex m) (j : Fin 3)
    (horder : β.degree + 1 ≤ m) : (β.increment j horder).decrement j = β := by
  apply Subtype.ext
  funext i
  simp only [decrement_apply, increment_apply]
  omega

lemma decrement_mem_lowerBox {β γ : MultiIndex m} (j : Fin 3)
    (horder : β.degree + 1 ≤ m) (hγ : γ ∈ (β.increment j horder).lowerBox)
    (_hpos : 0 < γ.val j) : γ.decrement j ∈ β.lowerBox := by
  apply (mem_lowerBox _ _).mpr
  intro i
  have hi := (mem_lowerBox _ _).mp hγ i
  simp only [increment_apply] at hi
  simp only [decrement_apply]
  by_cases hij : i = j
  · subst i
    split_ifs at * <;> omega
  · simp only [ite_eq_right hij] at *
    omega

lemma subIndex_increment_left {β γ : MultiIndex m} (hγ : γ ∈ β.lowerBox)
    (j : Fin 3) (horder : β.degree + 1 ≤ m) :
    (β.increment j horder).subIndex γ =
      (β.subIndex γ).increment j (subIndex_increment_admissible β γ horder) := by
  apply Subtype.ext
  funext i
  have hi := (mem_lowerBox β γ).mp hγ i
  simp only [subIndex_apply, increment_apply]
  omega

lemma subIndex_increment_both (β γ : MultiIndex m) (j : Fin 3)
    (hβ : β.degree + 1 ≤ m) (hγ : γ.degree + 1 ≤ m) :
    (β.increment j hβ).subIndex (γ.increment j hγ) = β.subIndex γ := by
  apply Subtype.ext
  funext i
  simp only [subIndex_apply, increment_apply]
  omega

lemma subIndex_eq_subIndex_decrement {β γ : MultiIndex m} (j : Fin 3)
    (horder : β.degree + 1 ≤ m) (hpos : 0 < γ.val j) :
    (β.increment j horder).subIndex γ = β.subIndex (γ.decrement j) := by
  apply Subtype.ext
  funext i
  simp only [subIndex_apply, increment_apply, decrement_apply]
  by_cases hij : i = j
  · subst i
    split_ifs <;> omega
  · simp only [ite_eq_right hij]
    omega

/-- Isolate one factor in the natural multiindex binomial coefficient. -/
lemma chooseCoeff_split (β γ : MultiIndex m) (j : Fin 3) :
    β.chooseCoeff γ = (β.val j).choose (γ.val j) *
      ∏ i ∈ (Finset.univ : Finset (Fin 3)).erase j, (β.val i).choose (γ.val i) := by
  classical
  exact (Finset.mul_prod_erase Finset.univ (fun i => (β.val i).choose (γ.val i))
    (Finset.mem_univ j)).symm

/-- Coordinatewise Pascal, including the zero boundary without a negative index. -/
lemma chooseCoeff_increment (β γ : MultiIndex m) (j : Fin 3)
    (horder : β.degree + 1 ≤ m) :
    (β.increment j horder).chooseCoeff γ = β.chooseCoeff γ +
      if 0 < γ.val j then β.chooseCoeff (γ.decrement j) else 0 := by
  classical
  let P := ∏ i ∈ (Finset.univ : Finset (Fin 3)).erase j, (β.val i).choose (γ.val i)
  have hi : (β.increment j horder).chooseCoeff γ =
      (β.val j + 1).choose (γ.val j) * P := by
    rw [chooseCoeff_split _ _ j]
    simp only [increment_apply, ite_true]
    congr 1
    apply Finset.prod_congr rfl
    intro i himem
    have hij : i ≠ j := (Finset.mem_erase.mp himem).1
    simp [hij]
  have hd : β.chooseCoeff (γ.decrement j) = (β.val j).choose (γ.val j - 1) * P := by
    rw [chooseCoeff_split _ _ j]
    simp only [decrement_apply, ite_true]
    congr 1
    apply Finset.prod_congr rfl
    intro i himem
    have hij : i ≠ j := (Finset.mem_erase.mp himem).1
    simp [hij]
  have hb : β.chooseCoeff γ = (β.val j).choose (γ.val j) * P := chooseCoeff_split β γ j
  by_cases hpos : 0 < γ.val j
  · rw [hi, hb, ite_eq_left hpos, hd, Nat.choose_succ_left _ _ hpos]
    ring
  · have hz : γ.val j = 0 := Nat.eq_zero_of_not_pos hpos
    rw [hi, hb, ite_eq_right hpos, hz]
    simp

end StrongCoupling.Analysis.Sobolev.MultiIndex

open Finset
namespace StrongCoupling.Analysis.Sobolev.MultiIndex

variable {m : ℕ} {V : Type*} [AddCommMonoid V]

/-- The membership proof supplied by `attach` keeps each increment inside its lower box. -/
theorem sum_chooseCoeff_increment (β : MultiIndex m) (j : Fin 3)
    (horder : β.degree + 1 ≤ m) (H : MultiIndex m → MultiIndex m → V) :
    (∑ γ ∈ (β.increment j horder).lowerBox,
      (β.increment j horder).chooseCoeff γ • H γ ((β.increment j horder).subIndex γ)) =
    (∑ γ ∈ β.lowerBox, β.chooseCoeff γ •
      H γ ((β.subIndex γ).increment j (subIndex_increment_admissible β γ horder))) +
    (∑ γ ∈ β.lowerBox.attach, β.chooseCoeff γ.val •
      H (γ.val.increment j (increment_admissible γ.property horder)) (β.subIndex γ.val)) := by
  classical
  have hsubset : β.lowerBox ⊆ (β.increment j horder).lowerBox := by
    intro γ hγ
    apply (mem_lowerBox _ _).mpr
    intro i
    have hi := (mem_lowerBox β γ).mp hγ i
    simp only [increment_apply]
    omega
  have hfirst :
      (∑ γ ∈ (β.increment j horder).lowerBox,
        β.chooseCoeff γ • H γ ((β.increment j horder).subIndex γ)) =
      ∑ γ ∈ β.lowerBox, β.chooseCoeff γ •
        H γ ((β.subIndex γ).increment j (subIndex_increment_admissible β γ horder)) := by
    calc
      _ = ∑ γ ∈ β.lowerBox, β.chooseCoeff γ •
          H γ ((β.increment j horder).subIndex γ) := by
        apply Eq.symm
        apply Finset.sum_subset hsubset
        intro γ hγ hnot
        rw [chooseCoeff_eq_zero_of_not_mem hnot, zero_nsmul]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro γ hγ
        rw [subIndex_increment_left hγ j horder]
  let S := (β.increment j horder).lowerBox.filter (fun γ => 0 < γ.val j)
  have hpositive :
      (∑ γ ∈ (β.increment j horder).lowerBox,
        (if 0 < γ.val j then β.chooseCoeff (γ.decrement j) else 0) •
          H γ ((β.increment j horder).subIndex γ)) =
      ∑ γ ∈ S, β.chooseCoeff (γ.decrement j) •
        H γ ((β.increment j horder).subIndex γ) := by
    dsimp only [S]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro γ hγ
    by_cases hpos : 0 < γ.val j <;> simp [hpos]
  have hsecond :
      (∑ γ ∈ S, β.chooseCoeff (γ.decrement j) •
        H γ ((β.increment j horder).subIndex γ)) =
      ∑ γ ∈ β.lowerBox.attach, β.chooseCoeff γ.val •
        H (γ.val.increment j (increment_admissible γ.property horder)) (β.subIndex γ.val) := by
    apply Eq.symm
    refine Finset.sum_bij
      (fun γ (_hγ : γ ∈ β.lowerBox.attach) =>
        γ.val.increment j (increment_admissible γ.property horder)) ?_ ?_ ?_ ?_
    · intro γ hγ
      apply Finset.mem_filter.mpr
      constructor
      · exact increment_mem_lowerBox γ.property j horder
      · simp [increment_apply]
    · intro γ₁ hγ₁ γ₂ hγ₂ heq
      apply Subtype.ext
      exact increment_injective j _ _ heq
    · intro δ hδ
      have hb : δ ∈ (β.increment j horder).lowerBox := (Finset.mem_filter.mp hδ).1
      have hp : 0 < δ.val j := (Finset.mem_filter.mp hδ).2
      have hd : δ.decrement j ∈ β.lowerBox := decrement_mem_lowerBox j horder hb hp
      refine ⟨⟨δ.decrement j, hd⟩, Finset.mem_attach _ _, ?_⟩
      exact increment_decrement δ j hp (increment_admissible hd horder)
    · intro γ hγ
      rw [decrement_increment, subIndex_increment_both]
  calc
    (∑ γ ∈ (β.increment j horder).lowerBox,
      (β.increment j horder).chooseCoeff γ • H γ ((β.increment j horder).subIndex γ)) =
        (∑ γ ∈ (β.increment j horder).lowerBox,
          β.chooseCoeff γ • H γ ((β.increment j horder).subIndex γ)) +
        (∑ γ ∈ (β.increment j horder).lowerBox,
          (if 0 < γ.val j then β.chooseCoeff (γ.decrement j) else 0) •
            H γ ((β.increment j horder).subIndex γ)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro γ hγ
      rw [chooseCoeff_increment β γ j horder, add_nsmul]
    _ = _ := congrArg₂ (· + ·) hfirst (hpositive.trans hsecond)

end StrongCoupling.Analysis.Sobolev.MultiIndex
