module

public import MathPhys.QFT.Fock.TensorSymmetric

/-!
# Polarization of symmetric tensors

A finite sum over sign choices expresses every symmetric product of `n`
one-particle factors as a linear combination of diagonal tensor powers.
The exact coefficient is `2^n n!`, including the scalar vacuum case.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Fock

def polarizationSign (b : Bool) : ℂ := if b then 1 else -1
theorem polarizationSign_not (b : Bool) : polarizationSign (!b) = -polarizationSign b := by
  cases b <;> norm_num [polarizationSign]
theorem polarizationSign_sq (b : Bool) : polarizationSign b * polarizationSign b = 1 := by
  cases b <;> norm_num [polarizationSign]

theorem polarizationSign_product_flip {n : ℕ} (δ : Fin n → Bool) (i : Fin n) :
    (∏ j, polarizationSign (Function.update δ i (!δ i) j)) = -(∏ j, polarizationSign (δ j)) := by
  classical
  have hf : (fun j => polarizationSign (Function.update δ i (!δ i) j)) =
      Function.update (fun j => polarizationSign (δ j)) i (polarizationSign (!δ i)) := by
    funext j
    by_cases h : j = i <;> simp [h]
  rw [hf, Finset.prod_update_of_mem (Finset.mem_univ i), polarizationSign_not]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp [Finset.sdiff_singleton_eq_erase]

theorem polarizationSign_missing_sum {n : ℕ} (k : Fin n → Fin n)
    (i : Fin n) (hi : ∀ j, k j ≠ i) :
    (∑ δ : Fin n → Bool, (∏ j, polarizationSign (δ j)) * (∏ j, polarizationSign (δ (k j)))) = 0 := by
  classical
  apply Finset.sum_ninvolution (fun δ => Function.update δ i (!δ i))
  · intro δ
    have hf : (fun j => polarizationSign (Function.update δ i (!δ i) (k j))) =
        fun j => polarizationSign (δ (k j)) := by
      funext j
      simp [Function.update_of_ne (hi j)]
    rw [polarizationSign_product_flip, hf]
    ring
  · intro δ _ he
    have h := congrFun he i
    simp at h
  · intro δ
    exact Finset.mem_univ _
  · intro δ
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [h]

theorem polarizationSign_assignment_sum {n : ℕ} (k : Fin n → Fin n) :
    (∑ δ : Fin n → Bool, (∏ j, polarizationSign (δ j)) * (∏ j, polarizationSign (δ (k j)))) =
      if Function.Bijective k then (2:ℂ)^n else 0 := by
  classical
  by_cases hk : Function.Bijective k
  · rw [ite_eq_left hk]
    have he (δ : Fin n → Bool) :
        (∏ j, polarizationSign (δ j)) * (∏ j, polarizationSign (δ (k j))) = 1 := by
      rw [hk.prod_comp (fun j => polarizationSign (δ j)), ← Finset.prod_mul_distrib]
      simp only [polarizationSign_sq, Finset.prod_const_one]
    simp_rw [he]
    simp
  · rw [ite_eq_right hk]
    have hns : ¬Function.Surjective k := by
      intro hs
      exact hk ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
    unfold Function.Surjective at hns
    push Not at hns
    obtain ⟨i, hi⟩ := hns
    exact polarizationSign_missing_sum k i hi

theorem polarizationSign_multilinear_expansion {n : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℂ V]
    (T : MultilinearMap (RingHom.id ℂ) (fun _ : Fin n => OneParticleSpace) V) (g : Fin n → OneParticleSpace) :
    (∑ δ : Fin n → Bool, (∏ j, polarizationSign (δ j)) •
      T (fun _ => ∑ j, polarizationSign (δ j) • g j)) =
    ∑ k : Fin n → Fin n, (if Function.Bijective k then (2:ℂ)^n else 0) • T (fun j => g (k j)) := by
  classical
  simp_rw [T.map_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  simp_rw [T.map_smul_univ, smul_smul]
  simp only [RingHom.id_apply]
  rw [← Finset.sum_smul, polarizationSign_assignment_sum]

def permutationEquiv (n : ℕ) :
    Equiv.Perm (Fin n) ≃ {k : Fin n → Fin n // Function.Bijective k} where
  toFun σ := ⟨σ, σ.bijective⟩
  invFun k := Equiv.ofBijective k.val k.property
  left_inv σ := by ext i; rfl
  right_inv k := by rfl

theorem symmetricTensor_polarization (n : ℕ) (g : Fin n → OneParticleSpace) :
    (∑ δ : Fin n → Bool, (∏ j, polarizationSign (δ j)) •
      symmetricTensor n (fun _ => ∑ j, polarizationSign (δ j) • g j)) =
      ((2:ℂ)^n * (n.factorial:ℂ)) • symmetricTensor n g := by
  classical
  change (∑ δ : Fin n → Bool, (∏ j, polarizationSign (δ j)) •
    (symmetricTensor n).toMultilinearMap (fun _ => ∑ j, polarizationSign (δ j) • g j)) = _
  rw [polarizationSign_multilinear_expansion]
  have he (k : Fin n → Fin n) :
      (if Function.Bijective k then (2:ℂ)^n else 0) • symmetricTensor n (fun j => g (k j)) =
      if Function.Bijective k then (2:ℂ)^n • symmetricTensor n g else 0 := by
    split_ifs with hk
    · have h := symmetricTensor_permutation n g (Equiv.ofBijective k hk).symm
      simpa using congrArg (fun v => (2:ℂ)^n • v) h
    · simp
  change (∑ k : Fin n → Fin n, (if Function.Bijective k then (2:ℂ)^n else 0) •
    symmetricTensor n (fun j => g (k j))) = _
  simp_rw [he]
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (p := Function.Bijective) _ (fun _ => by simp) (fun _ => (2:ℂ)^n • symmetricTensor n g)]
  rw [← (permutationEquiv n).sum_comp]
  simp [Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_comm]


end Fock
