module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Uniqueness of an ordered eigenvalue list

If the first list has a larger entry at index `n`, its first `n+1` vectors are
orthogonal to the entire tail of the second basis starting at `n`. They would
lie in a space of dimension `n`. The argument counts multiplicities and allows
unrelated choices of basis within repeated eigenspaces.
-/

@[expose] public section

set_option autoImplicit false

open Submodule
open scoped InnerProductSpace

namespace StrongCoupling.Analysis.Spectral

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  {r s : ℕ → ℝ}

private theorem ordered_le_of_orthogonal {u : ℕ → H}
    (hu : Orthonormal 𝕜 u) (v : HilbertBasis ℕ 𝕜 H)
    (hr : Antitone r) (hs : Antitone s)
    (h : ∀ i j, s j < r i → ⟪v j, u i⟫_𝕜 = 0) : r ≤ s := by
  intro n
  by_contra! hlt
  let U := u ∘ (Fin.val : Fin (n + 1) → ℕ)
  let V := v ∘ (Fin.val : Fin n → ℕ)
  have hspan : span 𝕜 (Set.range U) ≤ span 𝕜 (Set.range V) := by
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hexp : U i = ∑ j ∈ Finset.range n, v.repr (U i) j • v j := by
      refine (v.hasSum_repr (U i)).tsum_eq.symm.trans (tsum_eq_sum ?_)
      intro j hj
      have hjn : n ≤ j := le_of_not_gt (mt Finset.mem_range.mpr hj)
      have hji : s j < r i := (hs hjn).trans_lt (hlt.trans_le (hr (Nat.le_of_lt_succ i.isLt)))
      rw [v.repr_apply_apply, show ⟪v j, U i⟫_𝕜 = 0 from h i j hji, zero_smul]
    rw [hexp]
    exact sum_mem fun j hj => smul_mem _ _ (subset_span ⟨⟨j, Finset.mem_range.mp hj⟩, rfl⟩)
  let := Module.Finite.span_of_finite 𝕜 (Set.finite_range V)
  have hd := Submodule.finrank_mono hspan
  have hU : LinearIndependent 𝕜 U := (hu.comp _ Fin.val_injective).linearIndependent
  have hV : LinearIndependent 𝕜 V := (v.orthonormal.comp _ Fin.val_injective).linearIndependent
  rw [finrank_span_eq_card hU, finrank_span_eq_card hV, Fintype.card_fin, Fintype.card_fin] at hd
  exact Nat.not_succ_le_self n hd

/-- Two antitone lists agree when the corresponding basis vectors are orthogonal
whenever their labels differ. -/
theorem ordered_labels_eq_of_orthogonal (u v : HilbertBasis ℕ 𝕜 H)
    (hr : Antitone r) (hs : Antitone s)
    (h : ∀ i j, r i ≠ s j → ⟪u i, v j⟫_𝕜 = 0) : r = s := by
  apply le_antisymm
  · exact ordered_le_of_orthogonal u.orthonormal v hr hs
      (fun i j hij => inner_eq_zero_symm.mp (h i j hij.ne'))
  · exact ordered_le_of_orthogonal v.orthonormal u hs hr (fun j i hij => h i j hij.ne)

variable {A : H →L[𝕜] H}

private theorem orthogonal_of_distinct_eigenvalues (hA : A.toLinearMap.IsSymmetric)
    {x y : H} {a b : ℝ} (hx : A x = (a : 𝕜) • x) (hy : A y = (b : 𝕜) • y)
    (hne : a ≠ b) : ⟪x, y⟫_𝕜 = 0 := by
  have he := hA.apply_clm x y
  rw [hx, hy, inner_smul_left, inner_smul_right, RCLike.conj_ofReal] at he
  exact (mul_eq_mul_right_iff.mp he).resolve_left fun hab => hne (RCLike.ofReal_injective hab)

/-- For a symmetric operator, any two Hilbert eigenbases listed in nonincreasing
order give the same real eigenvalue sequence. -/
theorem ordered_eigenvalues_eq (hA : A.toLinearMap.IsSymmetric) (u v : HilbertBasis ℕ 𝕜 H)
    (hr : Antitone r) (hs : Antitone s)
    (hu : ∀ i, A (u i) = (r i : 𝕜) • u i) (hv : ∀ j, A (v j) = (s j : 𝕜) • v j) :
    r = s :=
  ordered_labels_eq_of_orthogonal u v hr hs
    (fun i j => orthogonal_of_distinct_eigenvalues hA (hu i) (hv j))

/-- Compare bases on two descriptions of the same subspace. All eigenvector
equations are stated for the ambient operator, so no transport of restricted
operators or their eigenvectors is needed. -/
theorem ordered_eigenvalues_eq_of_submodule_eq {M N : Submodule 𝕜 H}
    (hA : A.toLinearMap.IsSymmetric) (hMN : M = N)
    (u : HilbertBasis ℕ 𝕜 M) (v : HilbertBasis ℕ 𝕜 N)
    (hr : Antitone r) (hs : Antitone s)
    (hu : ∀ i, A (u i).val = (r i : 𝕜) • (u i).val)
    (hv : ∀ j, A (v j).val = (s j : 𝕜) • (v j).val) : r = s := by
  subst N
  exact ordered_labels_eq_of_orthogonal u v hr hs
    (fun i j => orthogonal_of_distinct_eigenvalues hA (hu i) (hv j))

end StrongCoupling.Analysis.Spectral
