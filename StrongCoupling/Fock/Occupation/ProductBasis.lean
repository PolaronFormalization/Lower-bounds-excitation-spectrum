module

public import MathPhys.QFT.Fock.TensorDensity

/-!
# Product Hilbert bases on finite sectors

On the full L² space of n particle coordinates, products of one-particle
basis vectors are orthonormal and total. The density proof approximates
one factor at a time.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped InnerProductSpace
namespace Fock
variable {J : Type*}

lemma tensor_basis_orthonormal (b : HilbertBasis J ℂ OneParticleSpace) (n : ℕ) :
    Orthonormal ℂ (fun s : Fin n → J => tensor n (fun i => b (s i))) := by
  classical
  rw [orthonormal_iff_ite]
  intro s t
  rw [tensor_inner]
  simp_rw [(orthonormal_iff_ite.mp b.orthonormal)]
  by_cases h : s = t
  · subst t
    simp
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ : ∃ i, s i ≠ t i := by
      by_contra hn
      push Not at hn
      exact h (funext hn)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Closed subspaces containing the basis products contain all tensors. -/
lemma tensor_basis_dense_criterion (b : HilbertBasis J ℂ OneParticleSpace) (n : ℕ)
    (V : Submodule ℂ (AmbientSector n)) (hV : IsClosed (V : Set (AmbientSector n)))
    (hb : ∀ s : Fin n → J, tensor n (fun i => b (s i)) ∈ V) : V = ⊤ := by
  classical
  apply tensor_dense_criterion n V hV
  have hfactor (s : Finset (Fin n)) :
      ∀ f : Fin n → OneParticleSpace, (∀ i, i ∉ s → ∃ j, f i = b j) → tensor n f ∈ V := by
    induction s using Finset.induction with
    | empty =>
      intro f hf
      choose j hj using (fun i => hf i (Finset.notMem_empty i))
      have he : f = fun i => b (j i) := funext hj
      rw [he]
      exact hb j
    | @insert i s hi ih =>
      intro f hf
      let L := (tensorContinuous n).toContinuousLinearMap f i
      let W := V.comap L.toLinearMap
      have hW : IsClosed (W : Set OneParticleSpace) := hV.preimage L.continuous
      have hbj (j : J) : b j ∈ W := by
        change tensor n (Function.update f i (b j)) ∈ V
        apply ih
        intro k hk
        by_cases hki : k = i
        · subst k
          exact ⟨j,by simp⟩
        · rw [Function.update_of_ne hki]
          exact hf k (by simp [hki,hk])
      have hspan : Submodule.span ℂ (Set.range b) ≤ W := by
        apply Submodule.span_le.2
        rintro _ ⟨j,rfl⟩
        exact hbj j
      have hclosure := (Submodule.span ℂ (Set.range b)).topologicalClosure_minimal hspan hW
      rw [b.dense_span] at hclosure
      have hmem : f i ∈ W := hclosure Submodule.mem_top
      change tensor n (Function.update f i (f i)) ∈ V at hmem
      simpa only [Function.update_eq_self] using hmem
  intro f
  exact hfactor Finset.univ f (by simp)

/-- The product basis indexed by ordered labels, before symmetrization. -/
def tensorHilbertBasis (b : HilbertBasis J ℂ OneParticleSpace) (n : ℕ) :
    HilbertBasis (Fin n → J) ℂ (AmbientSector n) :=
  HilbertBasis.mk (tensor_basis_orthonormal b n) (by
    have htop : (Submodule.span ℂ (Set.range (fun s : Fin n → J => tensor n (fun i => b (s i))))).topologicalClosure = ⊤ := by
      apply tensor_basis_dense_criterion b n _ (Submodule.isClosed_topologicalClosure _)
      intro s
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self s))
    rw [htop])

lemma tensorHilbertBasis_apply (b : HilbertBasis J ℂ OneParticleSpace) (n : ℕ) (s : Fin n → J) :
    tensorHilbertBasis b n s = tensor n (fun i => b (s i)) :=
  congrFun (HilbertBasis.coe_mk _ _) s

end Fock

end
