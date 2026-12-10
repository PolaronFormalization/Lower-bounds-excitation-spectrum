module

public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Strong convergence of unitaries

It suffices to check the Cauchy property on a Hilbert basis, in both directions.
The identity relating distances for a unitary and its inverse passes to the limit
and supplies both inverse identities.
-/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology

namespace StrongCoupling.Analysis.Spectral

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Approximate a vector by a finite basis expansion, then use isometry
to control the tails uniformly in the sequence. -/
theorem cauchy_unitary_of_cauchy_basis (b : HilbertBasis ι ℂ H) (U : ℕ → H ≃ₗᵢ[ℂ] H)
    (h : ∀ i, CauchySeq (fun n => U n (b i))) (x : H) :
    CauchySeq (fun n => U n x) := by
  choose y hy using fun i => cauchySeq_tendsto_of_complete (h i)
  apply Metric.cauchySeq_iff'.2
  intro ε hε
  have hδ : 0 < ε / 3 := by positivity
  obtain ⟨s, hs⟩ := (Metric.tendsto_nhds.mp (b.hasSum_repr x) _ hδ).exists
  let z := ∑ i ∈ s, b.repr x i • b i
  have hz : dist z x < ε / 3 := hs
  have hsum : Tendsto (fun n => U n z) atTop (𝓝 (∑ i ∈ s, b.repr x i • y i)) := by
    simp only [z, map_sum, map_smul]
    exact tendsto_finsetSum _ (fun i _ => (hy i).const_smul _)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hsum.cauchySeq _ hδ
  refine ⟨N, fun n hn => ?_⟩
  calc
    dist (U n x) (U N x)
        ≤ dist (U n x) (U n z) + dist (U n z) (U N z) + dist (U N z) (U N x) :=
          (dist_triangle _ _ _).trans (add_le_add_left (dist_triangle _ _ _) _)
    _ < ε := by
      rw [LinearIsometryEquiv.dist_map, LinearIsometryEquiv.dist_map, dist_comm x z]
      have hmid : dist (U n z) (U N z) < ε / 3 := hN n hn
      linarith

/-- A sequence of unitaries and its inverses converge strongly to mutually inverse
unitaries if both sequences are Cauchy on every basis vector. -/
theorem exists_unitary_limit_of_cauchy_basis (b : HilbertBasis ι ℂ H) (U : ℕ → H ≃ₗᵢ[ℂ] H)
    (h : ∀ i, CauchySeq (fun n => U n (b i)))
    (h' : ∀ i, CauchySeq (fun n => (U n).symm (b i))) :
    ∃ W : H ≃ₗᵢ[ℂ] H, (∀ x, Tendsto (fun n => U n x) atTop (𝓝 (W x))) ∧
      (∀ x, Tendsto (fun n => (U n).symm x) atTop (𝓝 (W.symm x))) := by
  choose f hf using fun x => cauchySeq_tendsto_of_complete (cauchy_unitary_of_cauchy_basis b U h x)
  choose g hg using fun y => cauchySeq_tendsto_of_complete
    (cauchy_unitary_of_cauchy_basis b (fun n => (U n).symm) h' y)
  have hd (x y : H) : dist (f x) y = dist x (g y) := by
    have ht : Tendsto (fun n => dist (U n x) y) atTop (𝓝 (dist (f x) y)) :=
      (hf x).dist tendsto_const_nhds
    apply tendsto_nhds_unique ht
    refine (tendsto_const_nhds.dist (hg y)).congr' ?_
    filter_upwards with n
    rw [← (U n).dist_map, LinearIsometryEquiv.apply_symm_apply]
  let W : H ≃ₗᵢ[ℂ] H :=
    { toFun := f
      invFun := g
      left_inv := fun x => (dist_eq_zero.mp ((hd x (f x)).symm.trans (dist_self _))).symm
      right_inv := fun y => dist_eq_zero.mp ((hd (g y) y).trans (dist_self _))
      map_add' := fun x y => tendsto_nhds_unique (hf (x + y))
        (((hf x).add (hf y)).congr' (Eventually.of_forall fun n => (map_add (U n) x y).symm))
      map_smul' := fun c x => tendsto_nhds_unique (hf (c • x))
        (((hf x).const_smul c).congr' (Eventually.of_forall fun n => (map_smul (U n) c x).symm))
      norm_map' := fun x => tendsto_nhds_unique (hf x).norm
        (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ((U n).norm_map x).symm)) }
  exact ⟨W, hf, hg⟩

end StrongCoupling.Analysis.Spectral
