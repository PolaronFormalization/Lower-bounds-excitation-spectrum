module

public import MathPhys.QFT.Fock.SectorRealization
public import MathPhys.QFT.Fock.Multiplier
public import MathPhys.Analysis.Operators.Unitary

/-!
# Maximal real multiplication on bosonic sectors

A measurable permutation-invariant real coefficient defines a self-adjoint
operator on its exact L² product domain in every bosonic sector, including
the scalar vacuum. The graph identity uses the existing sector embedding.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace Fock

/-- Maximal real multiplication on one bosonic sector. -/
def sectorOperator (n : ℕ) (m : Configuration n → ℝ) (hm : Measurable m)
    (hs : ∀ (τ : Equiv.Perm (Fin n)) k, m (fun i => k (τ i)) = m k) :
    Sector n →ₗ.[ℂ] Sector n :=
  (MathPhys.L2.subspaceMultiplier (symmetricWeight_invariant n hm hs)).unitaryConj
    (sectorRealization n).symm

theorem sectorOperator_isSelfAdjoint (n : ℕ) (m : Configuration n → ℝ) (hm : Measurable m)
    (hs : ∀ (τ : Equiv.Perm (Fin n)) k, m (fun i => k (τ i)) = m k) :
    IsSelfAdjoint (sectorOperator n m hm hs) :=
  LinearPMap.unitaryConj_isSelfAdjoint _ _
    (MathPhys.L2.subspaceMultiplier_isSelfAdjoint (symmetricWeight_invariant n hm hs))

/-- The entire graph is exactly the pointwise product with an L² output. -/
theorem sectorOperator_graph_iff (n : ℕ) (m : Configuration n → ℝ) (hm : Measurable m)
    (hs : ∀ (τ : Equiv.Perm (Fin n)) k, m (fun i => k (τ i)) = m k)
    (u v : Sector n) :
    (u,v) ∈ (sectorOperator n m hm hs).graph ↔
      (fun k => (m k : ℂ) • sectorEmbedding n u k) =ᵐ[sectorMeasure n] sectorEmbedding n v := by
  rw [sectorOperator,LinearPMap.unitaryConj_graph_iff]
  simp only [LinearIsometryEquiv.symm_symm]
  let A := MathPhys.L2.subspaceMultiplier (symmetricWeight_invariant n hm hs)
  constructor
  · intro h
    obtain ⟨w,hw,ha⟩ := A.mem_graph_iff.mp h
    have he := MathPhys.L2.subspaceMultiplier_ae (symmetricWeight_invariant n hm hs) w
    rw [hw,ha] at he
    exact he
  · intro h
    have hu : sectorRealization n u ∈ A.domain := by
      apply (MathPhys.L2.subspaceMultiplier_domain _ _).mpr
      exact (Lp.memLp (sectorEmbedding n v)).ae_eq h.symm
    apply A.mem_graph_iff.mpr
    refine ⟨⟨sectorRealization n u,hu⟩,rfl,?_⟩
    apply Subtype.ext
    apply Lp.ext
    exact (MathPhys.L2.subspaceMultiplier_ae (symmetricWeight_invariant n hm hs) _).symm.trans h

end Fock
