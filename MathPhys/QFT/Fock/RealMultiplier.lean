module

public import MathPhys.QFT.Fock.SectorOperator
public import MathPhys.Analysis.Operators.DirectSum
public import MathPhys.QFT.Fock.Basic
public import MathPhys.Analysis.Operators.Truncation

/-!
# Maximal real multiplication on Fock space

A real symmetric coefficient in every particle sector defines a
self-adjoint operator on Fock space. Its graph requires one global
square-summable output, and its domain is exactly the existence of
that output with the prescribed almost-everywhere sector products.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace Fock

variable (m : ∀ n, Configuration n → ℝ) (hm : ∀ n, Measurable (m n))
  (hs : ∀ n (τ : Equiv.Perm (Fin n)) k, m n (fun i => k (τ i)) = m n k)

/-- The maximal real sector multiplier, with the global Fock-space output condition. -/
def realMultiplier : Space →ₗ.[ℂ] Space :=
  lp.directSum (fun n => sectorOperator n (m n) (hm n) (hs n))

theorem realMultiplier_graph_iff (u v : Space) :
    (u,v) ∈ (realMultiplier m hm hs).graph ↔ ∀ n,
      (fun k => (m n k : ℂ) • sectorEmbedding n (u n) k) =ᵐ[sectorMeasure n]
        sectorEmbedding n (v n) := by
  rw [realMultiplier,lp.directSum_graph_iff]
  exact forall_congr' (fun n => sectorOperator_graph_iff n (m n) (hm n) (hs n) (u n) (v n))

theorem realMultiplier_domain_iff (u : Space) :
    u ∈ (realMultiplier m hm hs).domain ↔ ∃ v : Space, ∀ n,
      (fun k => (m n k : ℂ) • sectorEmbedding n (u n) k) =ᵐ[sectorMeasure n]
        sectorEmbedding n (v n) := by
  rw [realMultiplier,lp.directSum_domain_iff]
  exact exists_congr (fun v => forall_congr' (fun n =>
    sectorOperator_graph_iff n (m n) (hm n) (hs n) (u n) (v n)))

/-- Measurable real symmetric coefficients are self-adjoint on the maximal domain. -/
theorem realMultiplier_isSelfAdjoint : IsSelfAdjoint (realMultiplier m hm hs) :=
  lp.directSum_isSelfAdjoint _ (fun n => sectorOperator_isSelfAdjoint n (m n) (hm n) (hs n))

theorem realMultiplier_isClosed : (realMultiplier m hm hs).IsClosed :=
  (realMultiplier_isSelfAdjoint m hm hs).isClosed

theorem realMultiplier_ae (u : (realMultiplier m hm hs).domain) (n : ℕ) :
    (fun k => (m n k : ℂ) • sectorEmbedding n ((u : Space) n) k) =ᵐ[sectorMeasure n]
      sectorEmbedding n (realMultiplier m hm hs u n) :=
  (realMultiplier_graph_iff m hm hs u (realMultiplier m hm hs u)).mp
    ((realMultiplier m hm hs).mem_graph u) n

/-- Particle-number truncations commute with every maximal real sector multiplier. -/
theorem realMultiplier_truncation_graph (R : ℕ) {u v : Space}
    (hu : (u,v) ∈ (realMultiplier m hm hs).graph) :
    (lp.truncation Sector R u,lp.truncation Sector R v) ∈ (realMultiplier m hm hs).graph := by
  rw [realMultiplier_graph_iff] at hu ⊢
  intro n
  rw [lp.truncation_apply,lp.truncation_apply]
  by_cases hn : n ≤ R
  · simpa only [ite_eq_left hn] using hu n
  · simp only [ite_eq_right hn,map_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 (sectorMeasure n)] with k hk
    simp only [hk,Pi.zero_apply,smul_zero]

end Fock
