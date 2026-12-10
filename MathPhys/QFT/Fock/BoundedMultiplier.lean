module

public import MathPhys.QFT.Fock.RealMultiplier
public import MathPhys.Analysis.Operators.DiagonalMap
public import MathPhys.QFT.Fock.NumberPower

/-!
# Uniformly bounded Fock multipliers

A uniformly bounded symmetric coefficient acts continuously on the
whole Fock space. Its almost-everywhere formula determines the action
in each sector. Such multipliers commute with all maximal real sector
multipliers and preserve their exact graphs.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace Fock

variable (a : ∀ n, Configuration n → ℂ) (ha : ∀ n, Measurable (a n))
  (hs : ∀ n (τ : Equiv.Perm (Fin n)) k, a n (fun i => k (τ i)) = a n k)
  {C : ℝ} (hC : 0 ≤ C) (hb : ∀ n k, ‖a n k‖ ≤ C)

/-- The bounded direct sum of the actual sector multiplication maps. -/
def boundedMultiplier : Space →L[ℂ] Space :=
  lp.diagonalMap (fun n => sectorMultiplier n (a n) (ha n) (hs n) (hb n)) hC
    (fun n => sectorMultiplier_opNorm_le n _ _ _ hC (hb n))

@[simp] theorem boundedMultiplier_apply (u : Space) (n : ℕ) :
    boundedMultiplier a ha hs hC hb u n = sectorMultiplier n (a n) (ha n) (hs n) (hb n) (u n) := rfl

theorem boundedMultiplier_ae (u : Space) (n : ℕ) :
    (fun k => a n k • sectorEmbedding n (u n) k) =ᵐ[sectorMeasure n]
      sectorEmbedding n (boundedMultiplier a ha hs hC hb u n) :=
  sectorMultiplier_ae n _ _ _ _ _

theorem boundedMultiplier_norm_le (u : Space) :
    ‖boundedMultiplier a ha hs hC hb u‖ ≤ C * ‖u‖ :=
  lp.diagonalMap_norm_le _ hC _ u

theorem boundedMultiplier_opNorm_le : ‖boundedMultiplier a ha hs hC hb‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC (boundedMultiplier_norm_le a ha hs hC hb)

/-- Scalar multiplication commutes with the full maximal graph, not just a finite core. -/
theorem boundedMultiplier_realMultiplier_graph
    (m : ∀ n, Configuration n → ℝ) (hm : ∀ n, Measurable (m n))
    (hms : ∀ n (τ : Equiv.Perm (Fin n)) k, m n (fun i => k (τ i)) = m n k)
    {u v : Space} (hu : (u,v) ∈ (realMultiplier m hm hms).graph) :
    (boundedMultiplier a ha hs hC hb u, boundedMultiplier a ha hs hC hb v) ∈
      (realMultiplier m hm hms).graph := by
  rw [realMultiplier_graph_iff] at hu ⊢
  intro n
  filter_upwards [hu n, boundedMultiplier_ae a ha hs hC hb u n,
    boundedMultiplier_ae a ha hs hC hb v n] with k hm hu hv
  rw [← hu,smul_comm,hm,hv]

/-- Number-power graphs commute with every bounded sector multiplier. -/
theorem boundedMultiplier_numberPower_graph (r : ℝ)
    {u v : Space} (hu : (u,v) ∈ (numberPower r).graph) :
    (boundedMultiplier a ha hs hC hb u, boundedMultiplier a ha hs hC hb v) ∈
      (numberPower r).graph := by
  rw [numberPower,lp.diagonal_graph_iff] at hu ⊢
  intro n
  rw [boundedMultiplier_apply,boundedMultiplier_apply,hu n,map_smul]

/-- Shifted number-power graphs commute with every bounded sector multiplier. -/
theorem boundedMultiplier_shiftedNumberPower_graph (r : ℝ)
    {u v : Space} (hu : (u,v) ∈ (shiftedNumberPower r).graph) :
    (boundedMultiplier a ha hs hC hb u, boundedMultiplier a ha hs hC hb v) ∈
      (shiftedNumberPower r).graph := by
  rw [shiftedNumberPower,lp.diagonal_graph_iff] at hu ⊢
  intro n
  rw [boundedMultiplier_apply,boundedMultiplier_apply,hu n,map_smul]

end Fock
