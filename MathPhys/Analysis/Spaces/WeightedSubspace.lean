module

public import MathPhys.Analysis.Spaces.WeightedL2
public import MathPhys.Analysis.Operators.MultiplierSubspace

/-!
# Reciprocal weights on invariant subspaces

On a closed subspace invariant under bounded functions of `w ≥ 1`,
multiplication by `w⁻¹` is an injective contraction with dense range.
Its range is exactly the maximal restricted multiplication domain of `w`.
The original Hilbert norm on the coordinate space therefore gives the
complete weighted norm on that domain.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace MathPhys.L2.MultiplierInvariant

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {μ : Measure X} {w : X → ℝ}
  {S : ClosedSubmodule ℂ (Lp H 2 μ)} {hw : Measurable w}
  (h : L2.MultiplierInvariant S hw) (hw1 : ∀ x, 1 ≤ w x)

include h in
theorem reciprocal_mem (u : S) :
    WeightedL2.embedding hw hw1 (u : Lp H 2 μ) ∈ S := by
  let a : ℝ → ℂ := fun t => (((max 1 t)⁻¹ : ℝ) : ℂ)
  have ha : Measurable a :=
    Complex.continuous_ofReal.measurable.comp ((measurable_const.max measurable_id).inv)
  have hC : ∀ t, ‖a t‖ ≤ 1 := by
    intro t
    have ht : 1 ≤ max 1 t := le_max_left _ _
    rw [show a t = (((max 1 t)⁻¹ : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans ht))]
    exact inv_le_one_of_one_le₀ ht
  have he : WeightedL2.embedding hw hw1 (u : Lp H 2 μ) =
      boundedMultiplier (a ∘ w) (ha.comp hw)
        (Eventually.of_forall (fun x => hC (w x))) (u : Lp H 2 μ) := by
    apply Lp.ext
    filter_upwards [WeightedL2.embedding_ae hw hw1 (u : Lp H 2 μ),
      boundedMultiplier_ae (a ∘ w) (ha.comp hw)
        (Eventually.of_forall (fun x => hC (w x))) (u : Lp H 2 μ)] with x he hb
    rw [← he, ← hb]
    simp [a, max_eq_right (hw1 x), WeightedL2.coordinates]
    rfl
  rw [he]
  exact h a ha hC u

/-- Multiplication by the reciprocal weight within the invariant subspace. -/
def reciprocal : S →L[ℂ] S :=
  ((WeightedL2.embedding hw hw1).comp S.toSubmodule.subtypeL).codRestrict
    S.toSubmodule (h.reciprocal_mem hw1)

theorem reciprocal_ae (u : S) :
    (fun x => (((w x)⁻¹ : ℝ) : ℂ) • (u : Lp H 2 μ) x) =ᵐ[μ]
      ((h.reciprocal hw1 u : S) : Lp H 2 μ) :=
  WeightedL2.embedding_ae hw hw1 (u : Lp H 2 μ)

theorem weighted_reciprocal_ae (u : S) :
    (fun x => (w x : ℂ) • ((h.reciprocal hw1 u : S) : Lp H 2 μ) x) =ᵐ[μ]
      (u : Lp H 2 μ) :=
  WeightedL2.product_embedding_ae hw hw1 (u : Lp H 2 μ)

theorem reciprocal_norm_le (u : S) : ‖h.reciprocal hw1 u‖ ≤ ‖u‖ :=
  WeightedL2.embedding_norm_le hw hw1 (u : Lp H 2 μ)

theorem reciprocal_opNorm_le : ‖h.reciprocal hw1‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by
    intro u
    simpa only [one_mul] using h.reciprocal_norm_le hw1 u)

theorem reciprocal_injective : Function.Injective (h.reciprocal hw1) := by
  intro u v huv
  apply Subtype.ext
  apply WeightedL2.embedding_injective hw hw1
  exact congrArg (fun z : S => (z : Lp H 2 μ)) huv

theorem reciprocal_mem_domain (u : S) : h.reciprocal hw1 u ∈ subspaceDomain S w :=
  WeightedL2.embedding_mem_domain hw hw1 (u : Lp H 2 μ)

theorem multiplier_reciprocal (u : S) :
    subspaceMultiplier h ⟨h.reciprocal hw1 u, h.reciprocal_mem_domain hw1 u⟩ = u := by
  apply Subtype.ext
  apply Lp.ext
  exact (subspaceMultiplier_ae h _).symm.trans (h.weighted_reciprocal_ae hw1 u)

theorem reciprocal_multiplier (u : (subspaceMultiplier h).domain) :
    h.reciprocal hw1 (subspaceMultiplier h u) = (u : S) := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [h.reciprocal_ae hw1 (subspaceMultiplier h u),
    subspaceMultiplier_ae h u] with x hr hm
  rw [← hr, ← hm, smul_smul]
  have hn : w x ≠ 0 := ne_of_gt (zero_lt_one.trans_le (hw1 x))
  simp [hn]

/-- No vectors beyond the actual maximal product domain occur in the range. -/
theorem reciprocal_range : Set.range (h.reciprocal hw1) = (subspaceDomain S w : Set S) := by
  ext u
  constructor
  · rintro ⟨v, rfl⟩
    exact h.reciprocal_mem_domain hw1 v
  · intro hu
    exact ⟨subspaceMultiplier h ⟨u, hu⟩, h.reciprocal_multiplier hw1 ⟨u, hu⟩⟩

theorem reciprocal_dense : DenseRange (h.reciprocal hw1) := by
  change Dense (Set.range (h.reciprocal hw1))
  rw [h.reciprocal_range hw1]
  exact subspaceMultiplier_dense h

end MathPhys.L2.MultiplierInvariant
