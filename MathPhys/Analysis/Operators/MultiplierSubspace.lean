module

public import MathPhys.Analysis.Operators.MultiplierSelfAdjoint
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule

/-!
# Real multipliers on invariant closed subspaces

A closed subspace invariant under bounded Borel functions of a real
coefficient carries the maximal restricted multiplication operator.
Its domain is the ambient product domain intersected with the subspace.
Bounded coefficient cutoffs prove that the product stays in the subspace
and that this domain is dense. The restricted operator is self-adjoint.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology InnerProductSpace

namespace MathPhys.L2

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {μ : Measure X} {m : X → ℝ}

/-- Invariance under every bounded Borel function of the coefficient. -/
def MultiplierInvariant (S : ClosedSubmodule ℂ (Lp H 2 μ)) (hm : Measurable m) : Prop :=
  ∀ (a : ℝ → ℂ) (ha : Measurable a) {C : ℝ} (hC : ∀ t, ‖a t‖ ≤ C) (u : S),
    boundedMultiplier (a ∘ m) (ha.comp hm)
      (Eventually.of_forall (fun x => hC (m x))) (u : Lp H 2 μ) ∈ S

namespace MultiplierInvariant

variable {S : ClosedSubmodule ℂ (Lp H 2 μ)} {hm : Measurable m}
  (h : MultiplierInvariant S hm)

include h

theorem cutoff_mem (n : ℕ) (u : S) : realCutoff hm n (u : Lp H 2 μ) ∈ S := by
  let a : ℝ → ℂ := {t | |t| ≤ (n : ℝ)}.indicator (fun _ => 1)
  have ha : Measurable a :=
    measurable_const.indicator (measurableSet_le continuous_abs.measurable measurable_const)
  have hC : ∀ t, ‖a t‖ ≤ 1 := by
    intro t
    by_cases ht : |t| ≤ (n : ℝ) <;> simp [a, ht]
  have hs := h a ha hC u
  have he : realCutoff hm n (u : Lp H 2 μ) =
      boundedMultiplier (a ∘ m) (ha.comp hm)
        (Eventually.of_forall (fun x => hC (m x))) (u : Lp H 2 μ) := by
    unfold realCutoff cutoff
    apply boundedMultiplier_congr
    exact Eventually.of_forall (fun x => rfl)
  rw [he]
  exact hs

theorem truncated_mem (n : ℕ) (u : S) : truncatedReal hm n (u : Lp H 2 μ) ∈ S := by
  let a : ℝ → ℂ := {t | |t| ≤ (n : ℝ)}.indicator (fun t => (t : ℂ))
  have ha : Measurable a := Complex.continuous_ofReal.measurable.indicator
    (measurableSet_le continuous_abs.measurable measurable_const)
  have hC : ∀ t, ‖a t‖ ≤ (n : ℝ) := by
    intro t
    by_cases ht : |t| ≤ (n : ℝ)
    · simp [a, ht, Complex.norm_real, Real.norm_eq_abs]
    · simp [a, ht]
  have hs := h a ha hC u
  have he : truncatedReal hm n (u : Lp H 2 μ) =
      boundedMultiplier (a ∘ m) (ha.comp hm)
        (Eventually.of_forall (fun x => hC (m x))) (u : Lp H 2 μ) := by
    apply boundedMultiplier_congr
    exact Eventually.of_forall (fun x => rfl)
  rw [he]
  exact hs

theorem resolvent_mem (z : ℂ) (hz : z.im ≠ 0) (u : S) :
    realResolvent hm z hz (u : Lp H 2 μ) ∈ S := by
  let a : ℝ → ℂ := fun t => ((t : ℂ) - z)⁻¹
  have ha : Measurable a :=
    (Complex.continuous_ofReal.measurable.sub measurable_const).inv
  have hC : ∀ t, ‖a t‖ ≤ |z.im|⁻¹ := fun t => resolvent_coeff_bound t z hz
  exact h a ha hC u

/-- The unbounded product stays in the subspace on its full ambient domain. -/
theorem product_mem (u : (realMultiplier (H := H) m μ).domain)
    (hu : (u : Lp H 2 μ) ∈ S) : realMultiplier m μ u ∈ S := by
  have hs (n : ℕ) : realCutoff hm n (realMultiplier m μ u) ∈ S := by
    rw [realCutoff_action]
    exact h.truncated_mem n ⟨u, hu⟩
  exact S.isClosed.mem_of_tendsto (realCutoff_tendsto hm (realMultiplier m μ u))
    (Eventually.of_forall hs)

end MultiplierInvariant

/-- The exact domain of multiplication within the invariant subspace. -/
def subspaceDomain (S : ClosedSubmodule ℂ (Lp H 2 μ)) (m : X → ℝ) : Submodule ℂ S :=
  (realMultiplier (H := H) m μ).domain.comap S.toSubmodule.subtype

def subspaceInput (S : ClosedSubmodule ℂ (Lp H 2 μ)) (m : X → ℝ) :
    subspaceDomain S m →ₗ[ℂ] (realMultiplier (H := H) m μ).domain where
  toFun u := ⟨(u : S), u.property⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- Maximal real multiplication on the invariant closed subspace. -/
def subspaceMultiplier {S : ClosedSubmodule ℂ (Lp H 2 μ)} {hm : Measurable m}
    (h : MultiplierInvariant S hm) : S →ₗ.[ℂ] S where
  domain := subspaceDomain S m
  toFun := ((realMultiplier (H := H) m μ).toFun.comp (subspaceInput S m)).codRestrict
    S.toSubmodule (fun u => h.product_mem (subspaceInput S m u) (u : S).property)

theorem subspaceMultiplier_domain {S : ClosedSubmodule ℂ (Lp H 2 μ)} {hm : Measurable m}
    (h : MultiplierInvariant S hm) (u : S) :
    u ∈ (subspaceMultiplier h).domain ↔ MemLp (fun x => (m x : ℂ) • (u : Lp H 2 μ) x) 2 μ :=
  realMultiplier_domain m _

theorem subspaceMultiplier_ae {S : ClosedSubmodule ℂ (Lp H 2 μ)} {hm : Measurable m}
    (h : MultiplierInvariant S hm) (u : (subspaceMultiplier h).domain) :
    (fun x => (m x : ℂ) • ((u : S) : Lp H 2 μ) x) =ᵐ[μ]
      ((subspaceMultiplier h u : S) : Lp H 2 μ) :=
  realMultiplier_ae m (subspaceInput S m u)

theorem subspaceMultiplier_symmetric {S : ClosedSubmodule ℂ (Lp H 2 μ)} {hm : Measurable m}
    (h : MultiplierInvariant S hm) :
    (subspaceMultiplier h).IsFormalAdjoint (subspaceMultiplier h) := by
  intro u v
  exact realMultiplier_symmetric m (subspaceInput S m u) (subspaceInput S m v)

theorem subspaceMultiplier_dense {S : ClosedSubmodule ℂ (Lp H 2 μ)} {hm : Measurable m}
    (h : MultiplierInvariant S hm) : Dense ((subspaceMultiplier h).domain : Set S) := by
  intro u
  let v : ℕ → S := fun n => ⟨realCutoff hm n (u : Lp H 2 μ), h.cutoff_mem n u⟩
  have ht : Tendsto v atTop (𝓝 u) :=
    tendsto_subtype_rng.mpr (realCutoff_tendsto hm (u : Lp H 2 μ))
  apply mem_closure_of_tendsto ht
  exact Eventually.of_forall (fun n => realCutoff_mem_domain hm n (u : Lp H 2 μ))

theorem subspaceMultiplier_shift_surjective {S : ClosedSubmodule ℂ (Lp H 2 μ)}
    {hm : Measurable m} (h : MultiplierInvariant S hm) (z : ℂ) (hz : z.im ≠ 0) :
    Function.Surjective ((subspaceMultiplier h).shift z) := by
  intro f
  let u : (subspaceMultiplier h).domain :=
    ⟨⟨realResolvent hm z hz (f : Lp H 2 μ), h.resolvent_mem z hz f⟩,
      realResolvent_mem_domain hm z hz (f : Lp H 2 μ)⟩
  refine ⟨u, ?_⟩
  apply Subtype.ext
  exact realResolvent_shift_right hm z hz (f : Lp H 2 μ)

/-- The restriction is self-adjoint on its exact maximal product domain. -/
theorem subspaceMultiplier_isSelfAdjoint [CompleteSpace H]
    {S : ClosedSubmodule ℂ (Lp H 2 μ)} {hm : Measurable m} (h : MultiplierInvariant S hm) :
    IsSelfAdjoint (subspaceMultiplier h) := by
  apply LinearPMap.isSelfAdjoint_of_imaginary_ranges (subspaceMultiplier h)
    (subspaceMultiplier_dense h) (subspaceMultiplier_symmetric h) (t := 1) (by norm_num)
  · exact subspaceMultiplier_shift_surjective h _ (by simp)
  · exact subspaceMultiplier_shift_surjective h _ (by simp)

end MathPhys.L2
