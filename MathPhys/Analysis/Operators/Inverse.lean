module

public import MathPhys.Analysis.Operators.Adjoint
public import MathPhys.Analysis.Operators.Shift
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Unbounded inverses of bounded operators

An injective bounded linear map has an inverse on its range, which need
not be the whole Hilbert space. We construct that partially defined operator
and prove its exact graph and closedness. If the bounded map is self-adjoint,
its inverse has dense domain and is self-adjoint; positivity is preserved.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Topology

namespace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The inverse of an injective bounded operator, on its actual range. -/
def inverseOperator (R : H →L[ℂ] H) (hR : Function.Injective R) : H →ₗ.[ℂ] H where
  domain := R.range
  toFun := (LinearEquiv.ofInjective R.toLinearMap hR).symm.toLinearMap

lemma inverseOperator_domain (R : H →L[ℂ] H) (hR : Function.Injective R) :
    (inverseOperator R hR).domain = R.range := rfl

lemma inverseOperator_right (R : H →L[ℂ] H) (hR : Function.Injective R)
    (u : (inverseOperator R hR).domain) : R (inverseOperator R hR u) = (u : H) :=
  LinearEquiv.ofInjective_symm_apply R.toLinearMap (h := hR) u

lemma inverseOperator_left (R : H →L[ℂ] H) (hR : Function.Injective R) (f : H) :
    inverseOperator R hR ⟨R f, LinearMap.mem_range_self R.toLinearMap f⟩ = f :=
  (LinearEquiv.ofInjective R.toLinearMap hR).symm_apply_apply f

lemma inverseOperator_apply_eq (R : H →L[ℂ] H) (hR : Function.Injective R)
    (u : (inverseOperator R hR).domain) (f : H) (hf : R f = (u : H)) :
    inverseOperator R hR u = f :=
  hR ((inverseOperator_right R hR u).trans hf.symm)

lemma inverseOperator_graph_iff (R : H →L[ℂ] H) (hR : Function.Injective R) (p : H × H) :
    p ∈ (inverseOperator R hR).graph ↔ R p.2 = p.1 := by
  constructor
  · intro hp
    obtain ⟨u, hu, hSu⟩ := (inverseOperator R hR).mem_graph_iff.mp hp
    rw [← hSu, inverseOperator_right, hu]
  · intro hp
    let u : (inverseOperator R hR).domain := ⟨p.1, ⟨p.2, hp⟩⟩
    exact (inverseOperator R hR).mem_graph_iff.mpr
      ⟨u, rfl, inverseOperator_apply_eq R hR u p.2 hp⟩

/-- The inverse has a closed graph even when its domain is not closed. -/
lemma inverseOperator_isClosed (R : H →L[ℂ] H) (hR : Function.Injective R) :
    (inverseOperator R hR).IsClosed := by
  have he : ((inverseOperator R hR).graph : Set (H × H)) = {p | R p.2 = p.1} :=
    Set.ext (inverseOperator_graph_iff R hR)
  change IsClosed ((inverseOperator R hR).graph : Set (H × H))
  rw [he]
  exact isClosed_eq (R.continuous.comp continuous_snd) continuous_fst

/-- The range and inverse action uniquely characterize the operator. -/
lemma inverseOperator_unique (R : H →L[ℂ] H) (hR : Function.Injective R)
    (S : H →ₗ.[ℂ] H) (hdom : S.domain = R.range)
    (hleft : ∀ f, ∃ hf : R f ∈ S.domain, S ⟨R f, hf⟩ = f) : S = inverseOperator R hR := by
  apply LinearPMap.dExt hdom
  intro x y hxy
  obtain ⟨f, hf⟩ := y.property
  obtain ⟨hmem, hval⟩ := hleft f
  have he : (⟨R f, hmem⟩ : S.domain) = x := Subtype.ext (hf.trans hxy.symm)
  rw [he] at hval
  exact hval.trans (inverseOperator_apply_eq R hR y f hf).symm

lemma inverseOperator_existsUnique (R : H →L[ℂ] H) (hR : Function.Injective R) :
    ∃! S : H →ₗ.[ℂ] H, S.domain = R.range ∧
      ∀ f, ∃ hf : R f ∈ S.domain, S ⟨R f, hf⟩ = f := by
  refine ⟨inverseOperator R hR, ⟨rfl, fun f => ?_⟩, ?_⟩
  · exact ⟨LinearMap.mem_range_self R.toLinearMap f, inverseOperator_left R hR f⟩
  · intro S hS
    exact inverseOperator_unique R hR S hS.1 hS.2


variable [CompleteSpace H]

/-- Injectivity and self-adjointness of the bounded map imply density of its range. -/
lemma inverseOperator_dense (R : H →L[ℂ] H) (hR : Function.Injective R) (hs : R.adjoint = R) :
    Dense ((inverseOperator R hR).domain : Set H) := by
  change Dense (R.range : Set H)
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply R.range.topologicalClosure_eq_top_iff.mpr
  rw [R.orthogonal_range, hs]
  exact LinearMap.ker_eq_bot.mpr hR

lemma inverseOperator_symmetric (R : H →L[ℂ] H) (hR : Function.Injective R) (hs : R.adjoint = R) :
    (inverseOperator R hR).IsFormalAdjoint (inverseOperator R hR) := by
  intro u v
  have he := R.adjoint_inner_right (inverseOperator R hR u) (inverseOperator R hR v)
  rw [hs, inverseOperator_right, inverseOperator_right] at he
  exact he

lemma inverseOperator_adjoint_witness (R : H →L[ℂ] H) (hR : Function.Injective R)
    (hs : R.adjoint = R) (y : (inverseOperator R hR).adjoint.domain) :
    R ((inverseOperator R hR).adjoint y) = (y : H) := by
  apply ext_inner_left ℂ
  intro f
  have hp := LinearPMap.adjoint_pairing (inverseOperator R hR) (inverseOperator_dense R hR hs)
    ⟨R f, LinearMap.mem_range_self R.toLinearMap f⟩ y
  rw [inverseOperator_left] at hp
  have he := R.adjoint_inner_right f ((inverseOperator R hR).adjoint y)
  rw [hs] at he
  exact he.trans hp.symm

/-- The inverse of an injective bounded self-adjoint map is self-adjoint. -/
lemma inverseOperator_isSelfAdjoint (R : H →L[ℂ] H) (hR : Function.Injective R)
    (hs : R.adjoint = R) : IsSelfAdjoint (inverseOperator R hR) := by
  apply LinearPMap.isSelfAdjoint_def.mpr
  apply le_antisymm
  · apply LinearPMap.le_of_le_graph
    intro p hp
    obtain ⟨y, hy⟩ := (inverseOperator R hR).adjoint.mem_graph_iff'.mp hp
    rw [← hy, inverseOperator_graph_iff]
    exact inverseOperator_adjoint_witness R hR hs y
  · exact LinearPMap.IsFormalAdjoint.le_adjoint (inverseOperator_dense R hR hs)
      (inverseOperator_symmetric R hR hs)

/-- Nonnegativity passes from an injective bounded map to its inverse. -/
lemma inverseOperator_nonneg (R : H →L[ℂ] H) (hR : Function.Injective R) (hs : R.adjoint = R)
    (hp : ∀ f, 0 ≤ (⟪f, R f⟫_ℂ).re) (u : (inverseOperator R hR).domain) :
    0 ≤ (⟪(u : H), inverseOperator R hR u⟫_ℂ).re := by
  have he := R.adjoint_inner_right (inverseOperator R hR u) (inverseOperator R hR u)
  rw [hs, inverseOperator_right] at he
  rw [← he]
  simpa only [inverseOperator_right] using hp (inverseOperator R hR u)

end ContinuousLinearMap
