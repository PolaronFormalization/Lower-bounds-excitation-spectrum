module

public import MathPhys.Analysis.Operators.Adjoint
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module

/-!
# Scalar shifts of unbounded operators

The operator `A.shift z` is `A - z` on exactly the domain of `A`.
Its graph and adjoint are obtained by translating the second graph coordinate.
In particular, real shifts preserve self-adjointness, with no change of domain.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Subtraction of a scalar on the original operator domain. -/
def shift (A : H →ₗ.[ℂ] H) (z : ℂ) : H →ₗ.[ℂ] H where
  domain := A.domain
  toFun := A.toFun - z • A.domain.subtype

@[simp] theorem shift_domain (A : H →ₗ.[ℂ] H) (z : ℂ) :
    (A.shift z).domain = A.domain := rfl

@[simp] theorem shift_apply (A : H →ₗ.[ℂ] H) (z : ℂ) (u : A.domain) :
    A.shift z u = A u - z • (u : H) := rfl

/-- A shifted graph is the inverse image of the original graph. -/
theorem shift_graph_iff (A : H →ₗ.[ℂ] H) (z : ℂ) (p : H × H) :
    p ∈ (A.shift z).graph ↔ (p.1, p.2 + z • p.1) ∈ A.graph := by
  constructor
  · intro hp
    obtain ⟨u, hu, hval⟩ := (A.shift z).mem_graph_iff.mp hp
    refine A.mem_graph_iff.mpr ⟨u, hu, ?_⟩
    change A u - z • (u : H) = p.2 at hval
    change A u = p.2 + z • p.1
    rw [← hu]
    exact sub_eq_iff_eq_add.mp hval
  · intro hp
    obtain ⟨u, hu, hval⟩ := A.mem_graph_iff.mp hp
    refine (A.shift z).mem_graph_iff.mpr ⟨u, hu, ?_⟩
    change A u - z • (u : H) = p.2
    change (u : H) = p.1 at hu
    change A u = p.2 + z • p.1 at hval
    rw [hval, hu]
    module

/-- Scalar shifts preserve closedness. -/
theorem shift_isClosed (A : H →ₗ.[ℂ] H) (hA : A.IsClosed) (z : ℂ) :
    (A.shift z).IsClosed := by
  have he : ((A.shift z).graph : Set (H × H)) =
      (fun p : H × H => (p.1, p.2 + z • p.1)) ⁻¹' (A.graph : Set (H × H)) :=
    Set.ext (A.shift_graph_iff z)
  change _root_.IsClosed ((A.shift z).graph : Set (H × H))
  rw [he]
  exact hA.preimage (continuous_fst.prodMk
    (continuous_snd.add (continuous_fst.const_smul z)))

/-- Shifting back recovers the original operator, including its domain. -/
@[simp] theorem shift_neg (A : H →ₗ.[ℂ] H) (z : ℂ) :
    (A.shift z).shift (-z) = A := by
  apply LinearPMap.ext (f := (A.shift z).shift (-z)) (g := A) rfl
  intro x h₁ h₂
  change (A ⟨x, h₁⟩ - z • x) - (-z) • x = A ⟨x, h₂⟩
  module

/-- Moving a scalar shift across the Hilbert pairing conjugates its parameter. -/
theorem shift_pairing_iff (A : H →ₗ.[ℂ] H) (z : ℂ) (y v : H) :
    (∀ u : A.domain, ⟪A.shift z u, y⟫_ℂ = ⟪(u : H), v⟫_ℂ) ↔
    (∀ u : A.domain, ⟪A u, y⟫_ℂ = ⟪(u : H), v + (starRingEnd ℂ) z • y⟫_ℂ) := by
  simp only [shift_apply, inner_sub_left, inner_smul_left, inner_add_right, inner_smul_right]
  constructor
  · intro h u
    have hu := h u
    linear_combination hu
  · intro h u
    have hu := h u
    linear_combination hu

variable [CompleteSpace H]

/-- The adjoint of `A - z` is `A† - conj(z)`, on the full adjoint domain. -/
theorem shift_adjoint (A : H →ₗ.[ℂ] H) (hA : Dense (A.domain : Set H)) (z : ℂ) :
    (A.shift z).adjoint = A.adjoint.shift ((starRingEnd ℂ) z) := by
  apply LinearPMap.eq_of_eq_graph
  apply Submodule.ext
  intro p
  rw [adjoint_graph_iff (A.shift z) hA, shift_graph_iff, adjoint_graph_iff A hA]
  exact A.shift_pairing_iff z p.1 p.2

/-- Subtracting a real scalar preserves self-adjointness. -/
theorem shift_isSelfAdjoint (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (c : ℝ) :
    IsSelfAdjoint (A.shift (c : ℂ)) := by
  rw [isSelfAdjoint_def, shift_adjoint A hA.dense_domain,
    Complex.conj_ofReal, isSelfAdjoint_def.mp hA]

end LinearPMap
