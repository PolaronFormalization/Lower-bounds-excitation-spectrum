module

public import MathPhys.Analysis.Operators.SelfAdjoint
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Energy norm on a nonnegative operator domain

The domain of a nonnegative self-adjoint operator is equipped with
`⟪u,v⟫ + ⟪u,A v⟫`. Its inclusion into the ambient Hilbert space is a
contraction. Completing this norm will construct the canonical form domain.
-/

@[expose] public section

noncomputable section

open scoped Topology InnerProductSpace

namespace MathPhys

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A self-adjoint operator with nonnegative quadratic expectation. -/
structure NonnegativeOperator (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  operator : H →ₗ.[ℂ] H
  isSelfAdjoint : IsSelfAdjoint operator
  nonnegative : ∀ u : operator.domain, 0 ≤ (⟪(u : H),operator u⟫_ℂ).re

namespace NonnegativeOperator

variable (d : NonnegativeOperator H)

def Domain : Type _ := d.operator.domain
instance domainAddCommGroup : AddCommGroup (Domain d) :=
  inferInstanceAs (AddCommGroup d.operator.domain)
instance domainModule : Module ℂ (Domain d) :=
  inferInstanceAs (Module ℂ d.operator.domain)

theorem symmetric : d.operator.IsFormalAdjoint d.operator := by
  simpa only [LinearPMap.isSelfAdjoint_def.mp d.isSelfAdjoint] using (LinearPMap.adjoint_isFormalAdjoint d.isSelfAdjoint.dense_domain)

def coordinates : Domain d ≃ₗ[ℂ] d.operator.domain := LinearEquiv.refl ℂ _
def inclusion : Domain d →ₗ[ℂ] H :=
  d.operator.domain.subtype.comp (coordinates d).toLinearMap

set_option backward.isDefEq.respectTransparency.types false in
@[instance_reducible]
def domainCore : InnerProductSpace.Core ℂ (Domain d) where
  inner u v := ⟪inclusion d u,inclusion d v⟫_ℂ +
    ⟪inclusion d u,d.operator (coordinates d v)⟫_ℂ
  conj_inner_symm u v := by
    simp only [map_add,inner_conj_symm]
    exact congrArg (fun z : ℂ => ⟪inclusion d u,inclusion d v⟫_ℂ+z)
      (symmetric d (coordinates d u) (coordinates d v))
  re_inner_nonneg u := by
    change 0 ≤ (⟪inclusion d u,inclusion d u⟫_ℂ +
      ⟪inclusion d u,d.operator (coordinates d u)⟫_ℂ).re
    have hi : (⟪inclusion d u,inclusion d u⟫_ℂ).re =
        ‖inclusion d u‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    rw [Complex.add_re,hi]
    exact add_nonneg (sq_nonneg _) (d.nonnegative _)
  add_left u v w := by simp only [map_add,inner_add_left];ring
  smul_left u v r := by simp only [map_smul,inner_smul_left];ring
  definite u hu := by
    have hp := d.nonnegative (coordinates d u)
    change ⟪inclusion d u,inclusion d u⟫_ℂ +
      ⟪inclusion d u,d.operator (coordinates d u)⟫_ℂ = 0 at hu
    have he := congrArg Complex.re hu
    have hi : (⟪inclusion d u,inclusion d u⟫_ℂ).re =
        ‖inclusion d u‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
    rw [Complex.add_re,hi,Complex.zero_re] at he
    change 0 ≤ (⟪inclusion d u,d.operator (coordinates d u)⟫_ℂ).re at hp
    have hn : ‖inclusion d u‖ = 0 := by nlinarith [sq_nonneg ‖inclusion d u‖]
    apply (coordinates d).injective
    apply Subtype.ext
    exact norm_eq_zero.mp hn

instance domainNorm : NormedAddCommGroup (Domain d) := by
  letI : InnerProductSpace.Core ℂ (Domain d) := domainCore d
  exact InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
instance domainInner : InnerProductSpace ℂ (Domain d) := by
  letI : InnerProductSpace.Core ℂ (Domain d) := domainCore d
  exact InnerProductSpace.ofCore (domainCore d).toCore

theorem domain_inner (u v : Domain d) : ⟪u,v⟫_ℂ =
    ⟪inclusion d u,inclusion d v⟫_ℂ +
    ⟪inclusion d u,d.operator (coordinates d v)⟫_ℂ := rfl

theorem domain_norm_sq (u : Domain d) : ‖u‖^2 =
    ‖inclusion d u‖^2 +
      (⟪inclusion d u,d.operator (coordinates d u)⟫_ℂ).re := by
  have h := norm_sq_eq_re_inner (𝕜 := ℂ) u
  change ‖u‖^2 = (⟪u,u⟫_ℂ).re at h
  have hi : (⟪inclusion d u,inclusion d u⟫_ℂ).re =
      ‖inclusion d u‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  rw [domain_inner,Complex.add_re,hi] at h
  exact h

theorem domain_norm_le (u : Domain d) :
    ‖inclusion d u‖ ≤ ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [domain_norm_sq]
  exact le_add_of_nonneg_right (d.nonnegative _)

def domainEmbedding : Domain d →L[ℂ] H :=
  (inclusion d).mkContinuous 1
    (fun u => by simpa only [one_mul] using domain_norm_le d u)


end NonnegativeOperator
end MathPhys
