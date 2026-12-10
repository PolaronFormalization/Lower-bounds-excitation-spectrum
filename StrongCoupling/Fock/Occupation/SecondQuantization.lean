module

public import StrongCoupling.Fock.Occupation.Basis
public import MathPhys.Analysis.Operators.Shift

/-!
# Second quantization in a one-particle eigenbasis

For a real diagonal one-particle operator, the energy of a configuration
is the sum of its occupied one-particle energies with multiplicity.
The maximal graph specifies the domain even when this sum is unbounded.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Fock

variable {J : Type*} (b : HilbertBasis J ℂ OneParticleSpace) (ω : J → ℝ)

def occupationWeight (m : J →₀ ℕ) : ℝ := m.sum (fun j k => ω j * k)

def occupationEnergyGraph : Submodule ℂ (Space × Space) where
  carrier := { p | ∀ m, (occupationFockHilbertBasis b).repr p.2 m =
    (occupationWeight ω m : ℂ) * (occupationFockHilbertBasis b).repr p.1 m }
  zero_mem' := by intro m; simp
  add_mem' := by
    intro p q hp hq m
    simp only [Prod.snd_add, Prod.fst_add, map_add, lp.coeFn_add, Pi.add_apply, hp m, hq m, mul_add]
  smul_mem' := by
    intro c p hp m
    simp only [Prod.smul_snd, Prod.smul_fst, map_smul, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, hp m]
    ring

/-- Spectral second quantization of the one-particle operator with eigenpairs
`(b i, ω i)`. The domain consists of vectors whose weighted coefficients
still represent a Fock vector. -/
def occupationSecondQuantization : Space →ₗ.[ℂ] Space :=
  (occupationEnergyGraph b ω).toLinearPMap

theorem occupationSecondQuantization_graph_iff (x y : Space) :
    (x, y) ∈ (occupationSecondQuantization b ω).graph ↔
      ∀ m, (occupationFockHilbertBasis b).repr y m =
        (occupationWeight ω m : ℂ) * (occupationFockHilbertBasis b).repr x m := by
  unfold occupationSecondQuantization
  rw [Submodule.toLinearPMap_graph_eq]
  · rfl
  · intro p hp hx
    apply (occupationFockHilbertBasis b).repr.injective
    apply lp.ext
    funext m
    rw [hp m, hx, map_zero]
    simp

theorem occupationSecondQuantization_shift_graph_iff (c : ℝ) (x y : Space) :
    (x, y) ∈ ((occupationSecondQuantization b ω).shift (-(c : ℂ))).graph ↔
      ∀ m, (occupationFockHilbertBasis b).repr y m =
        ((c + occupationWeight ω m : ℝ) : ℂ) * (occupationFockHilbertBasis b).repr x m := by
  rw [LinearPMap.shift_graph_iff, occupationSecondQuantization_graph_iff]
  apply forall_congr'
  intro m
  simp only [map_add, map_smul, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, neg_mul, ← sub_eq_add_neg,
    sub_eq_iff_eq_add, add_mul]
  rw [add_comm]

end Fock

end
