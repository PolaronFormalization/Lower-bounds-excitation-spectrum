module

public import MathPhys.QFT.Fock.NumberGraph

/-!
# Number and field energy pairings

On the maximal number domain, the quadratic pairing with `N` is the
squared `N¹ᐟ²` norm. The real diagonal field pairing is twice its
annihilation pairing. Both identities are proved from the actual sector
operators and their adjoint relation.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Fock

theorem numberRoot_pairing (u : number.domain) (v : NumberRoot) (hv : (v : Space) = u) :
    ‖numberPower (1 / 2) v‖ ^ 2 = (⟪(u : Space), number u⟫_ℂ).re := by
  rw [numberRoot_norm_sq, lp.inner_eq_tsum,
    Complex.re_tsum (lp.summable_inner (𝕜 := ℂ) (u : Space) (number u))]
  apply tsum_congr
  intro n
  rw [hv, number_apply, inner_smul_right]
  change (n : ℝ) * ‖(u : Space) n‖ ^ 2 = (((n : ℝ) : ℂ) * ⟪(u : Space) n, (u : Space) n⟫_ℂ).re
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact congrArg (fun t : ℝ => (n : ℝ) * t)
    (show ‖(u : Space) n‖ ^ 2 = (⟪(u : Space) n, (u : Space) n⟫_ℂ).re from
      norm_sq_eq_re_inner (𝕜 := ℂ) _)

theorem field_energy (f : OneParticleSpace) (u : NumberRoot) :
    (⟪(u : Space), field f u⟫_ℂ).re = 2 * (⟪(u : Space), annihilationOnRoot f u⟫_ℂ).re := by
  have hp := congrArg Complex.re (creationOnRoot_pairing f u u)
  have hc : (⟪(u : Space), creationOnRoot f u⟫_ℂ).re =
      (⟪(u : Space), annihilationOnRoot f u⟫_ℂ).re :=
    (inner_re_symm (𝕜 := ℂ) (u : Space) (creationOnRoot f u)).trans hp
  rw [field_apply, inner_add_right, Complex.add_re, hc]
  ring

end Fock
