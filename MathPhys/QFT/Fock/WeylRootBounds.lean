module

public import MathPhys.QFT.Fock.WeylNumber
public import MathPhys.QFT.Fock.NumberPairing

/-!
# Square-root number bounds under Weyl displacement

The number conjugation formula gives the exact change in number energy
on `D(N)`. The ordinary annihilation estimate then yields the sharp
bound `‖N¹ᐟ²W(f)u‖≤‖N¹ᐟ²u‖+‖f‖‖u‖`. The next module extends this
bound to the entire square-root domain using its exponential core.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Fock

theorem weyl_numberRoot_sq_on_number (f : OneParticleSpace) (u : number.domain) :
    ‖numberPower (1 / 2) (numberRootInput (weylNumberInput f u))‖ ^ 2 =
      ‖numberPower (1 / 2) (numberRootInput u)‖ ^ 2 +
        2 * (⟪(u : Space), annihilationOnRoot f (numberRootInput u)⟫_ℂ).re +
        ‖f‖ ^ 2 * ‖(u : Space)‖ ^ 2 := by
  rw [numberRoot_pairing _ _ (numberRootInput_coe _),
    numberRoot_pairing _ _ (numberRootInput_coe _),
    weylNumberInput_coe, weyl_number, LinearIsometryEquiv.inner_map_map,
    inner_add_right, inner_add_right, Complex.add_re, Complex.add_re]
  have hf := field_energy f (numberRootInput u)
  rw [numberRootInput_coe] at hf
  rw [hf, inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hu : (⟪(u : Space), (u : Space)⟫_ℂ).re = ‖(u : Space)‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) (u : Space)).symm
  rw [hu]

theorem weyl_numberRoot_bound_on_number (f : OneParticleSpace) (u : number.domain) :
    ‖numberPower (1 / 2) (numberRootInput (weylNumberInput f u))‖ ≤
      ‖numberPower (1 / 2) (numberRootInput u)‖ + ‖f‖ * ‖(u : Space)‖ := by
  have hA := annihilationOnRoot_norm_le f (numberRootInput u)
  have hi : (⟪(u : Space), annihilationOnRoot f (numberRootInput u)⟫_ℂ).re ≤
      ‖(u : Space)‖ * (‖f‖ * ‖numberPower (1 / 2) (numberRootInput u)‖) :=
    (re_inner_le_norm (𝕜 := ℂ) _ _).trans
      (mul_le_mul_of_nonneg_left hA (norm_nonneg _))
  apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)))).mp
  rw [weyl_numberRoot_sq_on_number]
  nlinarith [hi]

end Fock
