module

public import MathPhys.QFT.Fock.NumberPower
public import MathPhys.Analysis.Operators.BlockShift

/-!
# The square-root number domain

The domains of `N^(1/2)` and `(N+1)^(1/2)` coincide as subsets of Fock
space. Their squared norms differ by the squared ambient norm. This is
the common domain used for ordinary creation, annihilation and field
operators; the inherited ambient norm is not a graph norm.
-/

@[expose] public section

noncomputable section

namespace Fock

/-- The exact domain of the square-root number operator. -/
abbrev NumberRoot := (numberPower (1 / 2)).domain

theorem numberRoot_domain_iff (u : Space) :
    u ∈ (numberPower (1 / 2)).domain ↔ Summable (fun n : ℕ => (n : ℝ) * ‖u n‖ ^ 2) := by
  simpa only [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
    using numberPower_domain_iff (1 / 2) u

theorem shiftedRoot_domain_iff (u : Space) :
    u ∈ (shiftedNumberPower (1 / 2)).domain ↔
      Summable (fun n : ℕ => ((n : ℝ) + 1) * ‖u n‖ ^ 2) := by
  simpa only [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
    using shiftedNumberPower_domain_iff (1 / 2) u

/-- Adding one to the number operator does not change its square-root domain. -/
theorem numberRoot_domain_eq :
    (numberPower (1 / 2)).domain = (shiftedNumberPower (1 / 2)).domain := by
  ext u
  rw [numberRoot_domain_iff, shiftedRoot_domain_iff]
  have hu := (lp.memℓp_two_iff_sq _).mp u.property
  constructor
  · intro hn
    simpa only [add_mul, one_mul] using hn.add hu
  · intro hn
    apply Summable.of_nonneg_of_le (fun n => mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _))
      (fun n => mul_le_mul_of_nonneg_right (by linarith : (n : ℝ) ≤ n + 1) (sq_nonneg _)) hn

/-- The same vector viewed in the shifted square-root domain. -/
def shiftedRootInput : NumberRoot →ₗ[ℂ] (shiftedNumberPower (1 / 2)).domain :=
  Submodule.inclusion numberRoot_domain_eq.le

@[simp] theorem shiftedRootInput_coe (u : NumberRoot) :
    (shiftedRootInput u : Space) = u := rfl

theorem numberRoot_apply (u : NumberRoot) (n : ℕ) :
    numberPower (1 / 2) u n = (Real.sqrt n : ℂ) • (u : Space) n := by
  rw [numberPower_apply, ← Real.sqrt_eq_rpow]

theorem shiftedRoot_apply (u : (shiftedNumberPower (1 / 2)).domain) (n : ℕ) :
    shiftedNumberPower (1 / 2) u n = (Real.sqrt (n + 1 : ℕ) : ℂ) • (u : Space) n := by
  rw [shiftedNumberPower_apply, ← Real.sqrt_eq_rpow]
  simp only [Nat.cast_add, Nat.cast_one]

theorem numberRoot_norm_sq (u : NumberRoot) :
    ‖numberPower (1 / 2) u‖ ^ 2 = ∑' n : ℕ, (n : ℝ) * ‖(u : Space) n‖ ^ 2 := by
  rw [Fock.norm_sq_eq_tsum]
  apply tsum_congr
  intro n
  rw [numberRoot_apply, norm_smul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]

theorem shiftedRoot_norm_sq (u : (shiftedNumberPower (1 / 2)).domain) :
    ‖shiftedNumberPower (1 / 2) u‖ ^ 2 =
      ∑' n : ℕ, ((n : ℝ) + 1) * ‖(u : Space) n‖ ^ 2 := by
  rw [Fock.norm_sq_eq_tsum]
  apply tsum_congr
  intro n
  rw [shiftedRoot_apply, norm_smul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [Nat.cast_add, Nat.cast_one]

/-- The shifted square-root norm is the natural number graph norm. -/
theorem shiftedRoot_norm_sq_eq (u : NumberRoot) :
    ‖shiftedNumberPower (1 / 2) (shiftedRootInput u)‖ ^ 2 =
      ‖numberPower (1 / 2) u‖ ^ 2 + ‖(u : Space)‖ ^ 2 := by
  rw [shiftedRoot_norm_sq, numberRoot_norm_sq, Fock.norm_sq_eq_tsum]
  have hu := (lp.memℓp_two_iff_sq _).mp (u : Space).property
  have hn := (numberRoot_domain_iff (u : Space)).mp u.property
  simpa only [shiftedRootInput_coe, add_mul, one_mul] using hn.tsum_add hu

theorem finiteParticle_le_numberRoot : finiteParticle ≤ (numberPower (1 / 2)).domain :=
  lp.finiteSupport_le_diagonal_domain Sector _

theorem numberRoot_dense : Dense ((numberPower (1 / 2)).domain : Set Space) :=
  finiteParticle_dense.mono finiteParticle_le_numberRoot

end Fock
