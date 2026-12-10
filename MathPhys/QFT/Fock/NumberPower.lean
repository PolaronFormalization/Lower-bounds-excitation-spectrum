module

public import MathPhys.QFT.Fock.Number
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Powers of the number operator

Real powers are defined as maximal real diagonal operators. At exponent
zero the coefficient is one, including on the vacuum sector, because
`Real.rpow_zero` uses the convention `0^0 = 1`.
For a negative exponent this convention extends the inverse on positive
sectors by zero on the vacuum. Domain membership is the summability of
`n^(2s) ‖ψₙ‖²`. All these real diagonal operators are self-adjoint.
-/

@[expose] public section

noncomputable section

namespace Fock

/-- A real power of the number operator on its maximal domain. -/
def numberPower (s : ℝ) : Space →ₗ.[ℂ] Space :=
  lp.diagonal Sector (fun n => (n : ℝ) ^ s)

/-- A real power of `N + 1` on its maximal domain. -/
def shiftedNumberPower (s : ℝ) : Space →ₗ.[ℂ] Space :=
  lp.diagonal Sector (fun n => ((n : ℝ) + 1) ^ s)

theorem numberPower_isSelfAdjoint (s : ℝ) : IsSelfAdjoint (numberPower s) :=
  lp.diagonal_isSelfAdjoint Sector (fun n => (n : ℝ) ^ s)

theorem shiftedNumberPower_isSelfAdjoint (s : ℝ) : IsSelfAdjoint (shiftedNumberPower s) :=
  lp.diagonal_isSelfAdjoint Sector (fun n => ((n : ℝ) + 1) ^ s)

@[simp] theorem numberPower_zero :
    numberPower 0 = (LinearMap.id : Space →ₗ[ℂ] Space).toPMap ⊤ := by
  simp only [numberPower, Real.rpow_zero]
  exact lp.diagonal_one Sector

@[simp] theorem shiftedNumberPower_zero :
    shiftedNumberPower 0 = (LinearMap.id : Space →ₗ[ℂ] Space).toPMap ⊤ := by
  simp only [shiftedNumberPower, Real.rpow_zero]
  exact lp.diagonal_one Sector

@[simp] theorem numberPower_one : numberPower 1 = number := by
  simp only [numberPower, Real.rpow_one, number]

@[simp] theorem numberPower_apply (s : ℝ)
    (u : (numberPower s).domain) (n : ℕ) :
    numberPower s u n = (((n : ℝ) ^ s : ℝ) : ℂ) • (u : Space) n := rfl

@[simp] theorem shiftedNumberPower_apply (s : ℝ)
    (u : (shiftedNumberPower s).domain) (n : ℕ) :
    shiftedNumberPower s u n = ((((n : ℝ) + 1) ^ s : ℝ) : ℂ) • (u : Space) n := rfl

private theorem rpow_sq (x s : ℝ) (hx : 0 ≤ x) : (x ^ s) ^ 2 = x ^ (2 * s) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  ring

/-- Exact operator domain of a number power. -/
theorem numberPower_domain_iff (s : ℝ) (u : Space) :
    u ∈ (numberPower s).domain ↔
      Summable (fun n : ℕ => (n : ℝ) ^ (2 * s) * ‖u n‖ ^ 2) := by
  rw [numberPower, lp.diagonal_domain_iff]
  simp only [rpow_sq _ _ (Nat.cast_nonneg _)]

/-- Exact operator domain of a shifted number power. -/
theorem shiftedNumberPower_domain_iff (s : ℝ) (u : Space) :
    u ∈ (shiftedNumberPower s).domain ↔
      Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (2 * s) * ‖u n‖ ^ 2) := by
  rw [shiftedNumberPower, lp.diagonal_domain_iff]
  simp only [rpow_sq _ _ (by positivity : 0 ≤ (Nat.cast _ : ℝ) + 1)]

end Fock
