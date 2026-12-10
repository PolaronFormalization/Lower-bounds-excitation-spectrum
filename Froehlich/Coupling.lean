module

public import Froehlich.FormFactor.Cutoff

/-!
# Signed and nonnegative coupling conventions

For a signed real coupling `g`, the physical parameter is `α = g²`.
The canonical coefficient then has magnitude `|g| / ‖k‖`. Multiplication
by the sign of `g` gives the coefficient `g / ‖k‖` of the weak-coupling paper.
This file proves the coefficient conversion. The actual signed models
and their parity equivalence are constructed in `Coupling.Fiber` and
`Coupling.Full` from the signed physical forms.
-/

@[expose] public section

noncomputable section

open scoped NNReal

namespace Froehlich

/-- Physical coupling corresponding to a signed interaction strength. -/
def coupling (g : ℝ) : ℝ≥0 := NNReal.mk (g ^ 2) (sq_nonneg g)

/-- The sign relating signed and nonnegative interaction strengths; equals one at zero. -/
def couplingSign (g : ℝ) : ℝ := if 0 ≤ g then 1 else -1

@[simp] theorem couplingSign_abs (g : ℝ) : |couplingSign g| = 1 := by
  by_cases hg : 0 ≤ g <;> simp [couplingSign, hg]

@[simp] theorem couplingSign_norm (g : ℝ) : ‖(couplingSign g : ℂ)‖ = 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, couplingSign_abs]

@[simp] theorem coupling_neg (g : ℝ) : coupling (-g) = coupling g := by
  apply NNReal.eq
  change (-g) ^ 2 = g ^ 2
  ring

@[simp] theorem coupling_zero : coupling 0 = 0 := by
  apply NNReal.eq
  norm_num [coupling]

theorem couplingSign_mul_abs (g : ℝ) : couplingSign g * |g| = g := by
  by_cases hg : 0 ≤ g
  · simp [couplingSign, hg, abs_of_nonneg hg]
  · simp [couplingSign, hg, abs_of_neg (lt_of_not_ge hg)]

/-- The signed form factor is a sign times the canonical coefficient. -/
theorem signed_formFactor (g : ℝ) (k : Fock.Momentum) :
    g / ‖k‖ = couplingSign g * formFactor (coupling g) k := by
  unfold formFactor coupling
  change g / ‖k‖ = couplingSign g * (Real.sqrt (g ^ 2) / ‖k‖)
  rw [Real.sqrt_sq_eq_abs, ← mul_div_assoc, couplingSign_mul_abs]

/-- The same identity holds for the closed-ball cutoff coefficients. -/
theorem signed_cutoffFormFactor (g Λ : ℝ) (k : Fock.Momentum) :
    (if ‖k‖ ≤ Λ then g / ‖k‖ else 0) = couplingSign g * cutoffFormFactor (coupling g) Λ k := by
  by_cases hk : ‖k‖ ≤ Λ
  · simp only [cutoffFormFactor, ite_eq_left hk]
    exact signed_formFactor g k
  · simp [cutoffFormFactor, hk]

end Froehlich
