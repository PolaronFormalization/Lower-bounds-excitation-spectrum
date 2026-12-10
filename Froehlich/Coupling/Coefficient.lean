module

public import Froehlich.Coupling
public import Froehlich.FormFactor.Integrability

/-!
# Actual coefficients in the signed coupling convention

The signed model uses `g/‖k‖` and the same closed ultraviolet balls as
the canonical model. Its cutoff L² vector is a sign times the canonical
vector at `α=g²`; the exact almost-everywhere formula proves that it is
the actual signed coefficient, including at the origin and at zero
coupling. Its squared norm is `4π g² max Λ 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace Froehlich.Signed

def formFactor (g : ℝ) (k : Fock.Momentum) : ℝ := g / ‖k‖

def cutoffFormFactor (g Λ : ℝ) (k : Fock.Momentum) : ℝ :=
  if ‖k‖ ≤ Λ then formFactor g k else 0

theorem formFactor_eq (g : ℝ) (k : Fock.Momentum) :
    formFactor g k = couplingSign g * Froehlich.formFactor (coupling g) k :=
  signed_formFactor g k

theorem cutoffFormFactor_eq (g Λ : ℝ) (k : Fock.Momentum) :
    cutoffFormFactor g Λ k = couplingSign g * Froehlich.cutoffFormFactor (coupling g) Λ k :=
  signed_cutoffFormFactor g Λ k

/-- The actual signed ultraviolet coefficient as an L² vector. -/
def cutoffL2 (g Λ : ℝ) : Fock.OneParticleSpace :=
  (couplingSign g : ℂ) • Froehlich.cutoffL2 (coupling g) Λ

theorem cutoffL2_ae (g Λ : ℝ) :
    cutoffL2 g Λ =ᵐ[volume] fun k => (cutoffFormFactor g Λ k : ℂ) := by
  filter_upwards [Lp.coeFn_smul (couplingSign g : ℂ) (Froehlich.cutoffL2 (coupling g) Λ),
    Froehlich.cutoffL2_ae (coupling g) Λ] with k hs hc
  change ((couplingSign g : ℂ) • Froehlich.cutoffL2 (coupling g) Λ) k = _
  rw [hs, Pi.smul_apply, hc]
  change (couplingSign g : ℂ) * (Froehlich.cutoffFormFactor (coupling g) Λ k : ℂ) = _
  rw [← Complex.ofReal_mul, ← cutoffFormFactor_eq]

theorem cutoffL2_norm_sq (g Λ : ℝ) : ‖cutoffL2 g Λ‖ ^ 2 = 4 * Real.pi * g ^ 2 * max Λ 0 := by
  rw [cutoffL2, norm_smul, couplingSign_norm, one_mul, Froehlich.cutoffL2_norm_sq]
  rfl

@[simp] theorem cutoffL2_zero (Λ : ℝ) : cutoffL2 0 Λ = 0 := by
  simp [cutoffL2]

end Froehlich.Signed
