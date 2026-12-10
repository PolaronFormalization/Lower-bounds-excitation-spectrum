module

public import StrongCoupling.Fock.Occupation.Bounds
public import StrongCoupling.Fock.Quadratic.WeightedFields

/-!
# Relative bound from the modal number identity
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys
open scoped InnerProductSpace
namespace Fock
variable {L : Type*}

/-- The sharp number/trace bound, with any proved upper bound on the mode weights. -/
theorem weightedFieldEnergy_le_number_trace (b : HilbertBasis L ℂ OneParticleSpace)
    (t : L → ℝ) (ht : ∀ j, 0 ≤ t j) (hs : Summable t)
    (c : ℝ) (_hc : 0 ≤ c) (htc : ∀ j, t j ≤ c) (u : Space) :
    weightedFieldEnergy b t u ≤ 4 * c * ‖numberRootMap u‖ ^ 2 +
      2 * (∑' j, t j) * ‖numberEmbedding u‖ ^ 2 := by
  let A : L → ℝ := fun j =>
    ‖annihilationOnRoot (b j) (numberInput u)‖ ^ 2
  let s : ℝ := ‖numberEmbedding u‖ ^ 2
  have hA : HasSum A (‖numberRootMap u‖ ^ 2) :=
    occupation_annihilation_sum_hasSum b (numberInput u)
  have hphi (j : L) : ‖numberEnergy.fieldMap (b j) u‖ ^ 2 ≤ 4 * A j + 2 * s :=
    occupation_field_norm_sq_le b j (numberInput u)
  have hD := (hA.mul_left (4*c)).add (hs.hasSum.mul_left (2*s))
  have hterm (j : L) : t j * ‖numberEnergy.fieldMap (b j) u‖ ^ 2 ≤ (4*c) * A j + (2*s) * t j := by
    have ha : 0 ≤ A j := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_right (htc j) ha
    calc
      _ ≤ t j * (4 * A j + 2 * s) := mul_le_mul_of_nonneg_left (hphi j) (ht j)
      _ ≤ _ := by nlinarith
  have hE := weightedFieldEnergy_hasSum b t ht hs u
  have hle := hE.summable.tsum_le_tsum hterm hD.summable
  rw [hE.tsum_eq, hD.tsum_eq] at hle
  calc
    _ ≤ (4*c) * ‖numberRootMap u‖ ^ 2 + (2*s) * (∑' j, t j) := hle
    _ = _ := by dsimp [s]; ring

end Fock

end
