module

public import MathPhys.QFT.Fock.NumberCoordinates

/-!
# Reconstruction of complete number-form coordinates

The shifted number-root coordinates of a physical vector can be recovered
by bounded maps from that vector and its unshifted number-root action.
Consequently their dependence on a parameter can be studied using only
these two physical maps, without comparing varying domain subtypes.
-/

@[expose] public section

noncomputable section

namespace Fock

/-- Bounded reconstruction of `(N+1)¹ᐟ²u` from `u` and `N¹ᐟ²u`. -/
theorem numberRootCoordinates_reconstruction (u : NumberRoot) :
    numberRootCoordinates u = numberRootMap (numberPower (1 / 2) u) + numberEmbedding (u : Space) := by
  apply lp.ext
  funext n
  change shiftedNumberPower (1 / 2) (shiftedRootInput u) n = _
  rw [shiftedRoot_apply]
  simp only [lp.coeFn_add, Pi.add_apply, numberRootMap_apply, numberRoot_apply,
    numberInput_coe, numberEmbedding_apply, shiftedRootInput_coe]
  simp only [Nat.cast_add, Nat.cast_one, smul_smul]
  rw [← add_smul]
  have hr : numberWeight n = Real.sqrt n * (numberWeight n)⁻¹ * Real.sqrt n +
      (numberWeight n)⁻¹ := by
    have hn := (numberWeight_pos n).ne'
    apply (mul_left_injective₀ hn)
    field_simp
    nlinarith [numberWeight_sq n, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
  change (numberWeight n : ℂ) • (u : Space) n = _
  congr 1
  exact_mod_cast (by simpa only [mul_assoc] using hr :
    numberWeight n = Real.sqrt n * ((numberWeight n)⁻¹ * Real.sqrt n) + (numberWeight n)⁻¹)

end Fock
