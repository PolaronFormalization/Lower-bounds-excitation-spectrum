module

public import MathPhys.QFT.Fock.Number

/-!
# Phonon parity

The parity unitary multiplies the `n`-particle sector by `(-1)^n`.
It is an involutive linear isometry, fixes the vacuum, preserves the
number-operator domain and commutes with the number operator. These facts
are independent of any interaction or coupling convention.
-/

public section

noncomputable section

namespace Fock

private def parityMap : Space →ₗ[ℂ] Space where
  toFun := fun u => ⟨fun n => ((-1 : ℂ) ^ n) • u n,
    (lp.memℓp u).mono' (fun n => by simp [norm_smul, norm_pow])⟩
  map_add' := by
    intro u v
    apply lp.ext
    funext n
    exact smul_add _ _ _
  map_smul' := by
    intro c u
    apply lp.ext
    funext n
    exact smul_comm _ _ _

private theorem parityMap_apply (u : Space) (n : ℕ) :
    parityMap u n = ((-1 : ℂ) ^ n) • u n := rfl

private theorem parityMap_involution (u : Space) : parityMap (parityMap u) = u := by
  apply lp.ext
  funext n
  simp only [parityMap_apply, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

private theorem parityMap_norm (u : Space) : ‖parityMap u‖ = ‖u‖ := by
  apply le_antisymm
  · apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
    intro n
    simp only [parityMap_apply, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact le_rfl
  · apply lp.norm_mono (by norm_num : (2 : ENNReal) ≠ 0)
    intro n
    simp only [parityMap_apply, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact le_rfl

/-- The phonon parity unitary `(-1)^N`. -/
def parity : Space ≃ₗᵢ[ℂ] Space where
  toLinearEquiv :=
    { parityMap with
      invFun := parityMap
      left_inv := parityMap_involution
      right_inv := parityMap_involution }
  norm_map' := parityMap_norm

@[simp] theorem parity_apply (u : Space) (n : ℕ) :
    parity u n = ((-1 : ℂ) ^ n) • u n := parityMap_apply u n

@[simp] theorem parity_parity (u : Space) : parity (parity u) = u :=
  parityMap_involution u

@[simp] theorem parity_symm : parity.symm = parity := by
  ext u n
  rfl

@[simp] theorem parity_vacuum : parity vacuum = vacuum := by
  apply lp.ext
  funext n
  cases n with
  | zero =>
    rw [parity_apply]
    exact one_smul ℂ (show Sector 0 from (1 : ℂ))
  | succ n => simp only [parity_apply, vacuum_succ, smul_zero]

/-- Parity preserves the exact number-operator domain. -/
theorem parity_mem_number_domain_iff (u : Space) :
    parity u ∈ number.domain ↔ u ∈ number.domain := by
  rw [number_domain_iff, number_domain_iff]
  simp only [parity_apply, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- The number operator commutes with parity on its full operator domain. -/
theorem number_parity (u : number.domain) :
    number ⟨parity (u : Space), (parity_mem_number_domain_iff _).mpr u.property⟩ =
      parity (number u) := by
  apply lp.ext
  funext n
  simp only [number_apply, parity_apply]
  exact smul_comm _ _ _

end Fock
