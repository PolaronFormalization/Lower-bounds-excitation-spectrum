module

public import MathPhys.QFT.Fock.Parity
public import MathPhys.QFT.Fock.NumberRoot
public import MathPhys.QFT.Fock.NumberEnergy

/-!
# Parity on number domains

Phonon parity preserves the exact domains of all real powers of the
number operator and of its shift. It commutes with their actions and
with the reciprocal number embedding. These statements include the
common number-root domain used for creation and annihilation.
-/

@[expose] public section

noncomputable section

namespace Fock

theorem parity_mem_numberPower_domain_iff (s : ℝ) (u : Space) :
    parity u ∈ (numberPower s).domain ↔ u ∈ (numberPower s).domain := by
  rw [numberPower_domain_iff, numberPower_domain_iff]
  simp only [parity_apply, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

theorem parity_mem_shiftedNumberPower_domain_iff (s : ℝ) (u : Space) :
    parity u ∈ (shiftedNumberPower s).domain ↔ u ∈ (shiftedNumberPower s).domain := by
  rw [shiftedNumberPower_domain_iff, shiftedNumberPower_domain_iff]
  simp only [parity_apply, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

def parityRoot : NumberRoot →ₗ[ℂ] NumberRoot where
  toFun u := ⟨parity (u : Space), (parity_mem_numberPower_domain_iff (1 / 2) _).mpr u.property⟩
  map_add' u v := Subtype.ext (parity.map_add (u : Space) (v : Space))
  map_smul' c u := Subtype.ext (parity.map_smul c (u : Space))

@[simp] theorem parityRoot_coe (u : NumberRoot) :
    (parityRoot u : Space) = parity (u : Space) := rfl

@[simp] theorem parityRoot_parityRoot (u : NumberRoot) : parityRoot (parityRoot u) = u :=
  Subtype.ext (parity_parity _)

theorem parityRoot_number (u : NumberRoot) :
    numberPower (1 / 2) (parityRoot u) = parity (numberPower (1 / 2) u) := by
  apply lp.ext
  funext n
  simp only [numberRoot_apply, parityRoot_coe, parity_apply]
  exact smul_comm _ _ _

theorem parity_numberPower (s : ℝ) (u : (numberPower s).domain) :
    numberPower s ⟨parity (u : Space), (parity_mem_numberPower_domain_iff s _).mpr u.property⟩ =
      parity (numberPower s u) := by
  apply lp.ext
  funext n
  simp only [numberPower_apply, parity_apply]
  exact smul_comm _ _ _

theorem parity_shiftedNumberPower (s : ℝ) (u : (shiftedNumberPower s).domain) :
    shiftedNumberPower s
      ⟨parity (u : Space), (parity_mem_shiftedNumberPower_domain_iff s _).mpr u.property⟩ =
        parity (shiftedNumberPower s u) := by
  apply lp.ext
  funext n
  simp only [shiftedNumberPower_apply, parity_apply]
  exact smul_comm _ _ _

theorem numberEmbedding_parity (u : Space) : numberEmbedding (parity u) = parity (numberEmbedding u) := by
  apply lp.ext
  funext n
  simp only [numberEmbedding_apply, parity_apply]
  exact smul_comm _ _ _

theorem numberInput_parity (u : Space) : numberInput (parity u) = parityRoot (numberInput u) :=
  Subtype.ext (numberEmbedding_parity u)

/-- Every bounded particle-sector-preserving map commutes with parity. -/
theorem parity_diagonalMap (T : ∀ n, Sector n →L[ℂ] Sector n) {C : ℝ}
    (hC : 0 ≤ C) (hT : ∀ n, ‖T n‖ ≤ C) (u : Space) :
    parity (lp.diagonalMap T hC hT u) = lp.diagonalMap T hC hT (parity u) := by
  apply lp.ext
  funext n
  simp only [parity_apply, lp.diagonalMap_apply, map_smul]

end Fock
