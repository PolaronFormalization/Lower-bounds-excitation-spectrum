module

public import MathPhys.QFT.Fock.Conjugation
public import MathPhys.QFT.Fock.NumberCoordinates

/-!
# Conjugation on number domains

The real number weights commute with scalar conjugation. Thus conjugation
preserves every maximal real number-power domain, including the complete
number-form domain, and conjugates the corresponding operator actions.
-/

@[expose] public section

noncomputable section

namespace Fock

theorem conjugation_mem_numberPower_iff (s : ℝ) (u : Space) :
    conjugation u ∈ (numberPower s).domain ↔ u ∈ (numberPower s).domain := by
  rw [numberPower_domain_iff, numberPower_domain_iff]
  simp only [conjugation_apply, LinearIsometryEquiv.norm_map]

theorem conjugation_mem_shiftedNumberPower_iff (s : ℝ) (u : Space) :
    conjugation u ∈ (shiftedNumberPower s).domain ↔ u ∈ (shiftedNumberPower s).domain := by
  rw [shiftedNumberPower_domain_iff, shiftedNumberPower_domain_iff]
  simp only [conjugation_apply, LinearIsometryEquiv.norm_map]

theorem conjugation_numberPower (s : ℝ) (u : (numberPower s).domain) :
    numberPower s ⟨conjugation (u : Space), (conjugation_mem_numberPower_iff s _).mpr u.property⟩ =
      conjugation (numberPower s u) := by
  apply lp.ext
  funext n
  simp only [numberPower_apply, conjugation_apply, map_smulₛₗ, Complex.conj_ofReal]

theorem conjugation_shiftedNumberPower (s : ℝ) (u : (shiftedNumberPower s).domain) :
    shiftedNumberPower s
      ⟨conjugation (u : Space), (conjugation_mem_shiftedNumberPower_iff s _).mpr u.property⟩ =
        conjugation (shiftedNumberPower s u) := by
  apply lp.ext
  funext n
  simp only [shiftedNumberPower_apply, conjugation_apply, map_smulₛₗ, Complex.conj_ofReal]

/-- Actual conjugation on the whole maximal number-root domain. -/
def conjugationRoot : NumberRoot →ₗ⋆[ℂ] NumberRoot where
  toFun u := ⟨conjugation (u : Space), (conjugation_mem_numberPower_iff (1 / 2) _).mpr u.property⟩
  map_add' u v := Subtype.ext (conjugation.map_add (u : Space) (v : Space))
  map_smul' c u := Subtype.ext (conjugation.map_smulₛₗ c (u : Space))

@[simp] theorem conjugationRoot_coe (u : NumberRoot) :
    (conjugationRoot u : Space) = conjugation (u : Space) := rfl

@[simp] theorem conjugationRoot_involution (u : NumberRoot) : conjugationRoot (conjugationRoot u) = u :=
  Subtype.ext (conjugation_involution _)

theorem conjugationRoot_number (u : NumberRoot) :
    numberPower (1 / 2) (conjugationRoot u) = conjugation (numberPower (1 / 2) u) :=
  conjugation_numberPower (1 / 2) u

theorem numberEmbedding_conjugation (u : Space) :
    numberEmbedding (conjugation u) = conjugation (numberEmbedding u) := by
  apply lp.ext
  funext n
  simp only [numberEmbedding_apply, conjugation_apply, map_smulₛₗ, Complex.conj_ofReal]

theorem numberInput_conjugation (u : Space) :
    numberInput (conjugation u) = conjugationRoot (numberInput u) :=
  Subtype.ext (numberEmbedding_conjugation u)

theorem numberRootCoordinates_conjugation (u : NumberRoot) :
    numberRootCoordinates (conjugationRoot u) = conjugation (numberRootCoordinates u) :=
  conjugation_shiftedNumberPower (1 / 2) (shiftedRootInput u)

end Fock
