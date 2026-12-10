module

public import MathPhys.QFT.Fock.Reflection
public import MathPhys.QFT.Fock.NumberCoordinates

/-!
# Reflection on number domains

Momentum reflection leaves each particle sector invariant and preserves
its norm. It therefore preserves every maximal real number-power domain,
commutes with the number actions, and acts isometrically on complete
number-form coordinates.
-/

@[expose] public section

noncomputable section

namespace Fock

theorem reflection_mem_numberPower_iff (s : ℝ) (u : Space) :
    reflection u ∈ (numberPower s).domain ↔ u ∈ (numberPower s).domain := by
  rw [numberPower_domain_iff, numberPower_domain_iff]
  simp only [reflection_apply, LinearIsometryEquiv.norm_map]

theorem reflection_mem_shiftedNumberPower_iff (s : ℝ) (u : Space) :
    reflection u ∈ (shiftedNumberPower s).domain ↔ u ∈ (shiftedNumberPower s).domain := by
  rw [shiftedNumberPower_domain_iff, shiftedNumberPower_domain_iff]
  simp only [reflection_apply, LinearIsometryEquiv.norm_map]

theorem reflection_numberPower (s : ℝ) (u : (numberPower s).domain) :
    numberPower s ⟨reflection (u : Space), (reflection_mem_numberPower_iff s _).mpr u.property⟩ =
      reflection (numberPower s u) := by
  apply lp.ext
  funext n
  simp only [numberPower_apply, reflection_apply, map_smul]

theorem reflection_shiftedNumberPower (s : ℝ) (u : (shiftedNumberPower s).domain) :
    shiftedNumberPower s
      ⟨reflection (u : Space), (reflection_mem_shiftedNumberPower_iff s _).mpr u.property⟩ =
        reflection (shiftedNumberPower s u) := by
  apply lp.ext
  funext n
  simp only [shiftedNumberPower_apply, reflection_apply, map_smul]

/-- Reflection on the whole maximal number-root domain. -/
def reflectionRoot : NumberRoot →ₗ[ℂ] NumberRoot where
  toFun u := ⟨reflection (u : Space), (reflection_mem_numberPower_iff (1 / 2) _).mpr u.property⟩
  map_add' u v := Subtype.ext (reflection.map_add (u : Space) (v : Space))
  map_smul' c u := Subtype.ext (reflection.map_smul c (u : Space))

@[simp] theorem reflectionRoot_coe (u : NumberRoot) :
    (reflectionRoot u : Space) = reflection (u : Space) := rfl

@[simp] theorem reflectionRoot_involution (u : NumberRoot) : reflectionRoot (reflectionRoot u) = u :=
  Subtype.ext (reflection_involution _)

theorem reflectionRoot_number (u : NumberRoot) :
    numberPower (1 / 2) (reflectionRoot u) = reflection (numberPower (1 / 2) u) :=
  reflection_numberPower (1 / 2) u

theorem numberEmbedding_reflection (u : Space) :
    numberEmbedding (reflection u) = reflection (numberEmbedding u) := by
  apply lp.ext
  funext n
  simp only [numberEmbedding_apply, reflection_apply, map_smul]

theorem numberInput_reflection (u : Space) : numberInput (reflection u) = reflectionRoot (numberInput u) :=
  Subtype.ext (numberEmbedding_reflection u)

theorem numberRootCoordinates_reflection (u : NumberRoot) :
    numberRootCoordinates (reflectionRoot u) = reflection (numberRootCoordinates u) :=
  reflection_shiftedNumberPower (1 / 2) (shiftedRootInput u)

end Fock
