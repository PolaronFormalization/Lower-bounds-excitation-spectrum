module

public import MathPhys.QFT.Fock.NumberCoordinates
public import MathPhys.QFT.Fock.DressingForm
public import MathPhys.Analysis.Forms.Bounded
public import MathPhys.Analysis.Forms.EnergySpace

/-!
# Energy coordinates for the square-root number domain

The library realizes the graph of the square root of the number operator
in a copy of Fock space. Its embedding is multiplication by (N + 1)⁻¹ᐟ².
The equivalence below is linear. Its domain carries the physical norm,
while the coordinate space carries the graph norm.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Fock

theorem numberRootCoordinates_input (u : Space) :
    numberRootCoordinates (numberInput u) = u := numberInput_shifted u

/-- Coordinates that turn the graph norm into the usual norm on Fock space. -/
def numberRootEquiv : NumberRoot ≃ₗ[ℂ] Space :=
  (LinearEquiv.ofBijective numberInput
    ⟨fun _ _ h => numberEmbedding_injective (congrArg Subtype.val h),
      fun u => ⟨numberRootCoordinates u, numberInput_coordinates u⟩⟩).symm

@[simp] theorem numberRootEquiv_apply (u : NumberRoot) :
    numberRootEquiv u = numberRootCoordinates u := by
  apply numberEmbedding_injective
  exact (congrArg Subtype.val (numberRootEquiv.symm_apply_apply u)).trans
    (numberEmbedding_coordinates u).symm

theorem numberEmbedding_range :
    Set.range numberEmbedding = ((numberPower (1/2)).domain : Set Space) := by
  ext v
  exact ⟨by rintro ⟨u, rfl⟩; exact (numberInput u).property,
    fun h => ⟨numberRootCoordinates ⟨v, h⟩, numberEmbedding_coordinates ⟨v, h⟩⟩⟩

theorem numberCoordinates_norm_sq (u : Space) :
    ‖u‖ ^ 2 = ‖numberEmbedding u‖ ^ 2 + ‖numberRootMap u‖ ^ 2 := by
  rw [numberRootMap_apply, add_comm]
  simpa only [numberInput_shifted, numberInput_coe] using shiftedRoot_norm_sq_eq (numberInput u)

@[simp] theorem numberEmbedding_equiv (u : NumberRoot) :
    numberEmbedding (numberRootEquiv u) = u.val := congrArg Subtype.val (numberRootEquiv.symm_apply_apply u)

@[simp] theorem numberRootMap_equiv (u : NumberRoot) :
    numberRootMap (numberRootEquiv u) = numberPower (1/2) u := by
  rw [numberRootEquiv_apply, numberRootMap_coordinates]

theorem numberEnergy_field_eq (f : OneParticleSpace) (u : Space) :
    numberEnergy.fieldMap f u = field f (numberInput u) := rfl

theorem numberEnergy_field_coordinates (f : OneParticleSpace) (u : NumberRoot) :
    numberEnergy.fieldMap f (numberRootEquiv u) = field f u := by
  rw [numberEnergy_field_eq, numberRootEquiv_apply, numberInput_coordinates]

end Fock
