module

public import MathPhys.Analysis.Forms.EnergyForm
public import MathPhys.QFT.Fock.NumberRoot

/-!
# Kinetic energy and particle number

A free energy form on Fock space may split into finitely many squared
momentum components and the number energy. This record supplies the
actual maps on its energy domain and the equality of their energies.
It is independent of the momentum symbols and of any interaction model.
-/

@[expose] public section

noncomputable section

namespace Fock

/-- A nonnegative free form decomposed into kinetic and number energies. -/
structure KineticEnergy (Q ι : Type*) [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    [Fintype ι] where
  energy : MathPhys.EnergyForm Q Space
  numberInput : Q →ₗ[ℂ] NumberRoot
  numberInput_coe : ∀ u, (numberInput u : Space) = energy.embedding u
  momentum : ι → Q →ₗ[ℂ] Space
  energy_identity : ∀ u, energy.form.diagonal u =
    (∑ j, ‖momentum j u‖ ^ 2) + ‖numberPower (1 / 2) (numberInput u)‖ ^ 2

namespace KineticEnergy

variable {Q ι : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [Fintype ι]
variable (d : KineticEnergy Q ι)

/-- The actual number-root action on the energy domain. -/
def numberRoot : Q →ₗ[ℂ] Space := (numberPower (1 / 2)).toFun.comp d.numberInput

/-- The shifted number-root action on the same energy domain. -/
def shiftedRoot : Q →ₗ[ℂ] Space :=
  (shiftedNumberPower (1 / 2)).toFun.comp (shiftedRootInput.comp d.numberInput)

theorem numberRoot_sq_le (u : Q) : ‖d.numberRoot u‖ ^ 2 ≤ d.energy.form.diagonal u := by
  rw [d.energy_identity]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => sq_nonneg _)

theorem shiftedRoot_sq (u : Q) :
    ‖d.shiftedRoot u‖ ^ 2 = ‖d.numberRoot u‖ ^ 2 + ‖d.energy.embedding u‖ ^ 2 := by
  change ‖shiftedNumberPower (1 / 2) (shiftedRootInput (d.numberInput u))‖ ^ 2 = _
  rw [shiftedRoot_norm_sq_eq, d.numberInput_coe]
  rfl

theorem momentum_shiftedRoot_sq (u : Q) :
    (∑ j, ‖d.momentum j u‖ ^ 2) + ‖d.shiftedRoot u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [d.shiftedRoot_sq, d.energy.norm_sq, d.energy_identity]
  exact (add_assoc _ _ _).symm

theorem shiftedRoot_norm_le (u : Q) : ‖d.shiftedRoot u‖ ≤ ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← d.momentum_shiftedRoot_sq]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => sq_nonneg _)

theorem momentum_norm_le (j : ι) (u : Q) : ‖d.momentum j u‖ ≤ ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← d.momentum_shiftedRoot_sq]
  exact (Finset.single_le_sum (fun k _ => sq_nonneg ‖d.momentum k u‖)
    (Finset.mem_univ j)).trans (le_add_of_nonneg_right (sq_nonneg _))

end KineticEnergy
end Fock
