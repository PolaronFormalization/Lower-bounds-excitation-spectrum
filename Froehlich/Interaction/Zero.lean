module

public import Froehlich.Interaction.Basic
public import MathPhys.QFT.Fock.EnergyFieldLinearity

/-!
# Zero coupling

Both the ordinary low-momentum field and the ultraviolet commutator
vanish at zero coupling. Thus the total form agrees exactly with the
free form, independently of the auxiliary coercive shift used in its
representation.
-/

@[expose] public section

noncomputable section

namespace Froehlich.Interaction

variable {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
variable (d : Fock.KineticEnergy Q (Fin 3))

@[simp] theorem form_zero : form d 0 = 0 := by
  unfold form
  rw [cutoffL2_zero, d.fieldForm_zero]
  have hg : tailVector 0 (splitRadius 0) (splitRadius_pos 0) = fun _ => 0 := by
    funext j
    exact tailVector_zero _ _ j
  rw [hg, d.momentumForm_zero, add_zero]

@[simp] theorem closedForm_zero_form : (closedForm d 0).form = d.energy.form := by
  rw [closedForm_form, form_zero, add_zero]

end Froehlich.Interaction
