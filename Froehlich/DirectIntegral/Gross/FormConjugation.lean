module

public import Froehlich.DirectIntegral.Form
public import Froehlich.DirectIntegral.Gross.Form
public import Froehlich.DirectIntegral.Gross.Transform

/-!
# Gross identity for the integrated form

Integrating the genuine fiber form identity identifies the singular and
dressed forms on the entire total-momentum energy space.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Froehlich.DirectIntegral.Gross

/-- The full fiber form transforms into the integrated explicit dressed form. -/
theorem form_weyl (α : ℝ≥0) (u v : ParticleField.Space) :
    (DirectIntegral.form α).form
      (energyEquiv α (Fiber.Gross.cutoff α) (Fiber.Gross.cutoff_pos α) u)
      (energyEquiv α (Fiber.Gross.cutoff α) (Fiber.Gross.cutoff_pos α) v) =
      (form α).form u v := by
  rw [DirectIntegral.form_apply, form_integral]
  apply integral_congr_ae
  filter_upwards [energyEquiv_ae α (Fiber.Gross.cutoff α) (Fiber.Gross.cutoff_pos α) u,
    energyEquiv_ae α (Fiber.Gross.cutoff α) (Fiber.Gross.cutoff_pos α) v] with P hu hv
  rw [hu, hv]
  change (Fiber.form α P).form
    (Fiber.Gross.energyEquiv α (Fiber.Gross.cutoff α) (Fiber.Gross.cutoff_pos α) P
      ((Fiber.energyCoordinates P).symm (u P)))
    (Fiber.Gross.energyEquiv α (Fiber.Gross.cutoff α) (Fiber.Gross.cutoff_pos α) P
      ((Fiber.energyCoordinates P).symm (v P))) =
    (Fiber.Gross.form α P).form ((Fiber.energyCoordinates P).symm (u P))
      ((Fiber.energyCoordinates P).symm (v P))
  rw [Fiber.Gross.form, Fock.KineticEnergy.closedDressing_form]
  exact Fiber.Gross.form_weyl α (Fiber.Gross.cutoff α) (Fiber.Gross.cutoff_pos α) P _ _

end Froehlich.DirectIntegral.Gross
