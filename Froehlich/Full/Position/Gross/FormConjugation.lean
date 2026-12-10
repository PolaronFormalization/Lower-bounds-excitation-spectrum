module

public import Froehlich.DirectIntegral.Gross.FormConjugation

public import Froehlich.Full.Position.Gross.Form
public import Froehlich.Full.Position.Gross.Transform
public import Froehlich.Full.Position.Hamiltonian

/-!
# Gross conjugation of the independently defined physical form

The proved fiber form identity is integrated on the complete energy
space. The independently constructed physical form is then identified
using the proved LLP equivalence of forms. The Gross transform is the
literal position-dependent Weyl unitary, with its actual action on the
physical energy domain; no conjugation identity is assumed.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Froehlich.Full.Position.Gross

/-- Exact Gross identity on the entire independently defined physical form domain. -/
theorem form_weyl (α : ℝ≥0) (u v : ParticleField.EnergySpace) :
    (Froehlich.Full.Position.form α).form
      (energyEquiv α (Fiber.Gross.cutoff α) (Fiber.Gross.cutoff_pos α) u)
      (energyEquiv α (Fiber.Gross.cutoff α) (Fiber.Gross.cutoff_pos α) v) =
      (form α).form u v := by
  rw [Froehlich.Full.Position.form_llp, energyLLP_energyEquiv, energyLLP_energyEquiv,
    form_apply, DirectIntegral.Gross.form_weyl]

end Froehlich.Full.Position.Gross
