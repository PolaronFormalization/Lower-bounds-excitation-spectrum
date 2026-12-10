module

public import Froehlich.Full.Form
public import MathPhys.Analysis.Forms.Representation

/-!
# Full Hamiltonian in electron momentum

The principal definition is the operator associated with the closed
cutoff-limit form. Its self-adjointness, lower bound and weak graph are
consequences of the form representation. The position and LLP relations
are proved in separate modules.
-/

@[expose] public section

noncomputable section

open Filter
open scoped InnerProductSpace Topology NNReal

namespace Froehlich.Full

open ParticleField (Space EnergySpace)
open ParticleField.Momentum

/-- The full momentum-space Fröhlich Hamiltonian. -/
def hamiltonian (α : ℝ≥0) : Space →ₗ.[ℂ] Space :=
  (form α).associatedOperator

theorem hamiltonian_isSelfAdjoint (α : ℝ≥0) : IsSelfAdjoint (hamiltonian α) :=
  (form α).associatedOperator_isSelfAdjoint

theorem hamiltonian_isClosed (α : ℝ≥0) : (hamiltonian α).IsClosed :=
  (form α).associatedOperator_isClosed

theorem hamiltonian_lower_bound (α : ℝ≥0) (u : (hamiltonian α).domain) :
    -(Interaction.remainder α + 1) * ‖(u : Space)‖ ^ 2 ≤
      (⟪(u : Space), hamiltonian α u⟫_ℂ).re :=
  (form α).associatedOperator_lower_bound u

/-- The bounded resolvent at the common negative coercive shift. -/
def resolvent (α : ℝ≥0) : Space →L[ℂ] Space := (form α).resolvent

theorem isResolvent (α : ℝ≥0) :
    (hamiltonian α).IsResolvent
      (-((Interaction.remainder α + 1 : ℝ) : ℂ)) (resolvent α) :=
  (form α).isResolvent

end Froehlich.Full
