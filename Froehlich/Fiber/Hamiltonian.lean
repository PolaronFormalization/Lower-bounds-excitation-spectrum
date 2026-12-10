module

public import Froehlich.Fiber.Form
public import MathPhys.Analysis.Forms.Representation

/-!
# The interacting Fröhlich fiber Hamiltonian

For `α ≥ 0` and total momentum `P`, the interaction is the ultraviolet
limit of ordinary cutoff fields. Adding it to the free energy form gives
a closed semibounded form on the unchanged free form domain. Its unique
associated operator is the fiber Hamiltonian.

Self-adjointness, the full weak graph, the exact operator domain and the
resolvent are proved consequences of this concrete form construction.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace NNReal

namespace Froehlich.Fiber

/-- The interacting fiber Hamiltonian in the canonical square-root coupling convention. -/
def hamiltonian (α : ℝ≥0) (P : Fock.Momentum) : Fock.Space →ₗ.[ℂ] Fock.Space :=
  (form α P).associatedOperator

theorem hamiltonian_isSelfAdjoint (α : ℝ≥0) (P : Fock.Momentum) :
    IsSelfAdjoint (hamiltonian α P) := (form α P).associatedOperator_isSelfAdjoint

theorem hamiltonian_isClosed (α : ℝ≥0) (P : Fock.Momentum) :
    (hamiltonian α P).IsClosed := (form α P).associatedOperator_isClosed

/-- Exact domain membership through the weak form equation. -/
theorem hamiltonian_domain_iff (α : ℝ≥0) (P : Fock.Momentum) (x : Fock.Space) :
    x ∈ (hamiltonian α P).domain ↔
      ∃ u : EnergySpace P, energyEmbedding P u = x ∧
        ∃ y : Fock.Space, ∀ v : EnergySpace P,
          freeForm P v u + interaction α P v u = ⟪energyEmbedding P v, y⟫_ℂ :=
  (form α P).associatedOperator_domain_iff x

/-- The entire operator graph is characterized by the physical weak equation. -/
theorem hamiltonian_graph_iff (α : ℝ≥0) (P : Fock.Momentum) (x y : Fock.Space) :
    (x, y) ∈ (hamiltonian α P).graph ↔
      ∃ u : EnergySpace P, energyEmbedding P u = x ∧
        ∀ v : EnergySpace P,
          freeForm P v u + interaction α P v u = ⟪energyEmbedding P v, y⟫_ℂ :=
  (form α P).associatedOperator_isAssociatedWith x y

/-- Every operator-domain vector satisfies the defining form identity. -/
theorem hamiltonian_form_identity (α : ℝ≥0) (P : Fock.Momentum)
    (u : (hamiltonian α P).domain) (v : EnergySpace P) :
    freeForm P v ((form α P).formCoordinate u) +
      interaction α P v ((form α P).formCoordinate u) =
        ⟪energyEmbedding P v, hamiltonian α P u⟫_ℂ :=
  (form α P).associatedOperator_form_identity u v

theorem hamiltonian_lower_bound (α : ℝ≥0) (P : Fock.Momentum)
    (u : (hamiltonian α P).domain) :
    -(Interaction.remainder α + 1) * ‖(u : Fock.Space)‖ ^ 2 ≤
      (⟪(u : Fock.Space), hamiltonian α P u⟫_ℂ).re :=
  (form α P).associatedOperator_lower_bound u

/-- The total form determines exactly one self-adjoint operator. -/
theorem hamiltonian_unique (α : ℝ≥0) (P : Fock.Momentum) (A : Fock.Space →ₗ.[ℂ] Fock.Space)
    (hA : (form α P).IsAssociatedWith A) : A = hamiltonian α P :=
  MathPhys.CoerciveForm.associated_unique hA (form α P).associatedOperator_isAssociatedWith

/-- The bounded resolvent at the negative coercive shift. -/
def resolvent (α : ℝ≥0) (P : Fock.Momentum) : Fock.Space →L[ℂ] Fock.Space :=
  (form α P).resolvent

theorem isResolvent (α : ℝ≥0) (P : Fock.Momentum) :
    (hamiltonian α P).IsResolvent (-(Interaction.remainder α + 1 : ℝ) : ℂ)
      (resolvent α P) := (form α P).isResolvent

end Froehlich.Fiber
