module

public import Froehlich.Fiber.Continuity
public import MathPhys.Analysis.Operators.DirectIntegral

/-!
# The full Hamiltonian in total momentum coordinates

The continuous, uniformly bounded fiber resolvents define a multiplication
operator on `L²(ℝ³; Fock)`. Its inverse, minus the common coercive shift,
is the full Fröhlich Hamiltonian in the total momentum representation.

Its graph consists exactly of the almost-everywhere fiber graphs. The
domain characterization includes a global L² representative of the fiber
action, and therefore includes the required integrability condition.
The position representation is constructed in `Full.Position.Hamiltonian`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace Froehlich.DirectIntegral

theorem resolventField_injective (α : ℝ≥0) :
    ∀ᵐ P ∂volume, Function.Injective (Fiber.resolventField α P) :=
  Filter.Eventually.of_forall (fun P => (Fiber.form α P).resolvent_injective)

theorem resolventField_adjoint (α : ℝ≥0) :
    ∀ᵐ P ∂volume, (Fiber.resolventField α P).adjoint = Fiber.resolventField α P :=
  Filter.Eventually.of_forall (fun P => (Fiber.form α P).resolvent_adjoint)

theorem resolventField_inverse (α : ℝ≥0) :
    ∀ᵐ P ∂volume, (Fiber.hamiltonian α P).IsResolvent
      (-((Interaction.remainder α + 1 : ℝ) : ℂ)) (Fiber.resolventField α P) := by
  apply Filter.Eventually.of_forall
  intro P
  change (Fiber.hamiltonian α P).IsResolvent
    (-((Interaction.remainder α + 1 : ℝ) : ℂ)) (Fiber.resolvent α P)
  simpa only [Complex.ofReal_neg] using Fiber.isResolvent α P

/-- The full Hamiltonian in the total momentum representation. -/
def hamiltonian (α : ℝ≥0) : ParticleField.Space →ₗ.[ℂ] ParticleField.Space :=
  (Fiber.resolventField α).directIntegral (resolventField_injective α)
    (Interaction.remainder α + 1)

theorem hamiltonian_isSelfAdjoint (α : ℝ≥0) :
    IsSelfAdjoint (hamiltonian α) :=
  (Fiber.resolventField α).directIntegral_isSelfAdjoint _ _ (resolventField_adjoint α)

theorem hamiltonian_isClosed (α : ℝ≥0) :
    (hamiltonian α).IsClosed :=
  (Fiber.resolventField α).directIntegral_isClosed _ _

/-- Exact direct-integral graph, including the L² condition on both coordinates. -/
theorem hamiltonian_graph_iff (α : ℝ≥0) (u v : ParticleField.Space) :
    (u, v) ∈ (hamiltonian α).graph ↔
      ∀ᵐ P ∂volume, (u P, v P) ∈ (Fiber.hamiltonian α P).graph :=
  (Fiber.resolventField α).directIntegral_graph_iff _ _
    (Fiber.hamiltonian α) (resolventField_inverse α) u v

/-- The fiber action must have a square-integrable representative. -/
theorem hamiltonian_domain_iff (α : ℝ≥0) (u : ParticleField.Space) :
    u ∈ (hamiltonian α).domain ↔
      ∃ v : ParticleField.Space, ∀ᵐ P ∂volume, (u P, v P) ∈ (Fiber.hamiltonian α P).graph :=
  (Fiber.resolventField α).directIntegral_domain_iff _ _
    (Fiber.hamiltonian α) (resolventField_inverse α) u

theorem hamiltonian_ae (α : ℝ≥0) (u : (hamiltonian α).domain) :
    ∀ᵐ P ∂volume, ((u : ParticleField.Space) P, (hamiltonian α u) P) ∈
      (Fiber.hamiltonian α P).graph :=
  (hamiltonian_graph_iff α _ _).mp ((hamiltonian α).mem_graph u)

theorem hamiltonian_lower_bound (α : ℝ≥0)
    (u : (hamiltonian α).domain) :
    -(Interaction.remainder α + 1) * ‖(u : ParticleField.Space)‖ ^ 2 ≤
      (⟪(u : ParticleField.Space), hamiltonian α u⟫_ℂ).re :=
  (Fiber.resolventField α).directIntegral_lower_bound _ _ (resolventField_adjoint α)
    (Filter.Eventually.of_forall (fun P => (Fiber.form α P).resolvent_nonneg)) u

/-- Multiplication by the fiber resolvents on the full total momentum space. -/
def resolvent (α : ℝ≥0) : ParticleField.Space →L[ℂ] ParticleField.Space :=
  (Fiber.resolventField α).toL2

theorem isResolvent (α : ℝ≥0) :
    (hamiltonian α).IsResolvent
      (-((Interaction.remainder α + 1 : ℝ) : ℂ)) (resolvent α) :=
  (Fiber.resolventField α).directIntegral_isResolvent _ _

theorem resolvent_ae (α : ℝ≥0) (u : ParticleField.Space) :
    resolvent α u =ᵐ[volume] fun P => Fiber.resolvent α P (u P) :=
  (Fiber.resolventField α).toL2_apply u

end Froehlich.DirectIntegral
