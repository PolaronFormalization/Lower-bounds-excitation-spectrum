module

public import Froehlich.DirectIntegral.Hamiltonian
public import Froehlich.Fiber.CutoffContinuity

/-!
# Full cutoff operators in total momentum

The actual cutoff fiber resolvents form a bounded measurable field.
Their multiplication operator has a self-adjoint inverse on its range,
which constructs the full cutoff direct integral at the common shift.
Its exact graph and domain include a global L² representative of the
fiber action. This construction is independent of particle position.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace Froehlich.DirectIntegral

theorem cutoffResolventField_injective (α : ℝ≥0) (Λ : ℝ) :
    ∀ᵐ P ∂volume, Function.Injective (Fiber.cutoffResolventField α Λ P) :=
  Filter.Eventually.of_forall (fun P => (Fiber.cutoffForm α Λ P).resolvent_injective)

theorem cutoffResolventField_adjoint (α : ℝ≥0) (Λ : ℝ) :
    ∀ᵐ P ∂volume, (Fiber.cutoffResolventField α Λ P).adjoint =
      Fiber.cutoffResolventField α Λ P :=
  Filter.Eventually.of_forall (fun P => (Fiber.cutoffForm α Λ P).resolvent_adjoint)

theorem cutoffResolventField_inverse (α : ℝ≥0) (Λ : ℝ) :
    ∀ᵐ P ∂volume, (Fiber.cutoffHamiltonian α Λ P).IsResolvent
      (-((Interaction.remainder α + 1 : ℝ) : ℂ)) (Fiber.cutoffResolventField α Λ P) := by
  apply Filter.Eventually.of_forall
  intro P
  change (Fiber.cutoffHamiltonian α Λ P).IsResolvent
    (-((Interaction.remainder α + 1 : ℝ) : ℂ)) (Fiber.cutoffResolvent α Λ P)
  simpa only [Complex.ofReal_neg] using Fiber.cutoff_isResolvent α Λ P

/-- The full cutoff Hamiltonian in total momentum coordinates. -/
def cutoffHamiltonian (α : ℝ≥0) (Λ : ℝ) : ParticleField.Space →ₗ.[ℂ] ParticleField.Space :=
  (Fiber.cutoffResolventField α Λ).directIntegral (cutoffResolventField_injective α Λ)
    (Interaction.remainder α + 1)

theorem cutoffHamiltonian_isSelfAdjoint (α : ℝ≥0) (Λ : ℝ) :
    IsSelfAdjoint (cutoffHamiltonian α Λ) :=
  (Fiber.cutoffResolventField α Λ).directIntegral_isSelfAdjoint _ _
    (cutoffResolventField_adjoint α Λ)

theorem cutoffHamiltonian_isClosed (α : ℝ≥0) (Λ : ℝ) :
    (cutoffHamiltonian α Λ).IsClosed :=
  (Fiber.cutoffResolventField α Λ).directIntegral_isClosed _ _

theorem cutoffHamiltonian_graph_iff (α : ℝ≥0) (Λ : ℝ) (u v : ParticleField.Space) :
    (u, v) ∈ (cutoffHamiltonian α Λ).graph ↔
      ∀ᵐ P ∂volume, (u P, v P) ∈ (Fiber.cutoffHamiltonian α Λ P).graph :=
  (Fiber.cutoffResolventField α Λ).directIntegral_graph_iff _ _
    (Fiber.cutoffHamiltonian α Λ) (cutoffResolventField_inverse α Λ) u v

theorem cutoffHamiltonian_domain_iff (α : ℝ≥0) (Λ : ℝ) (u : ParticleField.Space) :
    u ∈ (cutoffHamiltonian α Λ).domain ↔
      ∃ v : ParticleField.Space, ∀ᵐ P ∂volume,
        (u P, v P) ∈ (Fiber.cutoffHamiltonian α Λ P).graph :=
  (Fiber.cutoffResolventField α Λ).directIntegral_domain_iff _ _
    (Fiber.cutoffHamiltonian α Λ) (cutoffResolventField_inverse α Λ) u

/-- Multiplication by the cutoff fiber resolvents on the full Hilbert space. -/
def cutoffResolvent (α : ℝ≥0) (Λ : ℝ) : ParticleField.Space →L[ℂ] ParticleField.Space :=
  (Fiber.cutoffResolventField α Λ).toL2

theorem cutoff_isResolvent (α : ℝ≥0) (Λ : ℝ) :
    (cutoffHamiltonian α Λ).IsResolvent
      (-((Interaction.remainder α + 1 : ℝ) : ℂ)) (cutoffResolvent α Λ) :=
  (Fiber.cutoffResolventField α Λ).directIntegral_isResolvent _ _

theorem cutoffResolvent_ae (α : ℝ≥0) (Λ : ℝ) (u : ParticleField.Space) :
    cutoffResolvent α Λ u =ᵐ[volume]
      fun P => Fiber.cutoffResolvent α Λ P (u P) :=
  (Fiber.cutoffResolventField α Λ).toL2_apply u

end Froehlich.DirectIntegral
