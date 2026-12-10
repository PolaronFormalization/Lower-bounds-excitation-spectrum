module

public import Froehlich.Full.Position.Hamiltonian
public import Froehlich.DirectIntegral.Cutoff

/-!
# Full ultraviolet cutoff Hamiltonians

The physical cutoff form defines the full cutoff Hamiltonian independently
of the fibers. Equality of the physical and integrated forms proves its
LLP decomposition, including the exact operator graph and domain with a
global L² action. All cutoffs have the same real resolvent parameter as
the singular model. Convergence is proved in `Full.Position.CutoffLimit`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace Froehlich.Full.Position

/-- The full cutoff Hamiltonian in the particle-position representation. -/
def cutoffHamiltonian (α : ℝ≥0) (Λ : ℝ) : ParticleField.Space →ₗ.[ℂ] ParticleField.Space :=
  (cutoffForm α Λ).associatedOperator

theorem cutoffHamiltonian_isSelfAdjoint (α : ℝ≥0) (Λ : ℝ) :
    IsSelfAdjoint (cutoffHamiltonian α Λ) :=
  (cutoffForm α Λ).associatedOperator_isSelfAdjoint

theorem cutoffHamiltonian_isClosed (α : ℝ≥0) (Λ : ℝ) :
    (cutoffHamiltonian α Λ).IsClosed :=
  (cutoffForm α Λ).associatedOperator_isClosed

theorem llp_cutoffHamiltonian (α : ℝ≥0) (Λ : ℝ) :
    (cutoffHamiltonian α Λ).unitaryConj ParticleField.llp =
      DirectIntegral.cutoffHamiltonian α Λ := by
  rw [← DirectIntegral.cutoffForm_associatedOperator]
  exact (cutoffForm α Λ).associatedOperator_unitaryConj_eq (DirectIntegral.cutoffForm α Λ)
    Decomposition.energyLLP.toLinearEquiv ParticleField.llp
    (fun u => Decomposition.energyLLP_embedding u) (fun u v => (cutoffForm_llp α Λ u v).symm)

theorem cutoffHamiltonian_eq_llp (α : ℝ≥0) (Λ : ℝ) :
    cutoffHamiltonian α Λ =
      (DirectIntegral.cutoffHamiltonian α Λ).unitaryConj ParticleField.llp.symm := by
  rw [← llp_cutoffHamiltonian, LinearPMap.unitaryConj_symm]

/-- The full cutoff graph includes the exact action and both L² conditions. -/
theorem cutoffHamiltonian_graph_iff (α : ℝ≥0) (Λ : ℝ) (u v : ParticleField.Space) :
    (u, v) ∈ (cutoffHamiltonian α Λ).graph ↔
      ∀ᵐ P ∂volume, ((ParticleField.llp u) P, (ParticleField.llp v) P) ∈
        (Fiber.cutoffHamiltonian α Λ P).graph := by
  rw [cutoffHamiltonian_eq_llp, LinearPMap.unitaryConj_graph_iff]
  exact DirectIntegral.cutoffHamiltonian_graph_iff α Λ _ _

theorem cutoffHamiltonian_domain (α : ℝ≥0) (Λ : ℝ) :
    (cutoffHamiltonian α Λ).domain =
      (DirectIntegral.cutoffHamiltonian α Λ).domain.comap ParticleField.llp.toLinearMap := by
  rw [cutoffHamiltonian_eq_llp]
  rfl

theorem cutoffHamiltonian_domain_iff (α : ℝ≥0) (Λ : ℝ) (u : ParticleField.Space) :
    u ∈ (cutoffHamiltonian α Λ).domain ↔
      ∃ v : ParticleField.Space, ∀ᵐ P ∂volume,
        ((ParticleField.llp u) P, v P) ∈ (Fiber.cutoffHamiltonian α Λ P).graph := by
  rw [cutoffHamiltonian_domain]
  change ParticleField.llp u ∈ (DirectIntegral.cutoffHamiltonian α Λ).domain ↔ _
  exact DirectIntegral.cutoffHamiltonian_domain_iff α Λ _

/-- The full cutoff resolvent in particle position. -/
def cutoffResolvent (α : ℝ≥0) (Λ : ℝ) : ParticleField.Space →L[ℂ] ParticleField.Space :=
  (cutoffForm α Λ).resolvent

theorem cutoff_isResolvent (α : ℝ≥0) (Λ : ℝ) :
    (cutoffHamiltonian α Λ).IsResolvent
      (-((Interaction.remainder α + 1 : ℝ) : ℂ)) (cutoffResolvent α Λ) :=
  (cutoffForm α Λ).isResolvent

theorem cutoffResolvent_eq_llp (α : ℝ≥0) (Λ : ℝ) :
    cutoffResolvent α Λ =
      (DirectIntegral.cutoffResolvent α Λ).unitaryConj ParticleField.llp.symm := by
  apply (cutoff_isResolvent α Λ).unique
  rw [cutoffHamiltonian_eq_llp]
  exact (DirectIntegral.cutoff_isResolvent α Λ).unitaryConj ParticleField.llp.symm

end Froehlich.Full.Position
