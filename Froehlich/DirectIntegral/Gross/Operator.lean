module

public import Froehlich.DirectIntegral.Free
public import Froehlich.Fiber.Gross.GraphBounds
public import Froehlich.Fiber.Gross.GraphContinuity
public import MathPhys.Analysis.Measure.L2Bounds

/-!
# The full dressed perturbation on the free graph domain

The exact full free resolvent gives complete graph coordinates. Multiplying
these coordinates by the actual continuous dressed graph field defines the
global perturbation. Its symmetry and relative bound follow by integrating
the proved fiber estimates, with the same constants. Kato–Rellich therefore
gives a self-adjoint sum on the entire global free operator domain.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace NNReal

namespace Froehlich.DirectIntegral.Gross

def graphCoordinates : DirectIntegral.freeHamiltonian.domain →ₗ[ℂ] ParticleField.Space :=
  DirectIntegral.energyForm.graphCoordinates

@[simp] theorem graphCoordinates_apply (u : DirectIntegral.freeHamiltonian.domain) :
    graphCoordinates u = DirectIntegral.freeHamiltonian u + (u : ParticleField.Space) := rfl

theorem graphEmbedding_ae (u : ParticleField.Space) : DirectIntegral.freeResolventField.toL2 u =ᵐ[volume]
    fun P => Fiber.Gross.graphEmbedding P (u P) := by
  filter_upwards [DirectIntegral.freeResolventField.toL2_apply u] with P hP
  rw [Fiber.Gross.graphEmbedding_eq]
  exact hP

theorem graphCoordinates_embedding (u : DirectIntegral.freeHamiltonian.domain) :
    DirectIntegral.freeResolventField.toL2 (graphCoordinates u) = (u : ParticleField.Space) := by
  rw [DirectIntegral.freeResolventField_toL2]
  exact DirectIntegral.energyForm.graphCoordinates_embedding u

theorem graphCoordinates_ae (u : DirectIntegral.freeHamiltonian.domain) :
    graphCoordinates u =ᵐ[volume] fun P => DirectIntegral.freeHamiltonian u P + (u : ParticleField.Space) P :=
  Lp.coeFn_add _ _

/-- Global free graph coordinates recover the actual local free-domain vectors and actions. -/
theorem graphCoordinates_input_ae (u : DirectIntegral.freeHamiltonian.domain) :
    ∀ᵐ P ∂volume,
      (Fiber.Gross.graphInput P (graphCoordinates u P) : Fock.Space) = (u : ParticleField.Space) P ∧
      Fiber.freeHamiltonian P (Fiber.Gross.graphInput P (graphCoordinates u P)) = DirectIntegral.freeHamiltonian u P := by
  have hJ := graphEmbedding_ae (graphCoordinates u)
  rw [graphCoordinates_embedding] at hJ
  filter_upwards [hJ, graphCoordinates_ae u] with P hJ hw
  refine ⟨hJ.symm, ?_⟩
  rw [Fiber.Gross.graphInput_action, ← hJ, hw, add_sub_cancel_right]

/-- Multiplication by the explicit fiber perturbation on complete free graph coordinates. -/
def dressingRestriction (α : ℝ≥0) : DirectIntegral.freeHamiltonian.domain →ₗ[ℂ] ParticleField.Space :=
  (Fiber.Gross.dressingGraphField α (Fiber.Gross.cutoff α) (Fiber.Gross.cutoff_pos α)).toL2.toLinearMap.comp
    graphCoordinates

theorem dressingRestriction_ae (α : ℝ≥0) (u : DirectIntegral.freeHamiltonian.domain) :
    dressingRestriction α u =ᵐ[volume] fun P =>
      Fiber.Gross.dressingGraph α (Fiber.Gross.cutoff α) (Fiber.Gross.cutoff_pos α) P (graphCoordinates u P) :=
  (Fiber.Gross.dressingGraphField α (Fiber.Gross.cutoff α) (Fiber.Gross.cutoff_pos α)).toL2_apply _

theorem dressingRestriction_relative_bound (α : ℝ≥0) {a : ℝ} (ha : 0 < a)
    (u : DirectIntegral.freeHamiltonian.domain) :
    ‖dressingRestriction α u‖ ≤
      (a + Fiber.Gross.dressingGraphError α (Fiber.Gross.cutoff α)) * ‖DirectIntegral.freeHamiltonian u‖ +
      Fiber.Gross.dressingRemainder α (Fiber.Gross.cutoff α) a * ‖(u : ParticleField.Space)‖ := by
  have hC := Fiber.Gross.dressingGraphError_nonneg α (Fiber.Gross.cutoff_pos α)
  apply MathPhys.L2.norm_le_add_mul_norm _ _ _ (by positivity)
    (Fiber.Gross.dressingRemainder_nonneg α (Fiber.Gross.cutoff_pos α) ha)
  filter_upwards [dressingRestriction_ae α u, graphCoordinates_input_ae u] with P hB hu
  rw [hB]
  have h := Fiber.Gross.dressingRestriction_relative_bound α (Fiber.Gross.cutoff α)
    (Fiber.Gross.cutoff_pos α) P ha (Fiber.Gross.graphInput P (graphCoordinates u P))
  change ‖Fiber.Gross.dressingGraph α (Fiber.Gross.cutoff α) (Fiber.Gross.cutoff_pos α) P
    (Fiber.Gross.graphCoordinates P (Fiber.Gross.graphInput P (graphCoordinates u P)))‖ ≤ _ at h
  simpa only [Fiber.Gross.graphCoordinates_input, hu.1, hu.2] using h

theorem dressingRestriction_symmetric (α : ℝ≥0) (u v : DirectIntegral.freeHamiltonian.domain) :
    ⟪dressingRestriction α u, (v : ParticleField.Space)⟫_ℂ =
      ⟪(u : ParticleField.Space), dressingRestriction α v⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [dressingRestriction_ae α u, dressingRestriction_ae α v,
    graphCoordinates_input_ae u, graphCoordinates_input_ae v] with P hBu hBv hu hv
  rw [hBu, hBv]
  have h := Fiber.Gross.dressingRestriction_symmetric α (Fiber.Gross.cutoff α)
    (Fiber.Gross.cutoff_pos α) P
    (Fiber.Gross.graphInput P (graphCoordinates u P)) (Fiber.Gross.graphInput P (graphCoordinates v P))
  change ⟪Fiber.Gross.dressingGraph α (Fiber.Gross.cutoff α) (Fiber.Gross.cutoff_pos α) P
      (Fiber.Gross.graphCoordinates P (Fiber.Gross.graphInput P (graphCoordinates u P))),
      (Fiber.Gross.graphInput P (graphCoordinates v P) : Fock.Space)⟫_ℂ =
    ⟪(Fiber.Gross.graphInput P (graphCoordinates u P) : Fock.Space),
      Fiber.Gross.dressingGraph α (Fiber.Gross.cutoff α) (Fiber.Gross.cutoff_pos α) P
        (Fiber.Gross.graphCoordinates P (Fiber.Gross.graphInput P (graphCoordinates v P)))⟫_ℂ at h
  simpa only [Fiber.Gross.graphCoordinates_input, hu.1, hv.1] using h

/-- The explicit integrated operator sum, on the full free domain. -/
def hamiltonian (α : ℝ≥0) : ParticleField.Space →ₗ.[ℂ] ParticleField.Space :=
  DirectIntegral.freeHamiltonian.perturb (dressingRestriction α)

@[simp] theorem hamiltonian_domain (α : ℝ≥0) :
    (hamiltonian α).domain = DirectIntegral.freeHamiltonian.domain := rfl

@[simp] theorem hamiltonian_apply (α : ℝ≥0) (u : DirectIntegral.freeHamiltonian.domain) :
    hamiltonian α u = DirectIntegral.freeHamiltonian u + dressingRestriction α u := rfl

theorem hamiltonian_isSelfAdjoint (α : ℝ≥0) : IsSelfAdjoint (hamiltonian α) := by
  apply DirectIntegral.freeHamiltonian.perturb_isSelfAdjoint DirectIntegral.freeHamiltonian_isSelfAdjoint
    (dressingRestriction α) (dressingRestriction_symmetric α)
    (a := 1 / 4 + Fiber.Gross.dressingGraphError α (Fiber.Gross.cutoff α))
    (b := Fiber.Gross.dressingRemainder α (Fiber.Gross.cutoff α) (1 / 4))
  · have h := Fiber.Gross.dressingGraphError_nonneg α (Fiber.Gross.cutoff_pos α)
    positivity
  · linarith [Fiber.Gross.cutoff_graph_small α]
  · exact Fiber.Gross.dressingRemainder_nonneg α (Fiber.Gross.cutoff_pos α) (by norm_num)
  · exact dressingRestriction_relative_bound α (by norm_num)

end Froehlich.DirectIntegral.Gross
