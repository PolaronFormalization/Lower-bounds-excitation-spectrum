module

public import Froehlich.DirectIntegral.Energy
public import Froehlich.Fiber.Free
public import MathPhys.QFT.ParticleField.Free
public import MathPhys.Analysis.Forms.EnergyResolvent
public import MathPhys.Analysis.Forms.Equivalence

/-!
# The full free Hamiltonian and its LLP decomposition

The operator associated with the integrated free energy has exactly the
almost-everywhere maximal free fiber graph. Its resolvent is the product
of the physical free-energy embedding and its adjoint. The independently
constructed physical operator `p²+N` is identified with it by the actual
free-energy LLP equivalence, including the complete domains.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace Froehlich.DirectIntegral

def freeHamiltonian : ParticleField.Space →ₗ.[ℂ] ParticleField.Space :=
  energyForm.toCoerciveForm.associatedOperator

theorem freeHamiltonian_isSelfAdjoint : IsSelfAdjoint freeHamiltonian :=
  energyForm.toCoerciveForm.associatedOperator_isSelfAdjoint

/-- The pointwise free resolvent at `-1`, in common energy coordinates. -/
def freeResolventField : MathPhys.OperatorField (volume : Measure Fock.Momentum) Fock.Space Fock.Space where
  operator P :=
    let J : Fock.Space →L[ℂ] Fock.Space := Fiber.energyEmbedding P
    J.comp J.adjoint
  measurable := by
    let J : Fock.Momentum → Fock.Space →L[ℂ] Fock.Space := Fiber.energyEmbedding
    have hJ : Continuous J := Fiber.energyEmbedding_continuous
    exact (hJ.clm_comp
      (ContinuousLinearMap.adjoint.continuous.comp hJ)).aestronglyMeasurable
  bound := 1
  bound_nonneg := zero_le_one
  norm_le := Filter.Eventually.of_forall (fun P => by
    let J : Fock.Space →L[ℂ] Fock.Space := Fiber.energyEmbedding P
    have hJ : ‖J‖ ≤ 1 := by
      apply J.opNorm_le_bound zero_le_one
      intro u
      exact (Fiber.energyEmbedding_norm_le P u).trans_eq (one_mul ‖u‖).symm
    calc
      _ ≤ ‖J‖ * ‖J.adjoint‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul hJ (by rwa [ContinuousLinearMap.adjoint.norm_map]) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _)

theorem freeResolventField_toL2 : freeResolventField.toL2 = embedding.comp embedding.adjoint := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  have ha := embeddingField.adjoint.toL2_apply u
  rw [← embeddingField.toL2_adjoint] at ha
  change embedding.adjoint u =ᵐ[volume] fun P => (Fiber.energyEmbedding P).adjoint (u P) at ha
  filter_upwards [freeResolventField.toL2_apply u,
    embedding_ae (embedding.adjoint u), ha] with P hR hJ ha
  change freeResolventField.toL2 u P = embedding (embedding.adjoint u) P
  rw [hR, hJ, ha]
  rfl

theorem freeResolventField_isResolvent : freeHamiltonian.IsResolvent (-1) freeResolventField.toL2 := by
  rw [freeResolventField_toL2]
  exact energyForm.isResolvent

/-- The maximal global free graph is exactly the square-integrable family of free fiber graphs. -/
theorem freeHamiltonian_graph_iff (u v : ParticleField.Space) :
    (u, v) ∈ freeHamiltonian.graph ↔
      ∀ᵐ P ∂volume, (u P, v P) ∈ (Fiber.freeHamiltonian P).graph := by
  rw [freeResolventField_isResolvent.graph_iff, neg_one_smul, sub_neg_eq_add,
    freeResolventField.toL2_eq_iff]
  apply Filter.eventually_congr
  filter_upwards [Lp.coeFn_add v u] with P hP
  rw [hP, Pi.add_apply]
  have h := (Fiber.freeEnergyForm P).isResolvent.graph_iff (u P) (v P)
  change (u P, v P) ∈ (Fiber.freeHamiltonian P).graph ↔
    (Fiber.energyEmbedding P) ((Fiber.energyEmbedding P).adjoint (v P - (-1 : ℂ) • u P)) = u P at h
  change (Fiber.energyEmbedding P) ((Fiber.energyEmbedding P).adjoint (v P + u P)) = u P ↔ _
  simpa only [neg_one_smul, sub_neg_eq_add, ContinuousLinearMap.comp_apply] using h.symm

end Froehlich.DirectIntegral
