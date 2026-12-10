module

public import Froehlich.Decomposition.Hamiltonian

/-!
# LLP decomposition before removing the cutoff

The full and fiber cutoff operators are constructed from their respective
ordinary field forms. The momentum shear identifies their entire graphs,
operator domains and bounded resolvents.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Froehlich.Decomposition

open ParticleField (Space EnergySpace)
open ParticleField.Momentum

/-- LLP equality of the separately constructed finite-cutoff operators. -/
theorem llp_cutoffHamiltonian (α : ℝ≥0) (Λ : ℝ) :
    (Full.cutoffHamiltonian α Λ).unitaryConj ParticleField.momentumShift =
      DirectIntegral.cutoffHamiltonian α Λ := by
  apply LinearPMap.eq_of_eq_graph
  apply Submodule.ext
  rintro ⟨u, v⟩
  rw [Full.cutoffHamiltonian_eq_fourier, LinearPMap.unitaryConj_graph_iff,
    LinearPMap.unitaryConj_graph_iff, ← Full.Position.llp_cutoffHamiltonian,
    LinearPMap.unitaryConj_graph_iff]
  have h (x : Space) : (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm (ParticleField.momentumShift.symm x) =
      ParticleField.llp.symm x := by
    change (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm ((MathPhys.L2.physicalFourier Fock.Momentum Fock.Space) (ParticleField.llp.symm x)) = _
    exact (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm_apply_apply _
  rw [h, h]

theorem cutoffHamiltonian_graph_iff (α : ℝ≥0) (Λ : ℝ) (u v : Space) :
    (u, v) ∈ (Full.cutoffHamiltonian α Λ).graph ↔
      ∀ᵐ P ∂volume,
        ((ParticleField.momentumShift u) P, (ParticleField.momentumShift v) P) ∈
          (Fiber.cutoffHamiltonian α Λ P).graph := by
  rw [Full.cutoffHamiltonian_eq_fourier, LinearPMap.unitaryConj_graph_iff,
    Full.Position.cutoffHamiltonian_graph_iff]
  simp only [ParticleField.llp_fourier_symm]

/-- The graph criterion includes a single global square-integrable output. -/
theorem cutoffHamiltonian_domain_iff (α : ℝ≥0) (Λ : ℝ) (u : Space) :
    u ∈ (Full.cutoffHamiltonian α Λ).domain ↔
      ∃ v : Space, ∀ᵐ P ∂volume,
        ((ParticleField.momentumShift u) P, v P) ∈
          (Fiber.cutoffHamiltonian α Λ P).graph := by
  rw [Full.cutoffHamiltonian_eq_fourier]
  change (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm u ∈ (Full.Position.cutoffHamiltonian α Λ).domain ↔ _
  simp only [Full.Position.cutoffHamiltonian_domain_iff, ParticleField.llp_fourier_symm]

theorem cutoffHamiltonian_eq_llp (α : ℝ≥0) (Λ : ℝ) :
    Full.cutoffHamiltonian α Λ =
      (DirectIntegral.cutoffHamiltonian α Λ).unitaryConj ParticleField.momentumShift.symm := by
  rw [← llp_cutoffHamiltonian, LinearPMap.unitaryConj_symm]

theorem cutoffResolvent_eq_llp (α : ℝ≥0) (Λ : ℝ) :
    Full.cutoffResolvent α Λ =
      (DirectIntegral.cutoffResolvent α Λ).unitaryConj ParticleField.momentumShift.symm := by
  apply (Full.cutoff_isResolvent α Λ).unique
  rw [cutoffHamiltonian_eq_llp]
  exact (DirectIntegral.cutoff_isResolvent α Λ).unitaryConj ParticleField.momentumShift.symm

end Froehlich.Decomposition
