module

public import Froehlich.Full.Fourier
public import Froehlich.Fiber.Characterization
public import MathPhys.QFT.ParticleField.MomentumShift

/-!
# Decomposition of the momentum-space Hamiltonian

In electron momentum the LLP transformation is the shear
`(P,k) ↦ (P-Σk,k)`. Its operator relation is separate from the construction
of the full and fiber cutoff-limit forms. The graph statement identifies
the full operator with the actual fiber family, including a global
square-integrable representative of the fiber action.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Froehlich.Decomposition

open ParticleField (Space EnergySpace)
open ParticleField.Momentum

/-- The electron-momentum Hamiltonian is conjugate to the direct integral. -/
theorem llp_hamiltonian (α : ℝ≥0) :
    (Full.hamiltonian α).unitaryConj ParticleField.momentumShift =
      DirectIntegral.hamiltonian α := by
  apply LinearPMap.eq_of_eq_graph
  apply Submodule.ext
  rintro ⟨u, v⟩
  rw [Full.hamiltonian_eq_fourier, LinearPMap.unitaryConj_graph_iff,
    LinearPMap.unitaryConj_graph_iff, ← Full.Position.llp_hamiltonian,
    LinearPMap.unitaryConj_graph_iff]
  have h (x : Space) : (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm (ParticleField.momentumShift.symm x) =
      ParticleField.llp.symm x := by
    change (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm ((MathPhys.L2.physicalFourier Fock.Momentum Fock.Space) (ParticleField.llp.symm x)) = _
    exact (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm_apply_apply _
  rw [h, h]

/-- The complete full graph in terms of the independently defined cutoff-limit fibers. -/
theorem hamiltonian_graph_iff (α : ℝ≥0) (u v : Space) :
    (u, v) ∈ (Full.hamiltonian α).graph ↔
      ∀ᵐ P ∂volume,
        ((ParticleField.momentumShift u) P, (ParticleField.momentumShift v) P) ∈
          (Fiber.hamiltonian α P).graph := by
  rw [Full.hamiltonian_eq_fourier, LinearPMap.unitaryConj_graph_iff,
    Full.Position.hamiltonian_graph_iff]
  simp only [ParticleField.llp_fourier_symm]

/-- The exact global domain: almost-everywhere fiber actions have one L² output. -/
theorem hamiltonian_domain_iff (α : ℝ≥0) (u : Space) :
    u ∈ (Full.hamiltonian α).domain ↔
      ∃ v : Space, ∀ᵐ P ∂volume,
        ((ParticleField.momentumShift u) P, v P) ∈
          (Fiber.hamiltonian α P).graph := by
  rw [Full.hamiltonian_eq_fourier]
  change (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm u ∈ (Full.Position.hamiltonian α).domain ↔ _
  simp only [Full.Position.hamiltonian_domain_iff, ParticleField.llp_fourier_symm]

/-- The canonical full Hamiltonian is inverse LLP transport of the direct integral. -/
theorem hamiltonian_eq_llp (α : ℝ≥0) :
    Full.hamiltonian α =
      (DirectIntegral.hamiltonian α).unitaryConj ParticleField.momentumShift.symm := by
  rw [← llp_hamiltonian, LinearPMap.unitaryConj_symm]

/-- Equality of the complete operator domains under the actual momentum shear. -/
theorem hamiltonian_domain (α : ℝ≥0) :
    (Full.hamiltonian α).domain =
      (DirectIntegral.hamiltonian α).domain.comap ParticleField.momentumShift.toLinearMap := by
  rw [hamiltonian_eq_llp]
  rfl

/-- The full action agrees with the fiber action almost everywhere. -/
theorem hamiltonian_ae (α : ℝ≥0) (u : (Full.hamiltonian α).domain) :
    ∀ᵐ P ∂volume,
      ((ParticleField.momentumShift (u : Space)) P,
        (ParticleField.momentumShift (Full.hamiltonian α u)) P) ∈
          (Fiber.hamiltonian α P).graph :=
  (hamiltonian_graph_iff α _ _).mp ((Full.hamiltonian α).mem_graph u)

/-- The bounded full resolvent is the LLP transport of the fiber resolvents. -/
theorem resolvent_eq_llp (α : ℝ≥0) :
    Full.resolvent α =
      (DirectIntegral.resolvent α).unitaryConj ParticleField.momentumShift.symm := by
  apply (Full.isResolvent α).unique
  rw [hamiltonian_eq_llp]
  exact (DirectIntegral.isResolvent α).unitaryConj ParticleField.momentumShift.symm

end Froehlich.Decomposition
