module

public import Froehlich.Full.Fourier
public import Froehlich.Full.Position.Gross.Hamiltonian

/-!
# Gross transformation in electron momentum

Fourier conjugation transfers the existing physical Gross unitary and
explicit dressed operator. The conjugation and exact free-domain theorem
are then statements about the canonical cutoff-limit momentum Hamiltonian.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Froehlich.Full.Gross

open ParticleField (Space EnergySpace)
open ParticleField.Momentum

/-- Fock.Momentum realization of the physical Gross unitary. -/
def transform (α : ℝ≥0) : Space ≃ₗᵢ[ℂ] Space :=
  ((MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm.trans (Froehlich.Full.Position.Gross.transform α)).trans (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space)

/-- Fock.Momentum realization of the explicit dressed Hamiltonian. -/
def hamiltonian (α : ℝ≥0) : Space →ₗ.[ℂ] Space :=
  (Froehlich.Full.Position.Gross.hamiltonian α).unitaryConj (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space)

theorem hamiltonian_isSelfAdjoint (α : ℝ≥0) : IsSelfAdjoint (hamiltonian α) :=
  LinearPMap.unitaryConj_isSelfAdjoint _ (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space)
    (Position.Gross.hamiltonian_isSelfAdjoint α)

theorem hamiltonian_isClosed (α : ℝ≥0) : (hamiltonian α).IsClosed :=
  (hamiltonian_isSelfAdjoint α).isClosed

theorem hamiltonian_domain (α : ℝ≥0) :
    (hamiltonian α).domain = freeHamiltonian.domain := by
  rw [hamiltonian, freeHamiltonian_eq_fourier, LinearPMap.unitaryConj_domain,
    LinearPMap.unitaryConj_domain, Froehlich.Full.Position.Gross.hamiltonian_domain]

/-- The Gross unitary conjugates the full operator to the dressed operator. -/
theorem transform_hamiltonian (α : ℝ≥0) :
    (Froehlich.Full.hamiltonian α).unitaryConj (transform α) = hamiltonian α := by
  apply LinearPMap.eq_of_eq_graph
  apply Submodule.ext
  rintro ⟨u, v⟩
  rw [Froehlich.Full.hamiltonian_eq_fourier, LinearPMap.unitaryConj_graph_iff,
    LinearPMap.unitaryConj_graph_iff, hamiltonian, LinearPMap.unitaryConj_graph_iff,
    ← Froehlich.Full.Position.Gross.transform_hamiltonian, LinearPMap.unitaryConj_graph_iff]
  have h (x : Space) : (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm ((transform α).symm x) =
      (Froehlich.Full.Position.Gross.transform α).symm ((MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm x) := by
    change (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm ((MathPhys.L2.physicalFourier Fock.Momentum Fock.Space) ((Froehlich.Full.Position.Gross.transform α).symm
      ((MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm x))) = _
    exact (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm_apply_apply _
  rw [h, h]

/-- Exact interacting domain in electron momentum. -/
theorem mem_domain_iff (α : ℝ≥0) (u : Space) :
    u ∈ (Froehlich.Full.hamiltonian α).domain ↔
      transform α u ∈ freeHamiltonian.domain := by
  rw [Froehlich.Full.hamiltonian_eq_fourier, freeHamiltonian_eq_fourier]
  change (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm u ∈ (Froehlich.Full.Position.hamiltonian α).domain ↔
    (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm (transform α u) ∈ ParticleField.freeHamiltonian.domain
  rw [Froehlich.Full.Position.Gross.mem_domain_iff]
  change Froehlich.Full.Position.Gross.transform α ((MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm u) ∈
      ParticleField.freeHamiltonian.domain ↔
    (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm ((MathPhys.L2.physicalFourier Fock.Momentum Fock.Space) (Froehlich.Full.Position.Gross.transform α ((MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm u))) ∈
      ParticleField.freeHamiltonian.domain
  rw [(MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm_apply_apply]

/-- The full interacting domain is the inverse Gross image of the free domain. -/
theorem domain_eq (α : ℝ≥0) :
    (Froehlich.Full.hamiltonian α).domain =
      freeHamiltonian.domain.map (transform α).symm.toLinearMap := by
  have h := congrArg (fun A : Space →ₗ.[ℂ] Space =>
    (A.unitaryConj (transform α).symm).domain) (transform_hamiltonian α)
  simpa only [LinearPMap.unitaryConj_symm, LinearPMap.unitaryConj_domain,
    hamiltonian_domain] using h

/-- The complete dressed graph decomposes into the explicit dressed fiber graphs. -/
theorem hamiltonian_graph_iff (α : ℝ≥0) (u v : Space) :
    (u, v) ∈ (hamiltonian α).graph ↔
      ∀ᵐ P ∂volume,
        ((ParticleField.momentumShift u) P, (ParticleField.momentumShift v) P) ∈
          (Fiber.Gross.hamiltonian α P).graph := by
  rw [hamiltonian, LinearPMap.unitaryConj_graph_iff,
    Position.Gross.hamiltonian_graph_iff]
  simp only [ParticleField.llp_fourier_symm]

/-- The literal momentum shear sends the Gross unitary to its fiber action. -/
theorem transform_shift (α : ℝ≥0) (u : Space) :
    ParticleField.momentumShift (transform α u) =
      (Fiber.Gross.transform α : Fock.Space →L[ℂ] Fock.Space).compLp
        (ParticleField.momentumShift u) := by
  change ParticleField.llp ((MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm
    ((MathPhys.L2.physicalFourier Fock.Momentum Fock.Space) (Position.Gross.transform α ((MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm u)))) = _
  rw [(MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm_apply_apply, Position.Gross.llp_transform]
  rfl

end Froehlich.Full.Gross
