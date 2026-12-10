module

public import Froehlich.Fiber.Gross.Unitary
public import MathPhys.QFT.ParticleField.WeylLLP

/-!
# The physical Gross unitary and its LLP representation

On the electron–field Hilbert space the Gross transform acts at each
position by the actual Weyl displacement `W(-exp(-ik·x)b)`. Its LLP
image is the constant fiber Gross unitary. This defines the physical
transformation through its position action, independently of LLP.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Froehlich.Full.Position.Gross

/-- The Gross unitary in the physical position representation. -/
def unitary (α : ℝ≥0) (K : ℝ) (hK : 0 < K) :
    ParticleField.Space ≃ₗᵢ[ℂ] ParticleField.Space :=
  ParticleField.weyl (-Froehlich.Gross.coefficientL2 α K hK)

theorem unitary_ae (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (u : ParticleField.Space) :
    unitary α K hK u =ᵐ[volume] fun x =>
      Fock.weyl (ParticleField.smearing (-Froehlich.Gross.coefficientL2 α K hK) x) (u x) :=
  ParticleField.weyl_ae _ _

theorem unitary_symm (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (u : ParticleField.Space) :
    (unitary α K hK).symm u = ParticleField.weyl (Froehlich.Gross.coefficientL2 α K hK) u := by
  rw [unitary, ParticleField.weyl_symm, neg_neg]

/-- LLP identifies the independently defined full and fiber displacements. -/
theorem llp_unitary (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (u : ParticleField.Space) :
    ParticleField.llp (unitary α K hK u) =
      (Fiber.Gross.unitary α K hK : Fock.Space →L[ℂ] Fock.Space).compLp (ParticleField.llp u) :=
  ParticleField.llp_weyl _ _

end Froehlich.Full.Position.Gross
