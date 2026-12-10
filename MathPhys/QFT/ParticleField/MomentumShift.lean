module

public import MathPhys.QFT.ParticleField.JointCoordinates
public import MathPhys.QFT.ParticleField.LLP

/-!
# LLP as a momentum shear

In particle momentum coordinates, the Lee–Low–Pines transformation is the
unitary shear `uₙ(P,k) = uₙ(P-Σkᵢ,k)`. This is proved on the complete L²
spaces by the physical Fourier modulation identity and the Fubini
unitary. The result identifies the previously constructed LLP unitary
with the actual measure-preserving change of joint momentum variables.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace ParticleField

/-- The LLP transformation expressed between particle and total momentum coordinates. -/
def momentumShift : Space ≃ₗᵢ[ℂ] Space :=
  (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm.trans llp

theorem momentumShift_apply (u : Space) : momentumShift u =
    MathPhys.L2.physicalFourier Fock.Momentum Fock.Space
      (gauge ((MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm u)) := rfl

theorem llp_fourier_symm (u : Space) :
    llp ((MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).symm u) = momentumShift u := rfl

/-- The momentum-coordinate LLP map is exactly the joint sector shear. -/
theorem jointSector_momentumShift (n : ℕ) (u : Space) :
    jointSector n (momentumShift u) = MathPhys.L2.shear (Fock.sectorMeasure n)
      (Fock.sectorMomentum n) (Fock.sectorMomentum_measurable n) (jointSector n u) := by
  rw [momentumShift_apply, jointSector_fourier, jointSector_gauge,
    MathPhys.L2.partialFourier_modulationProduct, ← jointSector_fourier,
    LinearIsometryEquiv.apply_symm_apply]

/-- Literal action on the joint momentum representative, including the scalar vacuum sector. -/
theorem momentumShift_ae (n : ℕ) (u : Space) :
    jointSector n (momentumShift u) =ᵐ[volume.prod (Fock.sectorMeasure n)]
      fun p => jointSector n u (p.1 - Fock.sectorMomentum n p.2, p.2) := by
  rw [jointSector_momentumShift]
  exact MathPhys.L2.shear_ae _ _ _ _

end ParticleField
