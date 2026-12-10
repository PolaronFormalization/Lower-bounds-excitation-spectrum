module

public import MathPhys.QFT.ParticleField.Basic
public import MathPhys.QFT.ParticleField.Field
public import MathPhys.QFT.Fock.WeylContinuity

/-!
# Position-dependent Weyl displacement

The full particle-field unitary acts by `W(exp(-i k·x) f)` at particle
position `x`. The construction uses strong continuity and the exact
unitary norm bound, without assuming operator-norm measurability.
Its inverse is the displacement by `-f`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace ParticleField

/-- The actual position-dependent Weyl unitary with negative plane-wave convention. -/
def weyl (f : Fock.OneParticleSpace) : Space ≃ₗᵢ[ℂ] Space :=
  MathPhys.L2.unitaryFamily (fun x => Fock.weyl (smearing f x))
    (fun u => (Fock.weyl_continuous u).comp (smearing_continuous f))

/-- Pointwise action of the position-dependent displacement on the Bochner L² class. -/
theorem weyl_ae (f : Fock.OneParticleSpace) (u : Space) :
    weyl f u =ᵐ[volume] fun x => Fock.weyl (smearing f x) (u x) :=
  MathPhys.L2.unitaryFamily_ae _ _ u

theorem weyl_inverse (f : Fock.OneParticleSpace) (u : Space) :
    weyl f (weyl (-f) u) = u := by
  apply Lp.ext
  filter_upwards [weyl_ae f (weyl (-f) u), weyl_ae (-f) u] with x hout hin
  rw [hout,hin]
  change Fock.weyl (smearing f x) (Fock.weyl (Fock.modulate (-x) (-f)) (u x)) = _
  rw [map_neg,← Fock.weyl_symm]
  exact (Fock.weyl (smearing f x)).apply_symm_apply _

/-- The inverse is the displacement by the opposite one-particle coefficient. -/
theorem weyl_symm (f : Fock.OneParticleSpace) (u : Space) :
    (weyl f).symm u = weyl (-f) u := by
  apply (weyl f).injective
  rw [LinearIsometryEquiv.apply_symm_apply,weyl_inverse]

theorem weyl_symm_ae (f : Fock.OneParticleSpace) (u : Space) :
    (weyl f).symm u =ᵐ[volume] fun x => Fock.weyl (-smearing f x) (u x) := by
  rw [weyl_symm]
  convert weyl_ae (-f) u using 1
  simp only [smearing,map_neg]

end ParticleField
