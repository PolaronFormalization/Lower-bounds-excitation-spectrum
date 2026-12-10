module

public import Froehlich.FormFactor.Integrability
public import MathPhys.QFT.Fock.Reflection

/-!
# Reflection of the cutoff interaction coefficient

The canonical radial form factor and its radial ultraviolet cutoff are
even. Their actual L² classes are therefore fixed by one-particle momentum
reflection, for every real cutoff radius.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Froehlich

theorem cutoffL2_reflection (α : ℝ≥0) (Λ : ℝ) :
    Fock.oneParticleReflection (cutoffL2 α Λ) = cutoffL2 α Λ := by
  apply Lp.ext
  filter_upwards [Fock.oneParticleReflection_ae (cutoffL2 α Λ),
    Fock.momentumReflection_preserving.quasiMeasurePreserving.ae (cutoffL2_ae α Λ),
    cutoffL2_ae α Λ] with k hr hn hk
  rw [hr, hn, hk, cutoffFormFactor_even]

end Froehlich
