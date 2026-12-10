module

public import Froehlich.FormFactor.Integrability
public import MathPhys.QFT.Fock.Conjugation

/-!
# Reality of the cutoff interaction coefficient

The canonical cutoff form factor is real-valued. Its actual one-particle
L² class is therefore fixed by scalar conjugation.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Froehlich

theorem cutoffL2_conjugation (α : ℝ≥0) (Λ : ℝ) :
    Fock.oneParticleConjugation (cutoffL2 α Λ) = cutoffL2 α Λ := by
  apply Lp.ext
  filter_upwards [Fock.oneParticleConjugation_ae (cutoffL2 α Λ), cutoffL2_ae α Λ] with k hc hk
  rw [hc, hk, Complex.conj_ofReal]

end Froehlich
