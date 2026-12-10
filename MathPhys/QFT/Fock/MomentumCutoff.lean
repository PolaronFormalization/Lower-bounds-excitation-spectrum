module

public import MathPhys.QFT.Fock.Configuration
public import MathPhys.Analysis.Measure.Multiplier

/-!
# Momentum multiplication on compactly supported smearing vectors

Multiplying a one-particle wavefunction by a momentum coordinate is
bounded after restricting that coordinate multiplier to a finite ball.
For a vector already supported in the ball, the resulting L² vector
agrees almost everywhere with the uncut momentum product.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace Fock

def cutoffCoordinate (j : Fin 3) (R : ℝ) (k : Momentum) : ℂ :=
  if ‖k‖ ≤ R then (k j : ℂ) else 0

theorem cutoffCoordinate_measurable (j : Fin 3) (R : ℝ) :
    Measurable (cutoffCoordinate j R) :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const)
    (Complex.continuous_ofReal.measurable.comp
      (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) j).measurable)
    measurable_const

theorem cutoffCoordinate_bound (j : Fin 3) (R : ℝ) (k : Momentum) :
    ‖cutoffCoordinate j R k‖ ≤ max R 0 := by
  by_cases hk : ‖k‖ ≤ R
  · simp only [cutoffCoordinate, ite_eq_left hk, Complex.norm_real]
    exact (PiLp.norm_apply_le k j).trans (hk.trans (le_max_left R 0))
  · simp only [cutoffCoordinate, ite_eq_right hk, norm_zero]
    exact le_max_right R 0

/-- Bounded multiplication by a cutoff momentum coordinate. -/
def momentumCutoff (j : Fin 3) (R : ℝ) : OneParticleSpace →L[ℂ] OneParticleSpace :=
  MathPhys.L2.boundedMultiplier (cutoffCoordinate j R) (cutoffCoordinate_measurable j R)
    (Filter.Eventually.of_forall (cutoffCoordinate_bound j R))

/-- On a supported vector the cutoff multiplier is the actual momentum product. -/
theorem momentumCutoff_ae (j : Fin 3) (R : ℝ) (f : OneParticleSpace)
    (hf : ∀ᵐ k ∂volume, R < ‖k‖ → f k = 0) :
    momentumCutoff j R f =ᵐ[volume] fun k => (k j : ℂ) * f k := by
  filter_upwards [MathPhys.L2.boundedMultiplier_ae (cutoffCoordinate j R)
    (cutoffCoordinate_measurable j R)
    (Filter.Eventually.of_forall (cutoffCoordinate_bound j R)) f, hf] with k hk hs
  change cutoffCoordinate j R k • f k = momentumCutoff j R f k at hk
  rw [← hk]
  by_cases h : ‖k‖ ≤ R
  · simp [cutoffCoordinate, h]
  · simp [cutoffCoordinate, h, hs (lt_of_not_ge h)]

end Fock
