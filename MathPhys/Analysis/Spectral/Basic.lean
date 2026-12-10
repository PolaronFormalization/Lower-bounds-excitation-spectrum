module

public import MathPhys.Analysis.Operators.Resolvent

/-!
# Spectrum of a partially defined operator

The complex resolvent set consists of spectral parameters admitting a bounded
full-domain inverse. The complex spectrum is its complement. Real versions
are obtained by restricting the spectral parameter to the real axis.
-/

@[expose] public section

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Complex parameters at which the bounded resolvent exists. -/
def complexResolventSet (A : H →ₗ.[ℂ] H) : Set ℂ :=
  {z | ∃ R : H →L[ℂ] H, A.IsResolvent z R}

/-- The complex spectrum. -/
def complexSpectrum (A : H →ₗ.[ℂ] H) : Set ℂ := A.complexResolventSetᶜ

/-- Real parameters at which the bounded resolvent exists. -/
def realResolventSet (A : H →ₗ.[ℂ] H) : Set ℝ :=
  Complex.ofReal ⁻¹' A.complexResolventSet

/-- The real spectrum. -/
def realSpectrum (A : H →ₗ.[ℂ] H) : Set ℝ := A.realResolventSetᶜ

@[simp] theorem realSpectrum_eq_preimage (A : H →ₗ.[ℂ] H) :
    A.realSpectrum = Complex.ofReal ⁻¹' A.complexSpectrum := rfl

end LinearPMap
