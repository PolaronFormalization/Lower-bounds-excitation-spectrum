module

public import MathPhys.Analysis.Measure.Dilation
public import Mathlib.Analysis.Fourier.LpSpace

/-!
# Fourier transform in the physical convention

The unitary Fourier transform used here has kernel `exp(-i p · x)` and
normalization `(2π)^(-d/2)` in dimension `d`. It is Mathlib's L² Fourier
transform followed by normalized dilation by `2π`. The integral formula
is proved on Schwartz functions, which are dense in L².
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace FourierTransform

namespace MathPhys.L2

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Positivity of the conversion factor between the two Fourier conventions. -/
theorem fourierScale_pos : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos

/-- The phase `exp(-i p · x)` in the physical Fourier convention. -/
def fourierPhase (p x : V) : ℂ := Complex.exp ((-⟪x, p⟫_ℝ : ℂ) * Complex.I)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
@[simp] theorem fourierPhase_norm (p x : V) : ‖fourierPhase p x‖ = 1 := by
  simp [fourierPhase, Complex.norm_exp]

/-- The physically normalized Fourier transform on Hilbert-valued L². -/
def physicalFourier (V H : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    Lp H 2 (volume : Measure V) ≃ₗᵢ[ℂ] Lp H 2 (volume : Measure V) :=
  (Lp.fourierTransformₗᵢ V H).trans (dilation (2 * Real.pi) fourierScale_pos)

/-- The integral expression for the physical Fourier transform. -/
def fourierIntegral (f : V → H) (p : V) : H :=
  (dilationAmplitude V (2 * Real.pi) : ℂ) • ∫ x, fourierPhase p x • f x

/-- On Schwartz vectors, the unitary agrees almost everywhere with the physical integral. -/
theorem physicalFourier_schwartz_ae (f : SchwartzMap V H) :
    physicalFourier V H (f.toLp 2 (volume : Measure V)) =ᵐ[volume]
      fourierIntegral (f : V → H) := by
  rw [physicalFourier, LinearIsometryEquiv.trans_apply]
  have hFourier : (Lp.fourierTransformₗᵢ V H) (f.toLp 2 (volume : Measure V)) =
      (𝓕 f).toLp 2 (volume : Measure V) := SchwartzMap.toLp_fourier_eq f
  rw [hFourier]
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure V)
    (inv_ne_zero fourierScale_pos.ne')
  filter_upwards [dilation_ae (2 * Real.pi) fourierScale_pos ((𝓕 f).toLp 2),
    hq.ae ((𝓕 f).coeFn_toLp 2 (volume : Measure V))] with p hd hf
  rw [hd, hf]
  change (dilationAmplitude V (2 * Real.pi) : ℂ) •
    𝓕 (f : V → H) ((2 * Real.pi)⁻¹ • p) = fourierIntegral (f : V → H) p
  rw [Real.fourier_eq']
  unfold fourierIntegral
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by
    have he : -2 * Real.pi * ⟪x, (2 * Real.pi)⁻¹ • p⟫_ℝ = -⟪x, p⟫_ℝ := by
      rw [inner_smul_right]
      field_simp
    change Complex.exp ((↑(-2 * Real.pi * ⟪x, (2 * Real.pi)⁻¹ • p⟫_ℝ) : ℂ) * Complex.I)
      • f x = fourierPhase p x • f x
    rw [he]
    simp only [fourierPhase, Complex.ofReal_neg])

end MathPhys.L2
