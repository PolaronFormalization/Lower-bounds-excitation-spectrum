module

public import Froehlich.Coupling.Coefficient
public import Froehlich.Fiber.Symbol
public import MathPhys.Analysis.Measure.Dilation
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Scaling the Fröhlich coefficients

The strong-coupling parameter is `α`. PolaronLibrary uses the signed
strength `g` in the momentum-space coefficient `g / ‖k‖`. We scale the
library momentum and cutoff by `α` and the energy by `α⁻¹ ^ 2`.

The one-phonon momentum dilation here has scale `α⁻¹` in the library's
length convention. We prove an identity in the actual one-particle space
for each finite cutoff. The uncut identity is only a pointwise formula.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open MathPhys.L2

namespace StrongCoupling.Hamiltonian

/-- Fourier normalization of the three-dimensional interaction kernel. -/
def fourierConstant : ℝ := dilationAmplitude Fock.Momentum (2 * Real.pi)

theorem fourierConstant_eq : fourierConstant = (2 * Real.pi) ^ (-(3 : ℝ) / 2) := by
  simp [fourierConstant, dilationAmplitude, Fock.Momentum]

theorem fourierConstant_pos : 0 < fourierConstant :=
  Real.rpow_pos_of_pos (mul_pos (by norm_num) Real.pi_pos) _

/-- Signed library coupling for the attractive interaction in strong-coupling units. -/
def signedCoupling (α : ℝ) : ℝ := -(Real.sqrt α * fourierConstant)

theorem signedCoupling_neg {α : ℝ} (hα : 0 < α) : signedCoupling α < 0 :=
  neg_neg_of_pos (mul_pos (Real.sqrt_pos.mpr hα) fourierConstant_pos)

theorem coupling_signedCoupling {α : ℝ} (hα : 0 ≤ α) :
    (Froehlich.coupling (signedCoupling α) : ℝ) = α * fourierConstant ^ 2 := by
  change (-(Real.sqrt α * fourierConstant)) ^ 2 = _
  rw [neg_sq, mul_pow, Real.sq_sqrt hα]

/-- Momentum dilation taking the library variables to the scaled ones. -/
def momentumDilation (α : ℝ) (hα : 0 < α) :
    Fock.OneParticleSpace ≃ₗᵢ[ℂ] Fock.OneParticleSpace :=
  dilation α⁻¹ (inv_pos.mpr hα)

theorem dilationAmplitude_inv {α : ℝ} (hα : 0 < α) :
    dilationAmplitude Fock.Momentum α⁻¹ = α * Real.sqrt α := by
  unfold dilationAmplitude
  rw [show Module.finrank ℝ Fock.Momentum = 3 from finrank_euclideanSpace_fin,
    ← Real.rpow_neg_eq_inv_rpow, show -(-(↑(3 : ℕ) : ℝ) / 2) = 1 + 1 / 2 by norm_num,
    Real.rpow_add hα, Real.rpow_one, ← Real.sqrt_eq_rpow]

theorem momentumDilation_ae (α : ℝ) (hα : 0 < α) (f : Fock.OneParticleSpace) :
    momentumDilation α hα f =ᵐ[volume]
      fun k => ((α * Real.sqrt α : ℝ) : ℂ) • f (α • k) := by
  simpa only [momentumDilation, dilationAmplitude_inv hα, inv_inv] using
    dilation_ae α⁻¹ (inv_pos.mpr hα) f

/-- Scaling the singular coefficient pointwise, including Lean's value at the origin. -/
theorem formFactor_dilation {α : ℝ} (hα : 0 < α) (k : Fock.Momentum) :
    α * Real.sqrt α * Froehlich.Signed.formFactor (signedCoupling α) (α • k) =
      -α * Froehlich.Signed.formFactor fourierConstant k := by
  unfold Froehlich.Signed.formFactor signedCoupling
  rw [norm_smul, Real.norm_of_nonneg hα.le]
  by_cases hk : ‖k‖ = 0
  · simp [hk]
  field_simp
  ring_nf
  rw [Real.sq_sqrt hα.le]
  ring

/-- Closed ultraviolet balls transform exactly, including their boundary. -/
theorem cutoffFormFactor_dilation {α : ℝ} (hα : 0 < α) (Λ : ℝ) (k : Fock.Momentum) :
    α * Real.sqrt α * Froehlich.Signed.cutoffFormFactor (signedCoupling α) (α * Λ) (α • k) =
      -α * Froehlich.Signed.cutoffFormFactor fourierConstant Λ k := by
  have hball : ‖α • k‖ ≤ α * Λ ↔ ‖k‖ ≤ Λ := by
    rw [norm_smul, Real.norm_of_nonneg hα.le, mul_le_mul_iff_right₀ hα]
  unfold Froehlich.Signed.cutoffFormFactor
  simp only [hball]
  split
  · exact formFactor_dilation hα k
  · simp

/-- The dilation acts on actual equivalence classes of the library cutoff vectors. -/
theorem momentumDilation_cutoffL2 (α : ℝ) (hα : 0 < α) (Λ : ℝ) :
    momentumDilation α hα (Froehlich.Signed.cutoffL2 (signedCoupling α) (α * Λ)) =
      ((-α : ℝ) : ℂ) • Froehlich.Signed.cutoffL2 fourierConstant Λ := by
  apply Lp.ext
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure Fock.Momentum) hα.ne'
  filter_upwards [momentumDilation_ae α hα
      (Froehlich.Signed.cutoffL2 (signedCoupling α) (α * Λ)),
    hq.ae (Froehlich.Signed.cutoffL2_ae (signedCoupling α) (α * Λ)),
    Lp.coeFn_smul ((-α : ℝ) : ℂ) (Froehlich.Signed.cutoffL2 fourierConstant Λ),
    Froehlich.Signed.cutoffL2_ae fourierConstant Λ] with k hd hk hs hv
  rw [hd, hs, Pi.smul_apply, hv]
  rw [hk, smul_eq_mul, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    cutoffFormFactor_dilation hα]

/-- Energy rescaling leaves exactly the factor `-α⁻¹` in the interaction. -/
theorem scaled_cutoffL2 (α : ℝ) (hα : 0 < α) (Λ : ℝ) :
    ((α⁻¹ ^ 2 : ℝ) : ℂ) •
      momentumDilation α hα (Froehlich.Signed.cutoffL2 (signedCoupling α) (α * Λ)) =
      ((-α⁻¹ : ℝ) : ℂ) • Froehlich.Signed.cutoffL2 fourierConstant Λ := by
  rw [momentumDilation_cutoffL2, smul_smul, ← Complex.ofReal_mul,
    show α⁻¹ ^ 2 * -α = -α⁻¹ by field_simp]

theorem sectorMomentum_smul (α : ℝ) (n : ℕ) (k : Fock.Configuration n) :
    Fock.sectorMomentum n (fun j => α • k j) = α • Fock.sectorMomentum n k := by
  rw [Fock.sectorMomentum, Fock.sectorMomentum, Finset.smul_sum]

/-- Kinetic energy is unchanged while the unscaled number symbol gains `α⁻²`. -/
theorem scaled_freeSymbol (α : ℝ) (hα : 0 < α) (P : Fock.Momentum) (n : ℕ)
    (k : Fock.Configuration n) :
    α⁻¹ ^ 2 * Froehlich.Fiber.freeSymbol (α • P) n (fun j => α • k j) =
      ‖P - Fock.sectorMomentum n k‖ ^ 2 + α⁻¹ ^ 2 * (n : ℝ) := by
  rw [Froehlich.Fiber.freeSymbol, sectorMomentum_smul, ← smul_sub, norm_smul,
    Real.norm_of_nonneg hα.le, norm_sub_rev (Fock.sectorMomentum n k) P, mul_pow,
    mul_add, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hα.ne', one_pow, one_mul]

end StrongCoupling.Hamiltonian
