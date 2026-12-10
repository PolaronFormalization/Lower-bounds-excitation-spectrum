module

public import MathPhys.QFT.Fock.Conjugation
public import StrongCoupling.Bogoliubov.DiagonalEnergy

/-!
# One-particle Bogoliubov coefficients

The spectral gap controls the normal and pairing coefficients. The trace
of the internal Hessian perturbation controls the squared Hilbert–Schmidt
norm of the pairing coefficient.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Fock MeasureTheory StrongCoupling.Pekar
open scoped ENNReal

namespace StrongCoupling.Bogoliubov

/-- Pointwise conjugation of the one-particle wave function. -/
def modeConjugation : OneParticleSpace →L⋆[ℂ] OneParticleSpace :=
  oneParticleConjugation.toLinearIsometry.toContinuousLinearMap

theorem modeConjugation_ae (f : OneParticleSpace) :
    modeConjugation f =ᵐ[volume] fun k => (starRingEnd ℂ) (f k) :=
  oneParticleConjugation_ae f

theorem modeConjugation_basis (i : Fin 3 ⊕ ℕ) :
    modeConjugation (hessianComplexBasis i) = hessianComplexBasis i := by
  rw [hessianComplexBasis_apply, hessianComplexFamily]
  apply Lp.ext
  filter_upwards [modeConjugation_ae (hessianRealFieldInclusion (hessianRealFamily i)),
    hessianRealFieldInclusion_ae (hessianRealFamily i)] with k hc hr
  rw [hc, hr, Complex.conj_ofReal]

def normalWeight (i : Fin 3 ⊕ ℕ) : ℝ :=
  ((Real.sqrt (fullModeFrequency i))⁻¹ + Real.sqrt (fullModeFrequency i)) / 2

def pairingWeight (i : Fin 3 ⊕ ℕ) : ℝ :=
  ((Real.sqrt (fullModeFrequency i))⁻¹ - Real.sqrt (fullModeFrequency i)) / 2

theorem coefficient_bounds (i : Fin 3 ⊕ ℕ) :
    0 ≤ pairingWeight i ∧ pairingWeight i ≤ normalWeight i ∧
      normalWeight i ≤ (Real.sqrt internalHessianFrequency)⁻¹ := by
  have hv := internalHessianFrequency_pos.trans_le (fullModeFrequency_ge_gap i)
  have ht := Real.sqrt_pos.mpr hv
  have hs : Real.sqrt (fullModeFrequency i) ≤ (Real.sqrt (fullModeFrequency i))⁻¹ := by
    rw [← one_div, le_div_iff₀ ht, ← pow_two, Real.sq_sqrt hv.le]
    exact fullModeFrequency_le_one i
  have hi := one_div_le_one_div_of_le (Real.sqrt_pos.mpr internalHessianFrequency_pos)
    (Real.sqrt_le_sqrt (fullModeFrequency_ge_gap i))
  simp only [one_div] at hi
  unfold pairingWeight normalWeight
  exact ⟨by linarith, by linarith, by linarith⟩

def coefficientWeights (w : Fin 3 ⊕ ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ (Real.sqrt internalHessianFrequency)⁻¹) :
    lp (fun _ : Fin 3 ⊕ ℕ => ℂ) ∞ :=
  ⟨fun i => (w i : ℂ), memℓp_infty ⟨(Real.sqrt internalHessianFrequency)⁻¹, by
    rintro _ ⟨i, rfl⟩
    change ‖(w i : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i).1]
    exact (hw i).2⟩⟩

/-- The normal coefficient A = (Θ⁻¹ + Θ)/2. -/
def normalCoefficient : OneParticleSpace →L[ℂ] OneParticleSpace :=
  hessianComplexBasis.weightedDiagonal (coefficientWeights normalWeight (fun i =>
    ⟨(coefficient_bounds i).1.trans (coefficient_bounds i).2.1, (coefficient_bounds i).2.2⟩))

/-- The pairing coefficient C = (Θ⁻¹ − Θ)/2. -/
def pairingCoefficient : OneParticleSpace →L[ℂ] OneParticleSpace :=
  hessianComplexBasis.weightedDiagonal (coefficientWeights pairingWeight (fun i =>
    ⟨(coefficient_bounds i).1, (coefficient_bounds i).2.1.trans (coefficient_bounds i).2.2⟩))

theorem normalCoefficient_basis (i : Fin 3 ⊕ ℕ) :
    normalCoefficient (hessianComplexBasis i) =
      ((((Real.sqrt (fullModeFrequency i))⁻¹ + Real.sqrt (fullModeFrequency i)) / 2 : ℝ) : ℂ) •
        hessianComplexBasis i := by
  rw [normalCoefficient, HilbertBasis.weightedDiagonal_basis]
  rfl

theorem pairingCoefficient_basis (i : Fin 3 ⊕ ℕ) :
    pairingCoefficient (hessianComplexBasis i) =
      ((((Real.sqrt (fullModeFrequency i))⁻¹ - Real.sqrt (fullModeFrequency i)) / 2 : ℝ) : ℂ) •
        hessianComplexBasis i := by
  rw [pairingCoefficient, HilbertBasis.weightedDiagonal_basis]
  rfl

theorem pairingWeight_sq_le (i : Fin 3 ⊕ ℕ) :
    pairingWeight i ^ 2 ≤ quadraticFieldWeight i / (4 * internalHessianFrequency) := by
  have hv := internalHessianFrequency_pos.trans_le (fullModeFrequency_ge_gap i)
  have ht := Real.sqrt_pos.mpr hv
  have hs := Real.sq_sqrt hv.le
  have he : pairingWeight i ^ 2 = (1 - fullModeFrequency i) ^ 2 / (4 * fullModeFrequency i) := by
    unfold pairingWeight
    have hw : (Real.sqrt (fullModeFrequency i))⁻¹ - Real.sqrt (fullModeFrequency i) =
        (1 - fullModeFrequency i) / Real.sqrt (fullModeFrequency i) := by
      rw [eq_div_iff ht.ne', sub_mul, inv_mul_cancel₀ ht.ne', ← pow_two, hs]
    rw [hw, div_pow, div_pow, hs]
    ring
  rw [he]
  have hd : 1 - fullModeFrequency i ≤ quadraticFieldWeight i := by
    cases i with
    | inl j => simp [fullModeFrequency, quadraticFieldWeight]
    | inr n => exact (internalModeFrequency_defect_bound n).2
  have hl := fullModeFrequency_le_one i
  have hg := internalHessianFrequency_pos
  exact div_le_div₀ (quadraticFieldWeight_nonneg i) (by nlinarith) (by positivity)
    (mul_le_mul_of_nonneg_left (fullModeFrequency_ge_gap i) (by norm_num))

/-- Hilbert–Schmidt summability in the full mode basis. -/
theorem pairingCoefficient_hilbertSchmidt :
    Summable (fun i => ‖pairingCoefficient (hessianComplexBasis i)‖ ^ 2) := by
  apply Summable.of_nonneg_of_le (fun i => sq_nonneg _) _ (quadraticFieldWeight_summable.div_const
    (4 * internalHessianFrequency))
  intro i
  rw [pairingCoefficient_basis, norm_smul, hessianComplexBasis.orthonormal.norm_eq_one, mul_one,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact pairingWeight_sq_le i

end StrongCoupling.Bogoliubov
