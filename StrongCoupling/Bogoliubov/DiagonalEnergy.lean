module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import StrongCoupling.Bogoliubov.FiniteDiagonal
public import StrongCoupling.Bogoliubov.SqueezingLimit

/-!
# The diagonal energy and the one-particle frequencies

The one-particle frequency operator is the positive square root of
the complex field Hessian plus the projection onto translations.
It has frequency one on the three translation directions and the
Hessian frequencies on the internal modes. It is the canonical positive
square root of `1 - complexHessian + complexTranslationProjection`.

Once the cutoff includes the internal support of a fixed occupation,
the residual number counts precisely its translation quanta.
Only the scalar Bogoliubov correction then depends on the cutoff.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MathPhys Fock Filter
open StrongCoupling.Pekar StrongCoupling.Analysis.Spectral
open scoped Topology ENNReal

namespace StrongCoupling.Bogoliubov

/-- Extend the internal frequencies by one on each translation mode. -/
def fullModeFrequency : Fin 3 ⊕ ℕ → ℝ := Sum.elim (fun _ => 1) internalModeFrequency

theorem fullModeFrequency_ge_gap (i : Fin 3 ⊕ ℕ) :
    internalHessianFrequency ≤ fullModeFrequency i := by
  cases i with
  | inl j => exact (internalModeFrequency_lt_one 0).le
  | inr n => exact internalModeFrequency_ge_gap n

theorem fullModeFrequency_le_one (i : Fin 3 ⊕ ℕ) : fullModeFrequency i ≤ 1 := by
  cases i with
  | inl j => exact le_rfl
  | inr n => exact (internalModeFrequency_lt_one n).le

/-- Complexification of the real projection onto the three translation directions. -/
def complexTranslationProjection : OneParticleSpace →L[ℂ] OneParticleSpace :=
  complexify fieldTranslationProjection

@[simp] theorem complexTranslationProjection_translation (j : Fin 3) :
    complexTranslationProjection (hessianComplexBasis (Sum.inl j)) =
      hessianComplexBasis (Sum.inl j) := by
  simp only [hessianComplexBasis_apply, hessianComplexFamily, complexTranslationProjection,
    complexify_inclusion, hessianRealFamily, Sum.elim_inl, fieldTranslationProjection_mode]

@[simp] theorem complexTranslationProjection_internal (n : ℕ) :
    complexTranslationProjection (hessianComplexBasis (Sum.inr n)) = 0 := by
  have h : (internalHessianBasis n).val ∈ fieldTranslationProjection.ker := by
    rw [fieldTranslationProjection_kernel]
    exact (internalHessianBasis n).property
  change fieldTranslationProjection (internalHessianBasis n).val = 0 at h
  simp only [hessianComplexBasis_apply, hessianComplexFamily, complexTranslationProjection,
    complexify_inclusion, hessianRealFamily, Sum.elim_inr, h, map_zero]

/-- The operator whose second quantization supplies the occupation part of
the diagonal Hamiltonian has these eigenvalues on the full Hessian basis. -/
theorem complexHessianSquareRoot_add_translationProjection_basis (i : Fin 3 ⊕ ℕ) :
    (complexHessianSquareRoot + complexTranslationProjection) (hessianComplexBasis i) =
      (fullModeFrequency i : ℂ) • hessianComplexBasis i := by
  rw [add_apply, complexHessianSquareRoot_basis]
  cases i with
  | inl j =>
      rw [complexTranslationProjection_translation]
      simp only [hessianRootWeight, fullModeFrequency, Sum.elim_inl, Complex.ofReal_zero,
        Complex.ofReal_one, zero_smul, zero_add, one_smul]
  | inr n => rw [complexTranslationProjection_internal, add_zero]; rfl

/-- Positivity follows from the uniform lower bound on the mode frequencies. -/
theorem complexHessianSquareRoot_add_translationProjection_positive :
    (complexHessianSquareRoot + complexTranslationProjection).IsPositive := by
  have hpos (i : Fin 3 ⊕ ℕ) : 0 ≤ fullModeFrequency i :=
    internalHessianFrequency_pos.le.trans (fullModeFrequency_ge_gap i)
  let w : lp (fun _ : Fin 3 ⊕ ℕ => ℂ) ∞ :=
    ⟨fun i => (fullModeFrequency i : ℂ), memℓp_infty ⟨1, by
      rintro _ ⟨i, rfl⟩
      change ‖(fullModeFrequency i : ℂ)‖ ≤ 1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hpos i)]
      exact fullModeFrequency_le_one i⟩⟩
  have hd : complexHessianSquareRoot + complexTranslationProjection =
      hessianComplexBasis.weightedDiagonal w := by
    apply hessianComplexBasis.ext_on_hilbertBasis
    intro i
    rw [complexHessianSquareRoot_add_translationProjection_basis,
      HilbertBasis.weightedDiagonal_basis]
  rw [hd]
  exact hessianComplexBasis.weightedDiagonal_positive w fullModeFrequency (fun _ => rfl) hpos

/-- The added projection gives unit frequency on the translation kernel. -/
theorem complexHessianSquareRoot_add_translationProjection_sq :
    (complexHessianSquareRoot + complexTranslationProjection) ^ 2 =
      1 - complexHessian + complexTranslationProjection := by
  apply hessianComplexBasis.ext_on_hilbertBasis
  intro i
  rw [pow_two]
  change (complexHessianSquareRoot + complexTranslationProjection)
      ((complexHessianSquareRoot + complexTranslationProjection) (hessianComplexBasis i)) =
    hessianComplexBasis i - complexHessian (hessianComplexBasis i) +
      complexTranslationProjection (hessianComplexBasis i)
  rw [complexHessianSquareRoot_add_translationProjection_basis, map_smul,
    complexHessianSquareRoot_add_translationProjection_basis, smul_smul, ← pow_two,
    complexHessian_basis]
  cases i with
  | inl j =>
      rw [complexTranslationProjection_translation]
      simp only [fullModeFrequency, hessianEigenvalueWeight, Sum.elim_inl, Complex.ofReal_one,
        one_pow, one_smul, sub_self, zero_add]
  | inr n =>
      rw [complexTranslationProjection_internal, add_zero]
      change ((internalModeFrequency n : ℂ) ^ 2) • hessianComplexBasis (Sum.inr n) =
        hessianComplexBasis (Sum.inr n) - (internalHessianEigenvalue n : ℂ) •
          hessianComplexBasis (Sum.inr n)
      rw [← Complex.ofReal_pow, internalModeFrequency_sq, Complex.ofReal_sub,
        Complex.ofReal_one, sub_smul, one_smul]

/-- The continuous functional calculus square root for a bounded operator
on a complex Hilbert space. This fixes the real scalar action via the
Hilbert space structure before specializing to the concrete L² carrier. -/
abbrev hilbertSpaceSqrt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) : H →L[ℂ] H :=
  CFC.sqrt A

private theorem hilbertSpaceSqrt_unique {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A B : H →L[ℂ] H}
    (hs : B * B = A) (hp : 0 ≤ B) : hilbertSpaceSqrt A = B :=
  CFC.sqrt_unique hs hp

/-- The one-particle operator in the diagonal Hamiltonian agrees with the
canonical positive square root from the continuous functional calculus. -/
theorem sqrt_sub_complexHessian_add_translationProjection :
    hilbertSpaceSqrt (1 - complexHessian + complexTranslationProjection) =
      complexHessianSquareRoot + complexTranslationProjection := by
  apply hilbertSpaceSqrt_unique
  · rw [← pow_two, complexHessianSquareRoot_add_translationProjection_sq]
  · exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
      complexHessianSquareRoot_add_translationProjection_positive

/-- In particular, the cutoff limit uses the eigenvalues of the canonical
square root of the translation-corrected Hessian. -/
theorem sqrt_sub_complexHessian_add_translationProjection_basis (i : Fin 3 ⊕ ℕ) :
    (hilbertSpaceSqrt (1 - complexHessian + complexTranslationProjection)) (hessianComplexBasis i) =
      (fullModeFrequency i : ℂ) • hessianComplexBasis i := by
  rw [sqrt_sub_complexHessian_add_translationProjection,
    complexHessianSquareRoot_add_translationProjection_basis]

/-- The common shift and the sum of all occupied one-particle frequencies. -/
def diagonalEnergy (m : (Fin 3 ⊕ ℕ) →₀ ℕ) : ℝ :=
  bogoliubovCorrection + 3 / 2 + m.sum (fun i k => fullModeFrequency i * k)

theorem diagonalEnergy_sumElim (p : Fin 3 →₀ ℕ) (q : Occupation) :
    diagonalEnergy (p.sumElim q) =
      bogoliubovCorrection + 3 / 2 + occupationEnergy q + (p.sum (fun _ k => k) : ℕ) := by
  rw [diagonalEnergy, Finsupp.sum_sumElim]
  simp only [Function.comp_apply, fullModeFrequency, Sum.elim_inl, Sum.elim_inr, one_mul,
    occupationEnergy, Finsupp.sum, Nat.cast_sum]
  ring

/-- For a cutoff containing all occupied internal modes the residual occupation
is supported on translations. -/
theorem residualOccupation_sumElim (M : ℕ) (p : Fin 3 →₀ ℕ) (q : Occupation)
    (hq : q.support ⊆ Finset.range M) :
    residualOccupation M (p.sumElim q) = p.sumElim (0 : Occupation) := by
  ext (j | n)
  · rfl
  · rw [residualOccupation_internal, Finsupp.sumElim_inr, Finsupp.sumElim_inr,
      Finsupp.zero_apply]
    apply Finsupp.notMem_support_iff.mp
    intro h
    exact (Nat.not_lt_of_le (Nat.le_add_right M n)) (Finset.mem_range.mp (hq h))

/-- The finite diagonal weights converge on each full occupation. -/
theorem finiteDiagonalWeight_tendsto (m : (Fin 3 ⊕ ℕ) →₀ ℕ) :
    Tendsto (fun M => finiteModeDiagonalWeight (finiteModeCoupling M)
      (fun i => m (Sum.inr i.val), residualOccupation M m)) atTop (𝓝 (diagonalEnergy m)) := by
  obtain ⟨⟨p, q⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective m
  rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, diagonalEnergy_sumElim]
  have hqs : ∀ᶠ M in atTop, ∀ n ∈ q.support, n < M :=
    q.support.eventually_all.mpr (fun n _ => eventually_gt_atTop n)
  apply ((finiteBogoliubovCorrection_tendsto.add_const (occupationEnergy q)).add_const
    ((p.sum (fun _ k => k) : ℕ) : ℝ)).congr'
  filter_upwards [hqs] with M hM
  have hq : q.support ⊆ Finset.range M := fun n hn => Finset.mem_range.mpr (hM n hn)
  rw [finiteDiagonalWeight_eq]
  simp only [Finsupp.sumElim_inr, finiteOccupationExtension_restrict M q hq,
    residualOccupation_sumElim M p q hq, Finsupp.sum_sumElim, Function.comp_def]
  simp

end StrongCoupling.Bogoliubov

end
