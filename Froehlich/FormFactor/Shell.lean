module

public import Froehlich.FormFactor.TailVector

/-!
# Vector coefficients on an ultraviolet shell

Subtracting two vector tails gives the square-integrable coefficients
supported on `R < ‖k‖ ≤ Λ`. Their momentum contraction is exactly the
difference of the two closed-ball Fröhlich cutoffs. This identity fixes
both the boundary convention and the sign in the interaction commutator.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Froehlich

/-- A vector coefficient between two positive ultraviolet cutoffs. -/
def shellVector (α : ℝ≥0) (R Λ : ℝ) (hR : 0 < R) (hΛ : 0 < Λ)
    (j : Fin 3) : Fock.OneParticleSpace := tailVector α R hR j - tailVector α Λ hΛ j

/-- The pointwise representative of a vector shell. -/
def shellVectorFunction (α : ℝ≥0) (R Λ : ℝ) (j : Fin 3) (k : Fock.Momentum) : ℂ :=
  tailVectorFunction α R j k - tailVectorFunction α Λ j k

theorem shellVector_ae (α : ℝ≥0) (R Λ : ℝ) (hR : 0 < R) (hΛ : 0 < Λ)
    (j : Fin 3) : shellVector α R Λ hR hΛ j =ᵐ[volume]
      shellVectorFunction α R Λ j := by
  filter_upwards [Lp.coeFn_sub (tailVector α R hR j) (tailVector α Λ hΛ j),
    tailVector_ae α R hR j, tailVector_ae α Λ hΛ j] with k hk hRk hΛk
  exact hk.trans (congrArg₂ (· - ·) hRk hΛk)

theorem shellVectorFunction_eq (α : ℝ≥0) (R Λ : ℝ) (hRΛ : R ≤ Λ)
    (j : Fin 3) (k : Fock.Momentum) :
    shellVectorFunction α R Λ j k =
      if R < ‖k‖ ∧ ‖k‖ ≤ Λ then
        ((Real.sqrt (α : ℝ) * k j / ‖k‖ ^ 3 : ℝ) : ℂ) else 0 := by
  by_cases hkR : R < ‖k‖ <;> by_cases hkΛ : Λ < ‖k‖
  · simp [shellVectorFunction, tailVectorFunction_eq, hkR, hkΛ, not_le.mpr hkΛ]
  · simp [shellVectorFunction, tailVectorFunction_eq, hkR, hkΛ, le_of_not_gt hkΛ]
  · exact False.elim (hkR (hRΛ.trans_lt hkΛ))
  · simp [shellVectorFunction, tailVectorFunction_eq, hkR, hkΛ]

theorem shellVector_momentum_sum (α : ℝ≥0) (R Λ : ℝ) (hR : 0 < R)
    (hΛ : 0 < Λ) (k : Fock.Momentum) :
    (∑ j : Fin 3, (k j : ℂ) * shellVectorFunction α R Λ j k) =
      (cutoffFormFactor α Λ k : ℂ) - (cutoffFormFactor α R k : ℂ) := by
  simp only [shellVectorFunction, mul_sub, Finset.sum_sub_distrib,
    tailVector_momentum_sum α R hR, tailVector_momentum_sum α Λ hΛ]
  ring

theorem shellVector_supported (α : ℝ≥0) (R Λ : ℝ) (hR : 0 < R) (hΛ : 0 < Λ)
    (hRΛ : R ≤ Λ) (j : Fin 3) :
    ∀ᵐ k ∂volume, Λ < ‖k‖ → shellVector α R Λ hR hΛ j k = 0 := by
  filter_upwards [shellVector_ae α R Λ hR hΛ j] with k hk
  intro h
  rw [hk, shellVectorFunction_eq α R Λ hRΛ]
  simp [not_le.mpr h]

/-- Every finite shell is dominated by the radial tail at its inner radius. -/
theorem shellVector_norm_le (α : ℝ≥0) (R Λ : ℝ) (hR : 0 < R) (hΛ : 0 < Λ)
    (hRΛ : R ≤ Λ) (j : Fin 3) :
    ‖shellVector α R Λ hR hΛ j‖ ≤ ‖tailL2 α R hR‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [shellVector_ae α R Λ hR hΛ j, tailL2_ae α R hR] with k hk ht
  rw [hk, ht]
  by_cases h : Λ < ‖k‖
  · rw [shellVectorFunction_eq α R Λ hRΛ]
    simp [not_le.mpr h]
  · have he : tailVectorFunction α Λ j k = 0 := by
      simp [tailVectorFunction, tailFormFactor, h]
    have hs : shellVectorFunction α R Λ j k = tailVectorFunction α R j k := by
      rw [shellVectorFunction, he, sub_zero]
    rw [hs, tailVectorFunction, norm_mul]
    exact (mul_le_mul_of_nonneg_right (momentumDirection_norm_le j k)
      (norm_nonneg (tailFormFactor α R k : ℂ))).trans_eq (one_mul _)

theorem shellVector_sum_norm_sq_le (α : ℝ≥0) (R Λ : ℝ) (hR : 0 < R)
    (hΛ : 0 < Λ) (hRΛ : R ≤ Λ) :
    (∑ j : Fin 3, ‖shellVector α R Λ hR hΛ j‖ ^ 2) ≤
      12 * Real.pi * (α : ℝ) / R := by
  calc
    _ ≤ ∑ _j : Fin 3, ‖tailL2 α R hR‖ ^ 2 :=
      Finset.sum_le_sum (fun j _ => (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
        (shellVector_norm_le α R Λ hR hΛ hRΛ j))
    _ = _ := by
      simp only [tailL2_norm_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring

end Froehlich
