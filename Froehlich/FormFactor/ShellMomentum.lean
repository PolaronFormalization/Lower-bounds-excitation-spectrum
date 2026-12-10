module

public import Froehlich.FormFactor.Shell
public import MathPhys.QFT.Fock.MomentumCutoff

/-!
# Momentum contraction of ultraviolet shells

The vector shell coefficients have bounded support. Each coordinate
product therefore defines a genuine L² vector, and their sum is exactly
the difference of the original cutoff form factors in the one-particle
Hilbert space. This is the coefficient identity used in the field
commutator theorem.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Froehlich

theorem shellVector_momentum_ae (α : ℝ≥0) (R Λ : ℝ) (hR : 0 < R)
    (hΛ : 0 < Λ) (hRΛ : R ≤ Λ) (j : Fin 3) :
    Fock.momentumCutoff j Λ (shellVector α R Λ hR hΛ j) =ᵐ[volume]
      fun k => (k j : ℂ) * shellVector α R Λ hR hΛ j k :=
  Fock.momentumCutoff_ae j Λ _ (shellVector_supported α R Λ hR hΛ hRΛ j)

/-- The high-cutoff difference is the sum of the three momentum products. -/
theorem shellVector_momentum_eq (α : ℝ≥0) (R Λ : ℝ) (hR : 0 < R)
    (hΛ : 0 < Λ) (hRΛ : R ≤ Λ) :
    (∑ j : Fin 3, Fock.momentumCutoff j Λ (shellVector α R Λ hR hΛ j)) =
      cutoffL2 α Λ - cutoffL2 α R := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
    (fun j => Fock.momentumCutoff j Λ (shellVector α R Λ hR hΛ j)),
    MeasureTheory.ae_all_iff.mpr (shellVector_momentum_ae α R Λ hR hΛ hRΛ),
    MeasureTheory.ae_all_iff.mpr (shellVector_ae α R Λ hR hΛ),
    Lp.coeFn_sub (cutoffL2 α Λ) (cutoffL2 α R), cutoffL2_ae α Λ, cutoffL2_ae α R]
    with k hsum hmomentum hshell hsub hΛk hRk
  rw [hsum, hsub]
  simp only [Finset.sum_apply, Pi.sub_apply]
  rw [hΛk, hRk]
  calc
    _ = ∑ j : Fin 3, (k j : ℂ) * shellVectorFunction α R Λ j k := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hmomentum j, hshell j]
    _ = _ := shellVector_momentum_sum α R Λ hR hΛ k

end Froehlich
