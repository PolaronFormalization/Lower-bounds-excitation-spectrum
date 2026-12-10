module

public import MathPhys.Analysis.Spectral.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Spectral infimum

We define the bottom of the real spectrum using `sInf`. Statements that
interpret this as a finite physical ground energy require nonemptiness and a
lower bound, which are supplied by their mathematical hypotheses.
-/

@[expose] public section

noncomputable section

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The infimum of the real spectrum. -/
def groundEnergy (A : H →ₗ.[ℂ] H) : ℝ := sInf A.realSpectrum

/-- A spectral point with all smaller real parameters in the resolvent set
is the spectral infimum. -/
theorem groundEnergy_eq_of_bottom {A : H →ₗ.[ℂ] H} {E : ℝ}
    (hE : E ∈ A.realSpectrum) (h : ∀ e < E, e ∈ A.realResolventSet) :
    A.groundEnergy = E := by
  have hl : ∀ e ∈ A.realSpectrum, E ≤ e := by
    intro e he
    by_contra hn
    exact he (h e (lt_of_not_ge hn))
  apply le_antisymm
  · exact csInf_le ⟨E, hl⟩ hE
  · exact le_csInf ⟨E, hE⟩ hl

end LinearPMap
