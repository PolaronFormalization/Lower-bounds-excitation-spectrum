module

public import MathPhys.Analysis.Spectral.SelfAdjoint
public import MathPhys.Analysis.Operators.LowerResolvent

/-!
# A quadratic lower bound is a spectral lower bound

Every real parameter strictly below the quadratic lower bound lies in
the resolvent set. Therefore the entire real spectrum is bounded below
by that same number. Together with spectral nonemptiness when needed,
this justifies using its infimum as a finite ground energy.
-/

@[expose] public section

open scoped InnerProductSpace

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem below_mem_resolventSet (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) {m e : ℝ}
    (hlower : ∀ u : A.domain, m * ‖(u : H)‖ ^ 2 ≤ (⟪(u : H), A u⟫_ℂ).re)
    (he : e < m) : e ∈ A.realResolventSet := by
  obtain ⟨R, hR, _⟩ := A.exists_resolvent_of_lower_bound hA hlower he
  exact ⟨R, hR⟩

theorem realSpectrum_lower_bound (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) {m : ℝ}
    (hlower : ∀ u : A.domain, m * ‖(u : H)‖ ^ 2 ≤ (⟪(u : H), A u⟫_ℂ).re)
    {e : ℝ} (he : e ∈ A.realSpectrum) : m ≤ e := by
  by_contra hn
  exact he (A.below_mem_resolventSet hA hlower (lt_of_not_ge hn))

theorem realSpectrum_bddBelow (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) {m : ℝ}
    (hlower : ∀ u : A.domain, m * ‖(u : H)‖ ^ 2 ≤ (⟪(u : H), A u⟫_ℂ).re) :
    BddBelow A.realSpectrum :=
  ⟨m, fun _ he => A.realSpectrum_lower_bound hA hlower he⟩

end LinearPMap
