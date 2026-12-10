import ExcitationLowerBound

/-!
# Public interface checks

State the two bounds explicitly, so changes in quantifiers, normalizations
or error exponents are detected even if the theorem names stay the same.
-/

set_option autoImplicit false

open StrongCoupling.Hamiltonian StrongCoupling.MinMax

example :
    ∃ C A : ℝ, 0 < C ∧ 1 ≤ A ∧ ∀ n : ℕ, 1 ≤ n → ∀ (α : ℝ) (hα : 0 < α), A ≤ α →
      StrongCoupling.Pekar.massEnergy 1 + α ^ (-2 : ℝ) *
          (StrongCoupling.Pekar.bogoliubovCorrection +
            StrongCoupling.Bogoliubov.occupationLevel (n - 1)) -
        C * α ^ (-2 - (1 / 58 : ℝ)) ≤ fiberLevel α hα 0 n :=
  ExcitationLowerBound.excitation_lower_bound

example :
    ∃ C A : ℝ, 0 < C ∧ 1 ≤ A ∧ ∀ n : ℕ, 1 ≤ n → ∀ α : ℝ, A ≤ α →
      α ^ 2 * StrongCoupling.Pekar.massEnergy 1 +
        (StrongCoupling.Pekar.bogoliubovCorrection +
            StrongCoupling.Bogoliubov.occupationLevel (n - 1)) -
        C * α ^ (-(1 : ℝ) / 58) ≤
          embeddedValue (Froehlich.Fiber.form (Froehlich.coupling (signedCoupling α)) 0) n :=
  ExcitationLowerBound.library_excitation_lower_bound

#print axioms ExcitationLowerBound.excitation_lower_bound
#print axioms ExcitationLowerBound.library_excitation_lower_bound
