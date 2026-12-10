import ExcitationLowerBound.Trial
import ExcitationLowerBound.Reduction

/-!
# Uniform lower bounds on the zero-momentum excitation spectrum

We use the Hessian eigenbasis as the auxiliary basis in the spatial
trial construction. Both estimates hold with constants independent of
the level index, including levels counted with multiplicity.
-/

set_option autoImplicit false

open StrongCoupling.Hamiltonian StrongCoupling.MinMax
open StrongCoupling.Pekar (hessianComplexBasis)

namespace ExcitationLowerBound

/-- The manuscript lower bound in the strong-coupling normalization.
The same two constants serve every positive index. -/
theorem excitation_lower_bound :
    ∃ C A : ℝ, 0 < C ∧ 1 ≤ A ∧ ∀ n : ℕ, 1 ≤ n → ∀ (α : ℝ) (hα : 0 < α), A ≤ α →
      StrongCoupling.Pekar.massEnergy 1 + α ^ (-2 : ℝ) *
          (StrongCoupling.Pekar.bogoliubovCorrection +
            StrongCoupling.Bogoliubov.occupationLevel (n - 1)) -
        C * α ^ (-2 - (1 / 58 : ℝ)) ≤ fiberLevel α hα 0 n :=
  excitation_lower_bound_of_tube _ _
    (fixed_tube_cutoff hessianComplexBasis) (fixed_tube_lift hessianComplexBasis)

/-- Equivalent estimate in the original energy units and canonical
nonnegative coupling of PolaronLibrary. -/
theorem library_excitation_lower_bound :
    ∃ C A : ℝ, 0 < C ∧ 1 ≤ A ∧ ∀ n : ℕ, 1 ≤ n → ∀ α : ℝ, A ≤ α →
      α ^ 2 * StrongCoupling.Pekar.massEnergy 1 +
        (StrongCoupling.Pekar.bogoliubovCorrection +
            StrongCoupling.Bogoliubov.occupationLevel (n - 1)) -
        C * α ^ (-(1 : ℝ) / 58) ≤
          embeddedValue (Froehlich.Fiber.form (Froehlich.coupling (signedCoupling α)) 0) n :=
  library_excitation_lower_bound_of_tube _ _
    (fixed_tube_cutoff hessianComplexBasis) (fixed_tube_lift hessianComplexBasis)

end ExcitationLowerBound
