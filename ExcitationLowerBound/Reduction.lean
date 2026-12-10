module

public import ExcitationLowerBound.NumberPreparation
public import ExcitationLowerBound.Units
public import StrongCoupling.Bogoliubov.MinMax

/-!
# Reduction of the uniform lower bound to two trial estimates

The independent inputs include the number localization and the complete
quadratic min–max identity. To finish, supply a tube and its form, a
localizing map into that tube, and a lift from it to the number domain.
-/

@[expose] public section

set_option autoImplicit false

open StrongCoupling.Bogoliubov StrongCoupling.Hamiltonian StrongCoupling.MinMax
open StrongCoupling.Pekar (massEnergy bogoliubovCorrection)

namespace ExcitationLowerBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (V : ℝ → ℝ → Submodule ℂ E) (q : ∀ α δ : ℝ, 1 ≤ α → MathPhys.Form (V α δ))

theorem excitation_lower_bound_of_tube
    (hcut : TubeCutoff V q) (hlift : TubeLift V q quadraticForm) :
    ∃ C A : ℝ, 0 < C ∧ 1 ≤ A ∧ ∀ n : ℕ, 1 ≤ n → ∀ (α : ℝ) (hα : 0 < α), A ≤ α →
      massEnergy 1 + α ^ (-2 : ℝ) * (bogoliubovCorrection + occupationLevel (n - 1)) -
        C * α ^ (-2 - (1 / 58 : ℝ)) ≤ fiberLevel α hα 0 n :=
  excitation_lower_bound_of_transport quadraticForm
    (d := -(quadraticTrace / 2)) (quadratic_variational_identity 1 le_rfl).1
    (fun n hn => (quadratic_variational_identity n hn).2)
    (fiberTransport_of_tube V q hcut hlift)

theorem library_excitation_lower_bound_of_tube
    (hcut : TubeCutoff V q) (hlift : TubeLift V q quadraticForm) :
    ∃ C A : ℝ, 0 < C ∧ 1 ≤ A ∧ ∀ n : ℕ, 1 ≤ n → ∀ α : ℝ, A ≤ α →
      α ^ 2 * massEnergy 1 + (bogoliubovCorrection + occupationLevel (n - 1)) -
        C * α ^ (-(1 : ℝ) / 58) ≤
          embeddedValue (Froehlich.Fiber.form (Froehlich.coupling (signedCoupling α)) 0) n := by
  obtain ⟨C, A, hC, hA, h⟩ := excitation_lower_bound_of_tube V q hcut hlift
  refine ⟨C, A, hC, hA, ?_⟩
  intro n hn α hlarge
  have ha := zero_lt_one.trans_le (hA.trans hlarge)
  exact (lower_bound_iff_library ha hn _ _ _ _).mp (h n hn α ha hlarge)

end ExcitationLowerBound
