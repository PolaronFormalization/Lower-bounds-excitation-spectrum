module

public import StrongCoupling.Analysis.MinMax.Embedded
public import StrongCoupling.Bogoliubov.MinMax
public import StrongCoupling.Bogoliubov.FiniteEigenvectors

/-!
# Min–max levels in the representation of the closed quadratic form

The same coercive form used to define the self-adjoint Hamiltonian yields
the occupation levels when its form domain carries the ambient norm.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MathPhys Fock StrongCoupling.MinMax StrongCoupling.Pekar

namespace StrongCoupling.Bogoliubov

def quadraticDomainIsometry : NumberRoot ≃ₗᵢ[ℂ] quadraticCoerciveForm.domain where
  toLinearEquiv := numberRootEquiv.trans (toDomain quadraticCoerciveForm)
  norm_map' u := by
    change ‖numberEmbedding (numberRootEquiv u)‖ = ‖u.val‖
    rw [numberEmbedding_equiv]

theorem quadratic_embeddedValue_eq (n : ℕ) :
    embeddedValue quadraticCoerciveForm n = value quadraticForm n := by
  apply value_eq_of_linearIsometryEquiv _ _ quadraticDomainIsometry
  intro u
  change (ambientForm quadraticCoerciveForm (toDomain quadraticCoerciveForm (numberRootEquiv u))
    (toDomain quadraticCoerciveForm (numberRootEquiv u))).re = _
  rw [ambientForm_apply, quadraticCoerciveForm_self, Complex.ofReal_re, quadraticForm_diagonal]

/-- The variational conclusion of the quadratic-levels proposition on
the embedded domain of the form representing the operator. -/
theorem quadratic_levels (n : ℕ) (hn : 1 ≤ n) :
    embeddedValue quadraticCoerciveForm n =
      bogoliubovCorrection + 3 / 2 + occupationLevel (n - 1) :=
  (quadratic_embeddedValue_eq n).trans (quadratic_variational_identity n hn).2

end StrongCoupling.Bogoliubov

end
