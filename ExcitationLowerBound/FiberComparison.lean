module

public import ExcitationLowerBound.UniformComparison
public import StrongCoupling.Bogoliubov.Occupations
public import StrongCoupling.Hamiltonian.FiberIdentity

/-!
# The variational comparison on the zero-momentum fiber

The source is the fixed physical form domain of PolaronLibrary with the
ambient Fock norm. Only the form depends on the coupling. The target can
be any realization of the quadratic form with the given variational values.
-/

@[expose] public section

set_option autoImplicit false

open MathPhys MathPhys.Form Froehlich.Fiber
open StrongCoupling.Hamiltonian StrongCoupling.MinMax
open StrongCoupling.Pekar StrongCoupling.Bogoliubov

namespace ExcitationLowerBound

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- For every fixed energy window a single linear map at each large coupling
controls every normalized low-energy vector, independently of the trial dimension.
The lower bound on the image norm makes the Rayleigh quotient meaningful. -/
def FiberTransport (r : Form F) : Prop :=
  ∀ D : ℝ, 0 < D →
    ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧ ∀ α : ℝ, 1 ≤ α → A ≤ α →
      ∃ T : energyDomain 0 →ₗ[ℂ] F, ∀ u : energyDomain 0, ‖u‖ = 1 →
        diagonal (momentumDomainForm α 0) u ≤ massEnergy 1 + D * α⁻¹ ^ 2 →
        1 / 8 ≤ ‖T u‖ ^ 2 ∧
        diagonal r (T u) / ‖T u‖ ^ 2 ≤
          α ^ 2 * (diagonal (momentumDomainForm α 0) u - massEnergy 1) +
            3 / 2 + C * α ^ (-(1 : ℝ) / 58)

/-- The trace and the occupation levels fix the comparison window once for all
indices. The quadratic shift cancels the one in the transport bound. -/
theorem excitation_lower_bound_of_transport (r : Form F) {d : ℝ}
    (hr : ∀ u, d * ‖u‖ ^ 2 ≤ diagonal r u)
    (hvalues : ∀ n : ℕ, 1 ≤ n →
      value r n = bogoliubovCorrection + 3 / 2 + occupationLevel (n - 1))
    (htransport : FiberTransport r) :
    ∃ C A : ℝ, 0 < C ∧ 1 ≤ A ∧ ∀ n : ℕ, 1 ≤ n → ∀ (α : ℝ) (hα : 0 < α), A ≤ α →
      massEnergy 1 + α ^ (-2 : ℝ) * (bogoliubovCorrection + occupationLevel (n - 1)) -
        C * α ^ (-2 - (1 / 58 : ℝ)) ≤ fiberLevel α hα 0 n := by
  have htrial : ∀ n : ℕ, (trialSubspaces (E := energyDomain 0) n).Nonempty :=
    fiber_trialSubspaces_nonempty fourierConstant 0
  obtain ⟨A, C, hA, hC, h⟩ := uniform_lower_bound_of_transport
    (fun α _ => momentumDomainForm α 0) r (massEnergy 1) bogoliubovCorrection
    occupationLevel htrial hr occupationLevel_lt_one hvalues htransport
  refine ⟨C, A, hC, hA, ?_⟩
  intro n hn α hα hlarge
  rw [fiberLevel_eq_momentumDomainForm]
  exact h n hn α (hA.trans hlarge) hlarge

end ExcitationLowerBound
