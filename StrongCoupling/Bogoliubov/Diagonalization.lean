module

public import StrongCoupling.Analysis.Spectral.DiagonalGraph
public import StrongCoupling.Analysis.Spectral.FormLimit
public import StrongCoupling.Bogoliubov.FiniteEigenvectors
public import StrongCoupling.Bogoliubov.DiagonalEnergy
public import StrongCoupling.Fock.Occupation.SecondQuantization

/-!
# Global diagonalization of the internal quadratic Hamiltonian

The limiting unitary sends the standard occupations to eigenvectors.
The form remainder estimate lets us pass to the limit on the whole
operator domain. Completeness of the occupation basis then gives the
operator identity, with no restriction to finite-particle test vectors.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MathPhys Fock StrongCoupling.Pekar StrongCoupling.Analysis.Spectral

namespace StrongCoupling.Bogoliubov

/-- The self-adjoint operator represented by the closed internal form. -/
def quadraticHamiltonian : Space →ₗ.[ℂ] Space :=
  quadraticCoerciveForm.associatedOperator

theorem quadraticHamiltonian_selfAdjoint : IsSelfAdjoint quadraticHamiltonian :=
  quadraticCoerciveForm.associatedOperator_isSelfAdjoint

/-- Occupations include the translation directions as well as the internal modes. -/
def occupationBasis : HilbertBasis ((Fin 3 ⊕ ℕ) →₀ ℕ) ℂ Space :=
  occupationFockHilbertBasis hessianComplexBasis

theorem squeezed_eigenvector (m : (Fin 3 ⊕ ℕ) →₀ ℕ) :
    (squeezing (occupationBasis m),
      (diagonalEnergy m : ℂ) • squeezing (occupationBasis m)) ∈ quadraticHamiltonian.graph := by
  refine eigenpair_of_form_limit quadraticCoerciveForm
    (fun M => (truncatedQuadraticCoerciveForm M).form) quadraticTail
    quadraticTail_tendsto_zero quadratic_pairing_tail ?_ _ _
    (finiteDiagonalWeight_tendsto m) _ _ (finiteSqueezing_tendsto (occupationBasis m)) ?_ ?_
  · intro M u
    simp only [Form.diagonal, quadraticCoerciveForm_self, Complex.ofReal_re,
      truncatedQuadraticCoerciveForm_diagonal]
    exact (quadraticEnergy_order M u).1
  · intro M
    exact ((finiteSqueezing M).norm_map _).trans (occupationBasis.orthonormal.norm_eq_one m)
  · intro M
    have h := finite_eigenvector M (fun i => m (Sum.inr i.val), residualOccupation M m)
    dsimp only at h
    rw [finiteModeBasis_occupation, ← occupationFockHilbertBasis_apply] at h
    exact h

theorem quadraticHamiltonian_domain_iff (u : Space) :
    u ∈ quadraticHamiltonian.domain ↔
      Summable (fun m => diagonalEnergy m ^ 2 * ‖occupationBasis.repr (squeezing.symm u) m‖ ^ 2) :=
  selfAdjoint_domain_iff_unitary_basis _ quadraticHamiltonian_selfAdjoint
    occupationBasis diagonalEnergy squeezing squeezed_eigenvector u

/-- The unitary in the direction used by the manuscript. -/
def diagonalizingUnitary : Space ≃ₗᵢ[ℂ] Space := squeezing.symm

theorem diagonalization_graph_iff (x y : Space) :
    (x, y) ∈ (quadraticHamiltonian.unitaryConj diagonalizingUnitary).graph ↔
      ∀ m, occupationBasis.repr y m = (diagonalEnergy m : ℂ) * occupationBasis.repr x m := by
  simpa only [diagonalizingUnitary, LinearPMap.unitaryConj_graph_iff,
    LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.symm_apply_apply] using
    selfAdjoint_graph_iff_unitary_basis _ quadraticHamiltonian_selfAdjoint
      occupationBasis diagonalEnergy squeezing squeezed_eigenvector (squeezing x) (squeezing y)

/-- The manuscript's diagonalization, as equality of unbounded operators.
The library convention is `A.shift z = A - z`, hence the negative shift.
The one-particle frequencies are one on translations and √(1 − κ) otherwise. -/
theorem diagonalization :
    quadraticHamiltonian.unitaryConj diagonalizingUnitary =
      (occupationSecondQuantization hessianComplexBasis fullModeFrequency).shift
        (-((bogoliubovCorrection + 3 / 2 : ℝ) : ℂ)) := by
  apply LinearPMap.eq_of_eq_graph
  ext ⟨x, y⟩
  exact (diagonalization_graph_iff x y).trans
    (occupationSecondQuantization_shift_graph_iff _ _ _ _ _).symm

end StrongCoupling.Bogoliubov

end
