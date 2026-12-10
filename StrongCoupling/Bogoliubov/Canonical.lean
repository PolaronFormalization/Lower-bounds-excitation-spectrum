module

public import StrongCoupling.Bogoliubov.Diagonalization
public import StrongCoupling.Bogoliubov.Coefficients
public import StrongCoupling.Bogoliubov.ModeRecurrence
public import StrongCoupling.Bogoliubov.NumberDomain
public import StrongCoupling.Fock.Occupation.Bogoliubov

/-!
# The canonical transformation on the square-root number domain

The unitary that diagonalizes the Hamiltonian also implements the
Bogoliubov transformation of the annihilators. Both sides act on the
same vectors. The conjugation in the creation term matters for complex
smearing functions.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open MathPhys Fock StrongCoupling.Pekar

namespace StrongCoupling.Bogoliubov

theorem squeezing_annihilation_basis (j : Fin 3 ⊕ ℕ) (u : Space) :
    numberEnergy.annihilationMap (hessianComplexBasis j) (squeezingGraph u) =
      squeezing (numberEnergy.annihilationMap (normalCoefficient (hessianComplexBasis j)) u +
        numberEnergy.creationMap (pairingCoefficient (modeConjugation (hessianComplexBasis j))) u) := by
  let t := Real.sqrt (fullModeFrequency j)
  have h : ModeRecurrence hessianComplexBasis squeezing j ((t⁻¹ + t)/2) ((t⁻¹ - t)/2) :=
    squeezingEntry_recurrence j
  have he := annihilation_of_recurrence hessianComplexBasis squeezing squeezingGraph
    squeezingGraph_embedding j _ _ h u
  rw [modeConjugation_basis, normalCoefficient_basis, pairingCoefficient_basis]
  simp only [KineticEnergy.annihilationMap_apply, KineticEnergy.creationMap_apply,
    annihilationOnRoot_smul, creationOnRoot_smul, LinearMap.smul_apply, Complex.conj_ofReal]
  exact he

theorem squeezing_annihilation (f : OneParticleSpace) (u : Space) :
    numberEnergy.annihilationMap f (squeezingGraph u) =
      squeezing (numberEnergy.annihilationMap (normalCoefficient f) u +
        numberEnergy.creationMap (pairingCoefficient (modeConjugation f)) u) :=
  annihilation_of_basis hessianComplexBasis squeezing squeezingGraph normalCoefficient
    (pairingCoefficient.comp modeConjugation) squeezing_annihilation_basis f u

/-- The same unitary as in `diagonalization` implements the canonical
relation for every complex mode on the entire form domain. The input
on the left is the restriction of its inverse to that domain. -/
theorem bogoliubov_transformation (f : OneParticleSpace) (u : NumberRoot) :
    diagonalizingUnitary (annihilationOnRoot f (squeezingNumberRootEquiv u)) =
      annihilationOnRoot (normalCoefficient f) u +
        creationOnRoot (pairingCoefficient (modeConjugation f)) u := by
  have he : numberInput (squeezingGraph (numberRootCoordinates u)) = squeezingNumberRootEquiv u := by
    apply Subtype.ext
    change numberEmbedding (squeezingGraph (numberRootCoordinates u)) = _
    rw [squeezingGraph_embedding, numberEmbedding_coordinates, squeezingNumberRootEquiv_val]
  have h := squeezing_annihilation f (numberRootCoordinates u)
  change annihilationOnRoot f (numberInput (squeezingGraph (numberRootCoordinates u))) =
    squeezing (annihilationOnRoot (normalCoefficient f) (numberInput (numberRootCoordinates u)) +
      creationOnRoot (pairingCoefficient (modeConjugation f)) (numberInput (numberRootCoordinates u))) at h
  rw [he, numberInput_coordinates] at h
  rw [h, diagonalizingUnitary, LinearIsometryEquiv.symm_apply_apply]

end StrongCoupling.Bogoliubov

end
