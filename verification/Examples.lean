import StrongCoupling.Classical
import StrongCoupling.Bogoliubov
import StrongCoupling.Localization
import StrongCoupling.Hamiltonian.PositionForm
import ExcitationLowerBound.Reduction

#check StrongCoupling.Pekar.massEnergy
#check StrongCoupling.Pekar.massEnergy_eq_cube_mul
#check StrongCoupling.Pekar.massEnergy_strict_binding
#check StrongCoupling.Pekar.minimizer_virial
#check StrongCoupling.Pekar.minimizing_sequence_compactness
#check StrongCoupling.Pekar.joint_minimizer_iff
#check StrongCoupling.Pekar.field_minimizer_iff_translate
#check StrongCoupling.Pekar.centeredRepresentative_exponential_decay
#check StrongCoupling.Pekar.exists_electronForm_l2_gap
#check StrongCoupling.Pekar.reducedInverseH1_spec
#check StrongCoupling.Pekar.hessian_kernel_eq_translationSpace
#check StrongCoupling.Pekar.hessian_complement_gap
#check StrongCoupling.Pekar.bogoliubovCorrection_eq_series
#check StrongCoupling.Pekar.global_electron_stability
#check StrongCoupling.Pekar.global_field_stability

-- The response K fixes translations. The field Hessian I − K annihilates them.
section
open StrongCoupling.Pekar

example : hessian = ContinuousLinearMap.id ℝ _ - responseOperator := rfl
example : complexHessian = ContinuousLinearMap.id ℂ _ - complexResponseOperator := rfl
example : Function.Injective responseOperator := responseOperator_injective
example : hessian.IsPositive := hessian_positive
example : hessian.ker = hessianTranslationSpace := hessian_kernel_eq_translationSpace
example : complexHessian.IsPositive := complexHessian_positive
example : realHessianSquareRoot.comp realHessianSquareRoot = hessian :=
  realHessianSquareRoot_sq
example : complexHessianSquareRoot.comp complexHessianSquareRoot = complexHessian :=
  complexHessianSquareRoot_sq

end

open StrongCoupling.Hamiltonian

#check fiber_isSelfAdjoint
#check fiberForm_eq_pullback
#check mem_positionForm_domain_iff
#check positionCutoff_pairing_tendsto
#check fiberLevel_eq_canonical
#check ExcitationLowerBound.uniform_lower_bound_of_transport

#check StrongCoupling.Bogoliubov.occupationLevel
#check ExcitationLowerBound.excitation_lower_bound_of_transport

open StrongCoupling.Bogoliubov

#check quadraticForm_diagonal_eq_series
#check quadratic_variational_identity
#check quadratic_levels
#check sqrt_complexHessian_add_translationProjection_basis
#check diagonalization
#check quadraticHamiltonian_domain_iff
#check bogoliubov_transformation
#check pairingCoefficient_hilbertSchmidt
#check StrongCoupling.Localization.uniform_number_cutoff
#check ExcitationLowerBound.excitation_lower_bound_of_tube
#check ExcitationLowerBound.library_excitation_lower_bound_of_tube
