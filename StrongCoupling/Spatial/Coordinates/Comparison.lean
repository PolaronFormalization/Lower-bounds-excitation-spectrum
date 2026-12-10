import StrongCoupling.Spatial.Coordinates.Kinetic
import StrongCoupling.Spatial.Coordinates.Interaction

/-!
# Spatial coordinates for the dilated fiber form and its min–max levels

The comparison uses both the free graph calculation and convergence
of the interaction matrix elements. The ambient Fock norm is preserved.
-/

set_option autoImplicit false

open Spatial.Bosons Spatial.Operators Froehlich.Fiber
open StrongCoupling.Hamiltonian StrongCoupling.MinMax

namespace Spatial.Coordinates

variable {J : Type*} (b : HilbertBasis J ℂ OneBoson)
  (α : ℝ) (hα : 1 ≤ α)

/-- At zero momentum the spatial expression evaluates the dilated fiber form. -/
theorem physical_diagonal_eq (u : (jointMomentumNumber b).domain)
    (v : EnergySpace 0) (hv : Fock.fourier u.val = energyEmbedding 0 v) :
    (zeroMomentumPhysicalForm b α hα u u).re = (momentumForm α 0).diagonal v := by
  rw [zeroMomentumPhysicalForm_apply, weightedFiberHamiltonianForm_negative_coupling,
    momentumForm_diagonal]
  exact congrArg₂ (· - ·) (free_energy_eq b u v hv α (by linarith)) (interaction_eq b α hα u v hv)

/-- Equality of diagonal values on the energy domain. -/
theorem domain_diagonal_eq (u : (jointMomentumNumber b).domain) :
    (zeroMomentumPhysicalForm b α hα u u).re =
      (momentumDomainForm α 0).diagonal (domainFourier b u) := by
  let e := LinearEquiv.ofInjective (energyEmbedding 0).toLinearMap (energyEmbedding_injective 0)
  apply physical_diagonal_eq b α hα u (e.symm (domainFourier b u))
  exact (congrArg Subtype.val (e.apply_symm_apply (domainFourier b u))).symm

/-- Polarization upgrades the diagonal calculation to equality of forms. -/
theorem physical_form_eq :
    zeroMomentumPhysicalForm b α hα =
      (momentumDomainForm α 0).pullback (domainFourier b).toLinearMap := by
  exact MathPhys.Form.eq_of_diagonal _ _ (zeroMomentumPhysicalForm_hermitian b α hα)
    (((momentumForm_hermitian α 0).pullback _).pullback _) (domain_diagonal_eq b α hα)

/-- Every auxiliary basis gives exactly the same min–max levels. -/
theorem physical_value_eq_fiberLevel (n : ℕ) :
    value (zeroMomentumPhysicalForm b α hα) n =
      fiberLevel α (zero_lt_one.trans_le hα) 0 n := by
  rw [fiberLevel_eq_momentumDomainForm]
  exact (value_eq_of_linearIsometryEquiv _ _ (domainFourier b)
    (fun u => (domain_diagonal_eq b α hα u).symm) n).symm

end Spatial.Coordinates
