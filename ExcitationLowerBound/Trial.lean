import ExcitationLowerBound.NumberPreparation
import StrongCoupling.Spatial.Coordinates.Comparison
import ExcitationLowerBound.Projection.ResidualElectronH1ReconstructionNorm
import ExcitationLowerBound.Tube.FixedTubeCutoff
import ExcitationLowerBound.Lift.SharpLiftedTrialHomogeneity

/-!
# Trial maps on the library fiber

An inverse Fourier transform carries each hard number window to the
same window in the spatial coordinates. The fixed-tube cutoff therefore
applies after number localization. On that tube, the Gaussian lift and
the shifted ground-state projection give a linear map to the square-root
number domain. The pullback identity preserves the quadratic energy.
-/

noncomputable section

set_option autoImplicit false

open Spatial.Analysis Spatial.Bosons Spatial.Coordinates
open Froehlich.Fiber StrongCoupling.Hamiltonian

namespace ExcitationLowerBound

variable {J : Type*} (b : HilbertBasis J ℂ OneBoson)

/-- Inverse Fourier transformation preserves the hard number cutoff. -/
theorem cutoff_domainFourier_symm (R : ℝ) (hR : 0 ≤ R)
    (u : energyDomain 0) (hs : ∀ n : ℕ, R < (n : ℝ) → u.val n = 0) :
    cutoff Sector ⌊R⌋₊ ((domainFourier b).symm u).val = ((domainFourier b).symm u).val := by
  apply lp.ext
  funext n
  rw [cutoff_apply]
  split_ifs with hn
  · rfl
  · have hz := hs n ((Nat.floor_lt hR).mp (lt_of_not_ge hn))
    apply (Fock.sectorUnitary (MathPhys.L2.physicalFourier Fock.Momentum ℂ) n).injective
    refine (map_zero (Fock.sectorUnitary (MathPhys.L2.physicalFourier Fock.Momentum ℂ) n)).trans ?_
    change 0 = Fock.fourier (Fock.fourier.symm u.val) n
    rw [LinearIsometryEquiv.apply_symm_apply, hz]

/-- The spatial zero-momentum form restricted to the center tube. -/
def tubeForm (α δ : ℝ) (ha : 1 ≤ α) : MathPhys.Form (CenterTubeJointDomain b α δ) :=
  MathPhys.Form.pullback (zeroMomentumPhysicalForm b α ha) (Submodule.inclusion inf_le_left)

/-- A low-energy input in a hard number window retains at least half
its squared norm after localization to any fixed positive tube radius. -/
theorem fixed_tube_cutoff : TubeCutoff (CenterTubeJointDomain b) (tubeForm b) := by
  intro δ C₀ D hδ hC₀ hD
  obtain ⟨C, A, hC, hA, hloc⟩ := fixedTubeCutoff b δ C₀ D hδ hC₀ hD
  refine ⟨A, C, hA, hC, ?_⟩
  intro α ha hlarge
  refine ⟨(smoothFiberTubeLinearMap b α δ hδ).comp (domainFourier b).symm.toLinearMap, ?_⟩
  intro u hu hs he
  let v := (domainFourier b).symm u
  have hv : ‖v‖ = 1 := ((domainFourier b).symm.norm_map u).trans hu
  have hdiag := domain_diagonal_eq b α ha v
  rw [show domainFourier b v = u from (domainFourier b).apply_symm_apply u] at hdiag
  rw [← hdiag] at he ⊢
  exact (hloc α ha hlarge v hv (cutoff_domainFourier_symm b _ (by positivity) u hs) he).2

/-- The homogeneous lift reaches the Bogoliubov number domain with
the same physical norm and diagonal as the spatial quadratic form. -/
theorem fixed_tube_lift :
    TubeLift (CenterTubeJointDomain b) (tubeForm b) StrongCoupling.Bogoliubov.quadraticForm := by
  intro D _
  obtain ⟨δ, A, C, hδ, hδt, hA, hC, hsharp⟩ := sharpLiftedTrialHomogeneity b D
  refine ⟨δ, A, C, hδ, hA, hC, ?_⟩
  intro α ha hlarge
  let S := (shiftedGroundTrialLinearMap α).comp
    (gaussianLiftJointFormLinearMap b α δ (zero_lt_one.trans_le ha) hδt)
  refine ⟨quadraticMap.comp S, ?_⟩
  intro u hne he
  have hu : u.val ≠ 0 := fun h => hne (Subtype.ext h)
  rw [LinearMap.comp_apply, quadraticMap_norm, quadraticMap_diagonal]
  exact hsharp α δ ha hlarge hδt le_rfl u hu he

include b in
/-- Number localization, the spatial cutoff and the homogeneous lift
give a comparison on the whole zero-momentum form domain. -/
theorem quadratic_fiberTransport :
    FiberTransport StrongCoupling.Bogoliubov.quadraticForm :=
  fiberTransport_of_tube (CenterTubeJointDomain b) (tubeForm b)
    (fixed_tube_cutoff b) (fixed_tube_lift b)

end ExcitationLowerBound

end
