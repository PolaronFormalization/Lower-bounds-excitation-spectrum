import StrongCoupling.Spatial.Coordinates.Fock
import StrongCoupling.Spatial.Fourier.MomentumNumberCore
import StrongCoupling.Spatial.Fourier.ConfigurationTranslations
import StrongCoupling.Hamiltonian.PositionForm

/-!
# Fourier transform on the spatial energy domain

Second quantization of the physical Fourier transform agrees with the
library unitary for every auxiliary orthonormal basis. The
maximal momentum graphs are compared on almost-everywhere representatives.
-/

set_option autoImplicit false
open Spatial.Bosons MeasureTheory StrongCoupling.Hamiltonian

namespace Spatial.Coordinates

theorem physicalFourier_eq : Spatial.Analysis.physicalFourierUnitary (H := ℂ) =
    MathPhys.L2.physicalFourier Fock.Momentum ℂ := by
  apply LinearIsometryEquiv.ext
  intro u
  let g := Lp.fourierTransformₗᵢ Fock.Momentum ℂ u
  apply Lp.ext
  exact (Spatial.Analysis.dilationClass_ae _ Spatial.Analysis.physicalFourierScale_pos g).trans
    ((MathPhys.L2.dilation_ae _ MathPhys.L2.fourierScale_pos g).symm.mono (by
      intro p hp
      refine Eq.trans ?_ hp
      unfold Spatial.Analysis.dilationRepresentative Spatial.Analysis.dilationAmplitude
      rw [← fourierConstant_eq]
      rfl))

variable {J : Type*} (b : HilbertBasis J ℂ OneBoson)

theorem secondQuantization_eq (U : OneBoson ≃ₗᵢ[ℂ] OneBoson) :
    secondQuantization b U = Fock.liftUnitary U := by
  have h : (secondQuantization b U).toContinuousLinearEquiv.toContinuousLinearMap =
      (Fock.liftUnitary U).toContinuousLinearEquiv.toContinuousLinearMap := by
    apply Fock.exponential_ext
    intro f
    change secondQuantization b U (exponentialVector f) =
      Fock.liftUnitary U (Fock.exponential f)
    rw [secondQuantization_exponentialVector, Fock.liftUnitary_exponential, exponentialVector_eq]
  exact LinearIsometryEquiv.ext (fun u => DFunLike.congr_fun h u)

theorem fockPhysicalFourier_eq : fockPhysicalFourier b = Fock.fourier := by
  rw [fockPhysicalFourier, secondQuantization_eq, physicalFourier_eq]
  rfl

theorem momentum_graph_iff (j : Fin 3) (u v : BosonicFockSpace) :
    (u, v) ∈ (phononMomentum b j).graph ↔
      (Fock.fourier u, Fock.fourier v) ∈ (Fock.momentum j).graph := by
  rw [phononMomentum_graph_ae_iff, Fock.momentum_graph_iff, fockPhysicalFourier_eq]
  rfl

theorem momentum_domain_iff (j : Fin 3) (u : BosonicFockSpace) :
    u ∈ (phononMomentum b j).domain ↔ Fock.fourier u ∈ (Fock.momentum j).domain := by
  constructor
  · intro hu
    have h := (momentum_graph_iff b j u (phononMomentum b j ⟨u, hu⟩)).mp
      ((phononMomentum b j).mem_graph ⟨u, hu⟩)
    exact (Fock.momentum j).mem_domain_of_mem_graph h
  · intro hu
    let v := Fock.momentum j ⟨Fock.fourier u, hu⟩
    have h := (momentum_graph_iff b j u (Fock.fourier.symm v)).mpr (by
      rw [LinearIsometryEquiv.apply_symm_apply]
      exact (Fock.momentum j).mem_graph ⟨_, hu⟩)
    exact (phononMomentum b j).mem_domain_of_mem_graph h

theorem number_half_eq : phononNumberPower (1 / 2) = Fock.numberPower (1 / 2) := by
  rw [phononNumberPower, numberPower_ne_zero _ _ (by norm_num)]
  rfl

theorem joint_domain_iff (u : BosonicFockSpace) :
    u ∈ (jointMomentumNumber b).domain ↔ Fock.fourier u ∈ Froehlich.Fiber.energyDomain 0 := by
  rw [jointMomentumNumber_domain, Froehlich.Fiber.energyDomain_iff_momentum, and_comm]
  apply and_congr
  · refine Iff.trans ?_ (Fock.liftUnitary_mem_numberPower_iff
      (MathPhys.L2.physicalFourier Fock.Momentum ℂ) (1 / 2) u).symm
    rw [number_half_eq]
    exact Iff.rfl
  · change u ∈ ⨅ j, (phononMomentum b j).domain ↔ _
    rw [Submodule.mem_iInf]
    exact forall_congr' (fun j => momentum_domain_iff b j u)

end Spatial.Coordinates
