import StrongCoupling.Spatial.Coordinates.Fourier

/-!
# Free fiber energy under Fourier transformation

The kinetic action has the same sign at zero momentum. The number part
of the joint momentum and number operator is unscaled. Its squared
norm therefore carries the factor α⁻² in the weighted graph.
-/

noncomputable section

set_option autoImplicit false

open Spatial.Bosons Spatial.Operators Froehlich.Fiber StrongCoupling.Hamiltonian

namespace Spatial.Coordinates

variable {J : Type*} (b : HilbertBasis J ℂ OneBoson)

/-- Domain isometry for the physical norm. -/
def domainFourier : (jointMomentumNumber b).domain ≃ₗᵢ[ℂ] energyDomain 0 where
  toFun u := ⟨Fock.fourier u.val, (joint_domain_iff b u.val).mp u.property⟩
  invFun v := ⟨Fock.fourier.symm v.val, (joint_domain_iff b _).mpr (by
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact v.property)⟩
  left_inv u := Subtype.ext (Fock.fourier.symm_apply_apply u.val)
  right_inv v := Subtype.ext (Fock.fourier.apply_symm_apply v.val)
  map_add' u v := Subtype.ext (map_add Fock.fourier u.val v.val)
  map_smul' c u := Subtype.ext (map_smul Fock.fourier c u.val)
  norm_map' u := Fock.fourier.norm_map u.val

variable (u : (jointMomentumNumber b).domain) (v : EnergySpace 0)
  (hv : Fock.fourier u.val = energyEmbedding 0 v)

include hv

theorem kinetic_eq (j : Fin 3) :
    Fock.fourier (jointMomentumNumber b u (.inl j)) = kinetic 0 j v := by
  have h : (u.val, jointMomentumNumber b u (.inl j)) ∈ (phononMomentum b j).graph :=
    (phononMomentum b j).mem_graph
      ⟨u.val, (Submodule.mem_iInf _).mp (jointMomentumNumber_domain b u.val |>.mp u.property).1 j⟩
  have hg := (momentum_graph_iff b j _ _).mp h
  have hk := kinetic_momentum_graph 0 j v
  simp only [PiLp.zero_apply, Complex.ofReal_zero, zero_smul, add_zero] at hk
  exact (Fock.momentum j).mem_graph_snd_inj hg hk hv

theorem number_eq :
    Fock.fourier (jointMomentumNumber b u (.inr ())) = numberAction 0 v := by
  apply lp.ext
  funext n
  have he : jointMomentumNumber b u (.inr ()) n =
      (Real.sqrt n : ℂ) • u.val n := by
    change (numberPowerCoefficient (1 / 2) n : ℂ) • u.val n = _
    rw [Real.sqrt_eq_rpow, numberPowerCoefficient, ite_eq_right (by norm_num)]
  rw [numberAction_apply, ← hv]
  change Fock.sectorUnitary (MathPhys.L2.physicalFourier Fock.Momentum ℂ) n
      (jointMomentumNumber b u (.inr ()) n) =
    (Real.sqrt n : ℂ) • Fock.sectorUnitary (MathPhys.L2.physicalFourier Fock.Momentum ℂ) n (u.val n)
  rw [he]
  exact map_smul _ _ _

theorem free_energy_eq (α : ℝ) (ha : α ≠ 0) :
    ‖graphAction (alphaJointMomentumNumber b α) (alphaJointMomentumNumber_closed b α)
      (graphLift _ (alphaJointMomentumNumber_closed b α) (alphaMomentumNumberInput b α ha u))‖ ^ 2 =
      (∑ j : Fin 3, ‖kinetic 0 j v‖ ^ 2) + α⁻¹ ^ 2 * ‖numberAction 0 v‖ ^ 2 := by
  have he := alphaMomentumNumberGraph_norm_sq b α ha u
  rw [graphDomain_norm_sq, graphInclusion_lift, add_assoc] at he
  have hk (j : Fin 3) : ‖jointMomentumNumber b u (.inl j)‖ = ‖kinetic 0 j v‖ :=
    (Fock.fourier.norm_map _).symm.trans (congrArg norm (kinetic_eq b u v hv j))
  have hn : ‖jointMomentumNumber b u (.inr ())‖ = ‖numberAction 0 v‖ :=
    (Fock.fourier.norm_map _).symm.trans (congrArg norm (number_eq b u v hv))
  simp only [hk, hn] at he
  exact add_left_cancel he

end Spatial.Coordinates
