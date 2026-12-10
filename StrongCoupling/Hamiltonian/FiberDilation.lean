module

public import StrongCoupling.Fock.DilationMomentum
public import Froehlich.Fiber.MomentumDomain
public import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Dilation of the Fröhlich fiber energy domain

The physical domain at momentum `α • P` is carried onto the domain at `P`.
On the complete energy coordinates the induced map is a bounded linear
equivalence. After embedding into Fock space it is the unitary dilation.
-/

@[expose] public section

noncomputable section

open Froehlich.Fiber

namespace StrongCoupling.Hamiltonian

variable (α : ℝ) (hα : 0 < α) (P : Fock.Momentum)

/-- The domain statement uses all three maximal momenta and the number form domain. -/
theorem dilation_mem_energyDomain_iff (u : Fock.Space) :
    Fock.dilation α hα u ∈ energyDomain P ↔ u ∈ energyDomain (α • P) := by
  simp only [energyDomain_iff_momentum, Fock.dilation_mem_numberPower_iff,
    Fock.dilation_mem_momentum_iff]

theorem dilation_energyEmbedding_mem (u : EnergySpace (α • P)) :
    Fock.dilation α hα (energyEmbedding (α • P) u) ∈ energyDomain P :=
  (dilation_mem_energyDomain_iff α hα P _).mpr ⟨u, rfl⟩

def energyDilationMap : EnergySpace (α • P) →ₗ[ℂ] EnergySpace P :=
  (LinearEquiv.ofInjective (energyEmbedding P).toLinearMap
    (energyEmbedding_injective P)).symm.toLinearMap.comp
    (((Fock.dilation α hα).toLinearMap.comp (energyEmbedding (α • P)).toLinearMap).codRestrict
      (energyDomain P) (dilation_energyEmbedding_mem α hα P))

theorem energyDilationMap_embedding (u : EnergySpace (α • P)) :
    energyEmbedding P (energyDilationMap α hα P u) =
      Fock.dilation α hα (energyEmbedding (α • P) u) :=
  LinearEquiv.ofInjective_symm_apply _ (h := energyEmbedding_injective P) _

theorem energyDilationMap_bijective : Function.Bijective (energyDilationMap α hα P) := by
  constructor
  · intro u v huv
    apply energyEmbedding_injective (α • P)
    apply (Fock.dilation α hα).injective
    rw [← energyDilationMap_embedding, ← energyDilationMap_embedding, huv]
  · intro v
    have h : (Fock.dilation α hα).symm (energyEmbedding P v) ∈ energyDomain (α • P) := by
      rw [← dilation_mem_energyDomain_iff α hα P, LinearIsometryEquiv.apply_symm_apply]
      exact ⟨v, rfl⟩
    obtain ⟨u, hu⟩ := h
    change energyEmbedding (α • P) u = (Fock.dilation α hα).symm (energyEmbedding P v) at hu
    refine ⟨u, energyEmbedding_injective P ?_⟩
    rw [energyDilationMap_embedding, hu, LinearIsometryEquiv.apply_symm_apply]

theorem energyDilationMap_continuous : Continuous (energyDilationMap α hα P) := by
  apply LinearMap.continuous_of_isClosed_graph
  have h : ((energyDilationMap α hα P).graph : Set (EnergySpace (α • P) × EnergySpace P)) =
      {p | Fock.dilation α hα (energyEmbedding (α • P) p.1) = energyEmbedding P p.2} := by
    ext p
    change p.2 = energyDilationMap α hα P p.1 ↔ _
    simp only [Set.mem_ofPred_eq, ← energyDilationMap_embedding, (energyEmbedding_injective P).eq_iff,
      eq_comm]
  rw [h]
  exact isClosed_eq ((Fock.dilation α hα).continuous.comp
    ((energyEmbedding (α • P)).continuous.comp continuous_fst))
    ((energyEmbedding P).continuous.comp continuous_snd)

/-- Physical Fock dilation in the complete library energy spaces. -/
def energyDilation : EnergySpace (α • P) ≃L[ℂ] EnergySpace P :=
  (LinearEquiv.ofBijective (energyDilationMap α hα P)
    (energyDilationMap_bijective α hα P)).toContinuousLinearEquivOfContinuous
    (energyDilationMap_continuous α hα P)

theorem energyDilation_embedding (u : EnergySpace (α • P)) :
    energyEmbedding P (energyDilation α hα P u) =
      Fock.dilation α hα (energyEmbedding (α • P) u) :=
  energyDilationMap_embedding α hα P u

theorem energyDilation_symm_embedding (u : EnergySpace P) :
    energyEmbedding (α • P) ((energyDilation α hα P).symm u) =
      (Fock.dilation α hα).symm (energyEmbedding P u) := by
  apply (Fock.dilation α hα).injective
  rw [← energyDilation_embedding, ContinuousLinearEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply]

theorem numberAction_energyDilation (u : EnergySpace (α • P)) :
    numberAction P (energyDilation α hα P u) =
      Fock.dilation α hα (numberAction (α • P) u) := by
  apply lp.ext
  funext n
  rw [numberAction_apply, energyDilation_embedding, Fock.dilation_apply, Fock.dilation_apply,
    numberAction_apply, map_smul]

theorem kinetic_energyDilation (j : Fin 3) (u : EnergySpace (α • P)) :
    kinetic P j (energyDilation α hα P u) =
      ((α⁻¹ : ℝ) : ℂ) • Fock.dilation α hα (kinetic (α • P) j u) := by
  have hg := kinetic_momentum_graph P j (energyDilation α hα P u)
  have hd := Fock.dilation_momentum_graph α hα j (kinetic_momentum_graph (α • P) j u)
  rw [energyDilation_embedding] at hg
  rw [map_add, map_smul, smul_add, smul_smul, ← Complex.ofReal_mul, PiLp.smul_apply,
    smul_eq_mul, inv_mul_cancel_left₀ hα.ne'] at hd
  exact add_right_cancel ((Fock.momentum j).mem_graph_snd_inj hg hd rfl)

/-- The free form, evaluated in the dilated variables with the unscaled number action. -/
theorem scaled_freeForm_diagonal (u : EnergySpace (α • P)) :
    α⁻¹ ^ 2 * (freeForm (α • P)).diagonal u =
      (∑ j : Fin 3, ‖kinetic P j (energyDilation α hα P u)‖ ^ 2) +
        α⁻¹ ^ 2 * ‖numberAction P (energyDilation α hα P u)‖ ^ 2 := by
  have he : (freeForm (α • P)).diagonal u =
      (∑ j : Fin 3, ‖kinetic (α • P) j u‖ ^ 2) + ‖numberAction (α • P) u‖ ^ 2 := by
    rw [freeForm_diagonal]
    linarith [energy_norm_identity (α • P) u]
  rw [he, mul_add, Finset.mul_sum, numberAction_energyDilation, LinearIsometryEquiv.norm_map]
  simp only [kinetic_energyDilation, norm_smul, LinearIsometryEquiv.norm_map, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

end StrongCoupling.Hamiltonian
