module

public import MathPhys.QFT.ParticleField.EnergyDomain
public import MathPhys.Analysis.Forms.Representation

/-!
# The physical free particle-field Hamiltonian

The operator associated with the independently constructed free form
is self-adjoint. In electron momentum and phonon sector `n`, its graph is
exactly multiplication by `‖p‖²+n`. Both the input and the action are full
L² vectors, so this is the maximal operator domain with all integrability
and sector summability conditions included.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace ParticleField

/-- The physical free Hamiltonian `p²+N`, independently constructed from its form. -/
def freeHamiltonian : Space →ₗ.[ℂ] Space := freeEnergyForm.toCoerciveForm.associatedOperator

theorem freeHamiltonian_isSelfAdjoint : IsSelfAdjoint freeHamiltonian :=
  freeEnergyForm.toCoerciveForm.associatedOperator_isSelfAdjoint

theorem freeHamiltonian_isClosed : freeHamiltonian.IsClosed :=
  freeHamiltonian_isSelfAdjoint.isClosed

theorem freeForm_weak_iff (u : EnergySpace) (f : Space) :
    (∀ v, freeForm v u = ⟪energyEmbedding v, f⟫_ℂ) ↔
      u = energyEmbedding.adjoint (f + energyEmbedding u) := by
  constructor
  · intro h
    apply ext_inner_left ℂ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_right, inner_add_right]
    have hv := h v
    rw [freeForm_apply] at hv
    linear_combination hv
  · intro h v
    rw [freeForm_apply, h, ContinuousLinearMap.adjoint_inner_right, inner_add_right]
    rw [← h]
    exact add_sub_cancel_right _ _

theorem energyWeight_smul_iff (p : Fock.Momentum) (n : ℕ) (a b : Fock.Sector n) :
    (energyWeight p n : ℂ) • a = (reciprocalWeight p n : ℂ) • (b + a) ↔
      ((‖p‖ ^ 2 + n : ℝ) : ℂ) • a = b := by
  have hn : (energyWeight p n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (energyWeight_pos p n).ne'
  have hw : (energyWeight p n : ℂ) ^ 2 = 1 + ((‖p‖ ^ 2 + n : ℝ) : ℂ) := by
    exact_mod_cast (energyWeight_sq p n).trans (by ring)
  rw [reciprocalWeight, Complex.ofReal_inv]
  constructor
  · intro h
    have hp : (energyWeight p n : ℂ) ^ 2 • a = b + a := by
      calc
        _ = (energyWeight p n : ℂ) • ((energyWeight p n : ℂ) • a) := by rw [smul_smul, pow_two]
        _ = (energyWeight p n : ℂ) • ((energyWeight p n : ℂ)⁻¹ • (b + a)) := congrArg _ h
        _ = _ := by rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
    rw [hw, add_smul, one_smul] at hp
    exact add_left_cancel (hp.trans (add_comm b a))
  · intro h
    apply smul_right_injective (Fock.Sector n) hn
    calc
      _ = (energyWeight p n : ℂ) ^ 2 • a := by
        change (energyWeight p n : ℂ) • ((energyWeight p n : ℂ) • a) = _
        rw [smul_smul, pow_two]
      _ = (1 + ((‖p‖ ^ 2 + n : ℝ) : ℂ)) • a := by rw [hw]
      _ = b + a := by rw [add_smul, one_smul, h, add_comm]
      _ = _ := by
        change b + a = (energyWeight p n : ℂ) • ((energyWeight p n : ℂ)⁻¹ • (b + a))
        rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

/-- Exact maximal free graph in particle momentum and phonon sectors. -/
theorem freeHamiltonian_graph_iff (u v : Space) :
    (u, v) ∈ freeHamiltonian.graph ↔ ∀ᵐ p ∂volume, ∀ n : ℕ,
      ((‖p‖ ^ 2 + n : ℝ) : ℂ) •
        (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space u p) n =
          (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space v p) n := by
  rw [freeHamiltonian, freeEnergyForm.toCoerciveForm.associatedOperator_isAssociatedWith u v]
  change (∃ x : EnergySpace, energyEmbedding x = u ∧
    ∀ y, freeForm y x = ⟪energyEmbedding y, v⟫_ℂ) ↔ _
  have hsum : MathPhys.L2.physicalFourier Fock.Momentum Fock.Space (v + u) =ᵐ[volume]
      fun p => MathPhys.L2.physicalFourier Fock.Momentum Fock.Space v p +
        MathPhys.L2.physicalFourier Fock.Momentum Fock.Space u p := by
    rw [map_add]
    exact Lp.coeFn_add _ _
  constructor
  · rintro ⟨x, hx, hf⟩
    have he := (freeForm_weak_iff x v).mp hf
    rw [hx] at he
    have hw := energyEmbedding_weighted_ae x
    rw [hx, he] at hw
    filter_upwards [hw, energyEmbedding_adjoint_ae (v + u), hsum] with p hw ha hs
    intro n
    have h := hw n
    rw [ha, reciprocalMap_apply, hs] at h
    exact (energyWeight_smul_iff p n _ _).mp h
  · intro h
    let x := energyEmbedding.adjoint (v + u)
    have hx : energyEmbedding x = u := by
      apply (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space).injective
      apply Lp.ext
      filter_upwards [energyEmbedding_weighted_ae x,
        energyEmbedding_adjoint_ae (v + u), hsum, h] with p hw ha hs hf
      apply lp.ext
      funext n
      apply smul_right_injective (Fock.Sector n)
        (Complex.ofReal_ne_zero.mpr (energyWeight_pos p n).ne')
      have he := (energyWeight_smul_iff p n _ _).mpr (hf n)
      have hcoord : energyCoordinates x p n = (reciprocalWeight p n : ℂ) •
          ((MathPhys.L2.physicalFourier Fock.Momentum Fock.Space v p) n +
            (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space u p) n) := by
        change energyCoordinates (energyEmbedding.adjoint (v + u)) p n = _
        rw [ha, reciprocalMap_apply, hs]
        rfl
      exact (hw n).trans (hcoord.trans he.symm)
    exact ⟨x, hx, (freeForm_weak_iff x v).mpr (by rw [hx])⟩

/-- The maximal action must possess a single full L² representative. -/
theorem freeHamiltonian_domain_iff (u : Space) :
    u ∈ freeHamiltonian.domain ↔ ∃ v : Space, ∀ᵐ p ∂volume, ∀ n : ℕ,
      ((‖p‖ ^ 2 + n : ℝ) : ℂ) •
        (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space u p) n =
          (MathPhys.L2.physicalFourier Fock.Momentum Fock.Space v p) n := by
  rw [LinearPMap.mem_domain_iff]
  exact exists_congr (fun v => freeHamiltonian_graph_iff u v)

end ParticleField
