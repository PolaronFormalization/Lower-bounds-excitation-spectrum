module

public import Froehlich.Fiber.EnergyDomain
public import MathPhys.Analysis.Forms.Representation

/-!
# The free fiber Hamiltonian

The operator associated with the complete free form is self-adjoint.
Its graph is exactly maximal sectorwise multiplication by
`‖Σkᵢ - P‖² + n`: the output must be a single Fock-space vector, so the
domain includes the required global square summability. The proof uses
the reciprocal-weight embedding and its adjoint to solve the weak form
equation explicitly.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace

namespace Froehlich.Fiber

/-- The free Hamiltonian represented by the actual closed energy form. -/
def freeHamiltonian (P : Fock.Momentum) : Fock.Space →ₗ.[ℂ] Fock.Space :=
  (freeEnergyForm P).toCoerciveForm.associatedOperator

theorem freeHamiltonian_isSelfAdjoint (P : Fock.Momentum) : IsSelfAdjoint (freeHamiltonian P) :=
  (freeEnergyForm P).toCoerciveForm.associatedOperator_isSelfAdjoint

theorem freeHamiltonian_isClosed (P : Fock.Momentum) : (freeHamiltonian P).IsClosed :=
  (freeHamiltonian_isSelfAdjoint P).isClosed

theorem freeForm_weak_iff (P : Fock.Momentum) (u : EnergySpace P) (f : Fock.Space) :
    (∀ v, freeForm P v u = ⟪energyEmbedding P v, f⟫_ℂ) ↔
      u = (energyEmbedding P).adjoint (f + energyEmbedding P u) := by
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

theorem energyWeight_product_iff (P : Fock.Momentum) (n : ℕ) (k : Fock.Configuration n) (a b : ℂ) :
    (energyWeight P n k : ℂ) * a = reciprocalWeight P n k * (b + a) ↔
      (freeSymbol P n k : ℂ) * a = b := by
  have hn : (energyWeight P n k : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (zero_lt_one.trans_le (one_le_energyWeight P n k))
  have hw : (energyWeight P n k : ℂ) ^ 2 = 1 + (freeSymbol P n k : ℂ) := by
    exact_mod_cast energyWeight_sq P n k
  rw [reciprocalWeight, Complex.ofReal_inv]
  constructor
  · intro h
    have hp : (energyWeight P n k : ℂ) ^ 2 * a = b + a := by
      calc
        _ = (energyWeight P n k : ℂ) * ((energyWeight P n k : ℂ) * a) := by ring
        _ = (energyWeight P n k : ℂ) * ((energyWeight P n k : ℂ)⁻¹ * (b + a)) := congrArg _ h
        _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
    rw [hw] at hp
    linear_combination hp
  · intro h
    apply mul_left_cancel₀ hn
    calc
      _ = (energyWeight P n k : ℂ) ^ 2 * a := by ring
      _ = (1 + (freeSymbol P n k : ℂ)) * a := by rw [hw]
      _ = b + a := by rw [add_mul, one_mul, h, add_comm]
      _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]

/-- The maximal graph, expressed by the literal free-energy symbol. -/
theorem freeHamiltonian_graph_iff (P : Fock.Momentum) (u v : Fock.Space) :
    (u, v) ∈ (freeHamiltonian P).graph ↔ ∀ n,
      (fun k => (freeSymbol P n k : ℂ) • Fock.sectorEmbedding n (u n) k)
        =ᵐ[Fock.sectorMeasure n] Fock.sectorEmbedding n (v n) := by
  change (u, v) ∈ (freeEnergyForm P).toCoerciveForm.associatedOperator.graph ↔ _
  rw [(freeEnergyForm P).toCoerciveForm.associatedOperator_isAssociatedWith u v]
  change (∃ x : EnergySpace P, energyEmbedding P x = u ∧
    ∀ y, freeForm P y x = ⟪energyEmbedding P y, v⟫_ℂ) ↔ _
  have hsum (n : ℕ) : Fock.sectorEmbedding n ((v + u) n) =ᵐ[Fock.sectorMeasure n]
      (fun k => Fock.sectorEmbedding n (v n) k + Fock.sectorEmbedding n (u n) k) := by
    change Fock.sectorEmbedding n (v n + u n) =ᵐ[Fock.sectorMeasure n] _
    rw [map_add]
    exact Lp.coeFn_add _ _
  constructor
  · rintro ⟨x, hx, hf⟩ n
    have he := (freeForm_weak_iff P x v).mp hf
    rw [hx] at he
    have hw := energyEmbedding_weighted_ae P x n
    rw [hx, he] at hw
    filter_upwards [hw, energyEmbedding_adjoint_ae P (v + u) n, hsum n] with k hw ha hs
    rw [← ha, hs] at hw
    exact (energyWeight_product_iff P n k _ _).mp hw
  · intro h
    let x := (energyEmbedding P).adjoint (v + u)
    have hx : energyEmbedding P x = u := by
      apply lp.ext
      funext n
      apply (Fock.sectorEmbedding n).injective
      apply Lp.ext
      filter_upwards [energyEmbedding_weighted_ae P x n,
        energyEmbedding_adjoint_ae P (v + u) n, hsum n, h n] with k hw ha hs hf
      have he := (energyWeight_product_iff P n k _ _).mpr hf
      rw [hs] at ha
      have hn : (energyWeight P n k : ℂ) ≠ 0 := by
        exact_mod_cast ne_of_gt (zero_lt_one.trans_le (one_le_energyWeight P n k))
      apply mul_left_cancel₀ hn
      exact hw.trans (ha.symm.trans he.symm)
    refine ⟨x, hx, (freeForm_weak_iff P x v).mpr ?_⟩
    rw [hx]

/-- The weighted output must belong to Fock space; sectorwise integrability alone is insufficient. -/
theorem freeHamiltonian_domain_iff (P : Fock.Momentum) (u : Fock.Space) :
    u ∈ (freeHamiltonian P).domain ↔ ∃ v : Fock.Space, ∀ n,
      (fun k => (freeSymbol P n k : ℂ) • Fock.sectorEmbedding n (u n) k)
        =ᵐ[Fock.sectorMeasure n] Fock.sectorEmbedding n (v n) := by
  constructor
  · intro hu
    exact ⟨freeHamiltonian P ⟨u, hu⟩,
      (freeHamiltonian_graph_iff P u _).mp ((freeHamiltonian P).mem_graph ⟨u, hu⟩)⟩
  · rintro ⟨v, hv⟩
    exact (freeHamiltonian P).mem_domain_of_mem_graph ((freeHamiltonian_graph_iff P u v).mpr hv)

theorem freeHamiltonian_ae (P : Fock.Momentum) (u : (freeHamiltonian P).domain) (n : ℕ) :
    (fun k => (freeSymbol P n k : ℂ) • Fock.sectorEmbedding n ((u : Fock.Space) n) k)
      =ᵐ[Fock.sectorMeasure n] Fock.sectorEmbedding n (freeHamiltonian P u n) :=
  (freeHamiltonian_graph_iff P u (freeHamiltonian P u)).mp ((freeHamiltonian P).mem_graph u) n

end Froehlich.Fiber
