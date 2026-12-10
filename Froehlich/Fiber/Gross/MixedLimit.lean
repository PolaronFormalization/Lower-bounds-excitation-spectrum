module

public import Froehlich.Fiber.Gross.MixedPairing
public import Froehlich.Fiber.Gross.Singular
public import Froehlich.Gross.Cancellation
public import MathPhys.QFT.Fock.SmearingContinuity

/-!
# The singular mixed pairing obtained from ultraviolet cutoffs

At finite cutoff the weak creation commutator is an identity of ordinary
L²-smeared fields. The first momentum moments converge in one-particle
L², while their summed second moment converges after annihilation in the
free graph norm. Passing to these proved limits identifies the infinite
Gross cross form with its explicit graph action.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology InnerProductSpace NNReal

namespace Froehlich.Fiber.Gross

theorem cutoffMixed_pairing (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (Λ : ℝ)
    (P : Fock.Momentum) (u : EnergySpace P) (v : Fock.Space) :
    (∑ j : Fin 3,
      (⟪kinetic P j u, (kineticEnergy P).annihilationMap
        (Froehlich.Gross.cutoffMomentumCoefficient α K hK Λ j) (graphEnergyInput P v)⟫_ℂ +
      ⟪(kineticEnergy P).annihilationMap
        (Froehlich.Gross.cutoffMomentumCoefficient α K hK Λ j) u,
          kinetic P j (graphEnergyInput P v)⟫_ℂ)) =
      ⟪energyEmbedding P u,
        -(∑ j : Fin 3, fieldMomentumGraph P j (Froehlich.Gross.cutoffMomentumCoefficient α K hK Λ j) v) -
          annihilationGraph P (Froehlich.Gross.singularCutoffL2 α K Λ) v⟫_ℂ := by
  rw [← Froehlich.Gross.secondCutoff_sum α K Λ, annihilationGraph_sum]
  simp only [sum_apply, inner_sub_right, inner_neg_right, inner_sum,
    ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [inner_sub_right, inner_neg_right] using mixedGraph_pairing P j
    (Froehlich.Gross.secondCutoffL2 α K Λ j) (Froehlich.Gross.cutoffMomentumCoefficient α K hK Λ j)
    (Froehlich.Gross.cutoff_momentum_ae α K hK Λ j) u v

/-- The complete cross form equals its actual singular graph action. -/
theorem mixedLimit_pairing (α : ℝ≥0) (K : ℝ) (hK : 0 < K)
    (P : Fock.Momentum) (u : EnergySpace P) (v : Fock.Space) :
    (∑ j : Fin 3,
      (⟪kinetic P j u, (kineticEnergy P).annihilationMap
        (Froehlich.Gross.momentumCoefficient α K hK j) (graphEnergyInput P v)⟫_ℂ +
      ⟪(kineticEnergy P).annihilationMap (Froehlich.Gross.momentumCoefficient α K hK j) u,
        kinetic P j (graphEnergyInput P v)⟫_ℂ)) =
      ⟪energyEmbedding P u,
        -(∑ j : Fin 3, fieldMomentumGraph P j (Froehlich.Gross.momentumCoefficient α K hK j) v) -
          singularAnnihilation α K hK P v⟫_ℂ := by
  have hleft := tendsto_finsetSum Finset.univ (fun j (_ : j ∈ Finset.univ) => by
    have hj := (kineticEnergy P).annihilationMap_coefficient_lipschitz.continuous.continuousAt.tendsto.comp
      (Froehlich.Gross.cutoffMomentumCoefficient_tendsto α K hK j)
    have hjv := (ContinuousLinearMap.apply ℂ Fock.Space (graphEnergyInput P v)).continuous.continuousAt.tendsto.comp hj
    have hju := (ContinuousLinearMap.apply ℂ Fock.Space u).continuous.continuousAt.tendsto.comp hj
    exact ((tendsto_const_nhds (x := kinetic P j u)).inner (𝕜 := ℂ) hjv).add
      (hju.inner (𝕜 := ℂ) (tendsto_const_nhds (x := kinetic P j (graphEnergyInput P v)))))
  have hm := tendsto_finsetSum Finset.univ (fun j (_ : j ∈ Finset.univ) => by
    have hj := (fieldMomentumGraph_lipschitz P j).continuous.continuousAt.tendsto.comp
      (Froehlich.Gross.cutoffMomentumCoefficient_tendsto α K hK j)
    exact (ContinuousLinearMap.apply ℂ Fock.Space v).continuous.continuousAt.tendsto.comp hj)
  have ha := (ContinuousLinearMap.apply ℂ Fock.Space v).continuous.continuousAt.tendsto.comp
    (singularAnnihilation_tendsto α K hK P)
  have hright := (tendsto_const_nhds (x := energyEmbedding P u)).inner (𝕜 := ℂ) (hm.neg.sub ha)
  simp only [ContinuousLinearMap.apply_apply, Function.comp_def] at hleft hright
  apply tendsto_nhds_unique hleft
  convert hright using 1
  funext Λ
  exact cutoffMixed_pairing α K hK Λ P u v

end Froehlich.Fiber.Gross
