module

public import MathPhys.QFT.Fock.RealMultiplier
public import MathPhys.QFT.Fock.Momentum

/-!
# Second quantization of real one-particle multipliers

The second-quantized symbol is the sum of the one-particle coefficient
over the configuration. Its maximal Fock multiplication operator is
self-adjoint. Field momentum is obtained from the three coordinate
functions, so its full domain includes global sector square summability.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace Fock

/-- Sum of a one-particle observable over a bosonic configuration. -/
def additiveSymbol (m : Momentum → ℝ) (n : ℕ) (k : Configuration n) : ℝ := ∑ i, m (k i)

theorem additiveSymbol_measurable (m : Momentum → ℝ) (hm : Measurable m) (n : ℕ) :
    Measurable (additiveSymbol m n) := by
  exact Finset.measurable_sum _ (fun i _ => hm.comp (measurable_pi_apply i))

theorem additiveSymbol_permutation (m : Momentum → ℝ) (n : ℕ)
    (τ : Equiv.Perm (Fin n)) (k : Configuration n) :
    additiveSymbol m n (fun i => k (τ i)) = additiveSymbol m n k :=
  Equiv.sum_comp τ (fun i => m (k i))

/-- Maximal second quantization of a measurable real one-particle multiplication coefficient. -/
def secondQuantization (m : Momentum → ℝ) (hm : Measurable m) : Space →ₗ.[ℂ] Space :=
  realMultiplier (additiveSymbol m) (additiveSymbol_measurable m hm) (additiveSymbol_permutation m)

theorem secondQuantization_isSelfAdjoint (m : Momentum → ℝ) (hm : Measurable m) :
    IsSelfAdjoint (secondQuantization m hm) := realMultiplier_isSelfAdjoint _ _ _

theorem secondQuantization_graph_iff (m : Momentum → ℝ) (hm : Measurable m) (u v : Space) :
    (u,v) ∈ (secondQuantization m hm).graph ↔ ∀ n,
      (fun k => (additiveSymbol m n k : ℂ) • sectorEmbedding n (u n) k)
        =ᵐ[sectorMeasure n] sectorEmbedding n (v n) := realMultiplier_graph_iff _ _ _ u v

/-- The maximal field momentum component, with symbol `Σᵢ kᵢⱼ`. -/
def momentum (j : Fin 3) : Space →ₗ.[ℂ] Space :=
  secondQuantization (fun k => k j) (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) j).measurable

theorem momentum_isSelfAdjoint (j : Fin 3) : IsSelfAdjoint (momentum j) :=
  secondQuantization_isSelfAdjoint _ _

theorem momentum_graph_iff (j : Fin 3) (u v : Space) :
    (u,v) ∈ (momentum j).graph ↔ ∀ n,
      (fun k => (sectorMomentum n k j : ℂ) • sectorEmbedding n (u n) k)
        =ᵐ[sectorMeasure n] sectorEmbedding n (v n) := by
  rw [momentum,secondQuantization_graph_iff]
  have he (n : ℕ) (k : Configuration n) : additiveSymbol (fun k => k j) n k = sectorMomentum n k j := by
    simp [additiveSymbol,sectorMomentum]
  simp_rw [he]

end Fock
