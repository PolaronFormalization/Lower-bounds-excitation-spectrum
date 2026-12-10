module

public import MathPhys.QFT.Fock.SecondQuantization
public import MathPhys.QFT.Fock.SupportCutoff

/-!
# Support cutoffs for additive observables

On vectors supported where every one-particle coefficient is bounded,
the maximal unbounded additive multiplier equals its bounded-coefficient
version. This support statement is essential: signed individual
coefficients can cancel in their sum, so truncating the coefficient
alone need not approximate every vector in the total observable domain.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace Fock

/-- Coefficients agreeing on the one-particle support give the same entire maximal graph there. -/
theorem secondQuantization_graph_on_support
    (s : Set Momentum) (hs : MeasurableSet s)
    (m p : Momentum → ℝ) (hm : Measurable m) (hp : Measurable p)
    (he : ∀ k ∈ s, m k = p k) (u v : Space) (hu : supportCutoff s hs u = u) :
    (u,v) ∈ (secondQuantization m hm).graph ↔ (u,v) ∈ (secondQuantization p hp).graph := by
  have hprod (n : ℕ) :
      (fun k => (additiveSymbol m n k : ℂ) • sectorEmbedding n (u n) k) =ᵐ[sectorMeasure n]
        fun k => (additiveSymbol p n k : ℂ) • sectorEmbedding n (u n) k := by
    have h := supportCutoff_ae s hs u n
    rw [hu] at h
    filter_upwards [h] with k hk
    by_cases hks : k ∈ configurationSupport s n
    · have he' : additiveSymbol m n k = additiveSymbol p n k :=
        Finset.sum_congr rfl (fun i _ => he (k i) (hks i))
      rw [he']
    · have hz : sectorEmbedding n (u n) k = 0 := by
        rw [Set.indicator_of_notMem hks] at hk
        exact hk.symm
      rw [hz,smul_zero,smul_zero]
  rw [secondQuantization_graph_iff,secondQuantization_graph_iff]
  exact forall_congr' (fun n => (Filter.EventuallyEq.congr_left (hprod n)))

/-- The region on which a one-particle observable is at most `R` in absolute value. -/
def observableSupport (m : Momentum → ℝ) (R : ℕ) : Set Momentum := {k | |m k| ≤ R}

theorem observableSupport_measurable (m : Momentum → ℝ) (hm : Measurable m) (R : ℕ) :
    MeasurableSet (observableSupport m R) := measurableSet_le (continuous_abs.measurable.comp hm) measurable_const

/-- The bounded coefficient used on the matching all-particle support. -/
def observableCutoff (m : Momentum → ℝ) (R : ℕ) : Momentum → ℝ :=
  (observableSupport m R).indicator m

theorem observableCutoff_measurable (m : Momentum → ℝ) (hm : Measurable m) (R : ℕ) :
    Measurable (observableCutoff m R) := hm.indicator (observableSupport_measurable m hm R)

theorem observableCutoff_bound (m : Momentum → ℝ) (R : ℕ) (k : Momentum) :
    |observableCutoff m R k| ≤ R := by
  by_cases hk : k ∈ observableSupport m R
  · rw [observableCutoff,Set.indicator_of_mem hk]
    exact hk
  · simp only [observableCutoff,Set.indicator_of_notMem hk,abs_zero,Nat.cast_nonneg]

theorem observableCutoff_eq (m : Momentum → ℝ) (R : ℕ) (k : Momentum)
    (hk : k ∈ observableSupport m R) : observableCutoff m R k = m k :=
  Set.indicator_of_mem hk _

theorem observableSupport_exhausts (m : Momentum → ℝ) (k : Momentum) :
    ∀ᶠ R : ℕ in atTop, k ∈ observableSupport m R :=
  (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually
    (eventually_ge_atTop |m k|)

/-- The truncated coefficient multiplies the truncated vector to the truncated true product. -/
theorem observableCutoff_product (m : Momentum → ℝ) (hm : Measurable m) (R : ℕ)
    (f mf : OneParticleSpace) (hf : (fun k => (m k : ℂ) * f k) =ᵐ[volume] mf) :
    (fun k => (observableCutoff m R k : ℂ) *
      MathPhys.L2.cutoff (observableSupport m R) (observableSupport_measurable m hm R) f k)
      =ᵐ[volume]
      MathPhys.L2.cutoff (observableSupport m R) (observableSupport_measurable m hm R) mf := by
  filter_upwards [hf,MathPhys.L2.cutoff_ae (observableSupport m R)
    (observableSupport_measurable m hm R) f,
    MathPhys.L2.cutoff_ae (observableSupport m R) (observableSupport_measurable m hm R) mf]
    with k hf hq hmq
  rw [← hq,← hmq]
  by_cases hk : k ∈ observableSupport m R
  · rw [Set.indicator_of_mem hk,Set.indicator_of_mem hk,observableCutoff_eq m R k hk,hf]
  · rw [Set.indicator_of_notMem hk,Set.indicator_of_notMem hk,mul_zero]

end Fock
