module

public import MathPhys.Analysis.Measure.MultiplierCutoff

/-!
# Strong convergence of measurable cutoffs along filters

An exhausting family of measurable sets gives strongly convergent L²
cutoffs along any countably generated filter. The proof uses fixed
representatives under the integral, so no simultaneous choice of
representatives over an uncountable parameter set is needed.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace MathPhys.L2

variable {X H I : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {μ : Measure X} {l : Filter I} [l.IsCountablyGenerated]

theorem cutoff_tendsto_filter (s : I → Set X) (hs : ∀ i, MeasurableSet (s i))
    (hex : ∀ᵐ x ∂μ, ∀ᶠ i in l, x ∈ s i) (f : Lp H 2 μ) :
    Tendsto (fun i => cutoff (s i) (hs i) f) l (𝓝 f) := by
  let F (i : I) (x : X) := ‖(s i).indicator (f : X → H) x - f x‖ ^ 2
  have hm (i : I) : AEStronglyMeasurable (F i) μ :=
    (((Lp.memLp f).aestronglyMeasurable.indicator (hs i)).sub
      (Lp.memLp f).aestronglyMeasurable).norm.pow 2
  have hb (i : I) : ∀ᵐ x ∂μ, ‖F i x‖ ≤ ‖f x‖ ^ 2 := by
    filter_upwards [] with x
    by_cases hx : x ∈ s i <;> simp [F, hx]
  have hl : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) l (𝓝 0) := by
    filter_upwards [hex] with x hx
    apply tendsto_const_nhds.congr'
    exact hx.mono fun i hi => by simp [F, hi]
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp
    (Lp.memLp f)
  have ht := tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖ ^ 2)
    (Eventually.of_forall hm) (Eventually.of_forall hb) hi hl
  have he (i : I) : ‖cutoff (s i) (hs i) f - f‖ ^ 2 = ∫ x, F i x ∂μ := by
    rw [L2.norm_sq (𝕜 := ℂ)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (cutoff (s i) (hs i) f) f, cutoff_ae (s i) (hs i) f]
      with x hx hy
    change ‖(cutoff (s i) (hs i) f - f) x‖ ^ 2 = F i x
    rw [hx, Pi.sub_apply, ← hy]
  have ht' : Tendsto (fun i => ‖cutoff (s i) (hs i) f - f‖ ^ 2) l (𝓝 0) := by
    simpa only [← he, integral_zero] using ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := (Real.continuous_sqrt.tendsto 0).comp ht'
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _),
    Real.sqrt_zero] using h

end MathPhys.L2
