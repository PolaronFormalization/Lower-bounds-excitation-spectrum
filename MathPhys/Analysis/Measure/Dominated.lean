module

public import MathPhys.Analysis.Measure.L2
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Dominated convergence in L²

A square-integrable scalar majorant controls pointwise-convergent,
strongly measurable Hilbert-valued functions. The limit first acquires
L² membership, then convergence follows from the squared-error integral.
No separability assumption on the whole target Hilbert space is needed.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace MathPhys.L2

variable {X H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H]

/-- Almost-everywhere pointwise limits preserve strong measurability. -/
lemma limit_aestronglyMeasurable {fs : ℕ → X → H} {f : X → H}
    (hm : ∀ n, AEStronglyMeasurable (fs n) μ)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => fs n x) atTop (𝓝 (f x))) :
    AEStronglyMeasurable f μ := by
  obtain ⟨g, hg, hlg⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae hm
    (hl.mono (fun x hx => ⟨f x, hx⟩))
  apply hg.aestronglyMeasurable.congr
  filter_upwards [hl, hlg] with x hx hy
  exact tendsto_nhds_unique hy hx

/-- Membership is established before constructing any limit class. -/
lemma dominated_memLp {fs : ℕ → X → H} {f : X → H} {g : X → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (fs n) μ)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => fs n x) atTop (𝓝 (f x)))
    (hg : Measurable g) (hi : Integrable (fun x => g x ^ 2) μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, ‖fs n x‖ ≤ g x) :
    (∀ n, MemLp (fs n) 2 μ) ∧ MemLp f 2 μ := by
  have hgLp : MemLp g 2 μ := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr hi
  have hbf : ∀ᵐ x ∂μ, ‖f x‖ ≤ g x := by
    filter_upwards [hl, ae_all_iff.mpr hb] with x hx hbx
    exact le_of_tendsto hx.norm (Eventually.of_forall hbx)
  constructor
  · intro n
    apply hgLp.of_le (hm n)
    filter_upwards [hb n] with x hx
    exact hx.trans (le_abs_self _)
  · apply hgLp.of_le (limit_aestronglyMeasurable hm hl)
    filter_upwards [hbf] with x hx
    exact hx.trans (le_abs_self _)

/-- Dominated convergence in the actual L² classes. -/
lemma tendsto_toLp_of_dominated {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 H]
    {fs : ℕ → X → H} {f : X → H} {g : X → ℝ}
    (hm : ∀ n, AEStronglyMeasurable (fs n) μ)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => fs n x) atTop (𝓝 (f x)))
    (hg : Measurable g) (hi : Integrable (fun x => g x ^ 2) μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, ‖fs n x‖ ≤ g x) :
    ∃ (hs : ∀ n, MemLp (fs n) 2 μ) (hf : MemLp f 2 μ),
      Tendsto (fun n => ‖(hs n).toLp (fs n) - hf.toLp f‖) atTop (𝓝 0) := by
  obtain ⟨hs, hf⟩ := dominated_memLp hm hl hg hi hb
  refine ⟨hs, hf, ?_⟩
  have hbf : ∀ᵐ x ∂μ, ‖f x‖ ≤ g x := by
    filter_upwards [hl, ae_all_iff.mpr hb] with x hx hbx
    exact le_of_tendsto hx.norm (Eventually.of_forall hbx)
  have hbound : ∀ n, ∀ᵐ x ∂μ, ‖‖fs n x - f x‖ ^ 2‖ ≤ 4 * g x ^ 2 := by
    intro n
    filter_upwards [hb n, hbf] with x hn hfx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hg0 : 0 ≤ g x := (norm_nonneg _).trans hn
    have hdiff : ‖fs n x - f x‖ ≤ 2 * g x := by
      exact (norm_sub_le _ _).trans (by linarith)
    have hsq := mul_self_le_mul_self (norm_nonneg _) hdiff
    nlinarith
  have hsquare : Tendsto (fun n => ∫ x, ‖fs n x - f x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (fun x => 4 * g x ^ 2)
      (fun n => ((hm n).sub hf.aestronglyMeasurable).norm.pow 2)
      (hi.const_mul 4) hbound (hl.mono (fun x hx => by
        simpa using ((hx.sub_const (f x)).norm.pow 2)))
    simpa using h
  have hnormsq : Tendsto (fun n => ‖(hs n).toLp (fs n) - hf.toLp f‖ ^ 2)
      atTop (𝓝 0) := by
    have he (n : ℕ) : ‖(hs n).toLp (fs n) - hf.toLp f‖ ^ 2 =
        ∫ x, ‖fs n x - f x‖ ^ 2 ∂μ := by
      rw [norm_sq (𝕜 := 𝕜)]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub ((hs n).toLp (fs n)) (hf.toLp f),
        (hs n).coeFn_toLp, hf.coeFn_toLp] with x hx hn hfx
      rw [hx, Pi.sub_apply, hn, hfx]
    simpa only [he] using hsquare
  have h := (Real.continuous_sqrt.tendsto 0).comp hnormsq
  simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using h

end MathPhys.L2
