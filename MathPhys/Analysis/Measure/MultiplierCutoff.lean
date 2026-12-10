module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Measurable cutoffs in L²

Multiplication by the indicator of a measurable set is a contraction.
An exhausting sequence of such cutoffs converges strongly to the identity.
The proof uses dominated convergence for the squared L² norm, and applies
to Hilbert-valued functions without a separability assumption on the space.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace MathPhys.L2

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {μ : Measure X}

/-- Pointwise convergence with an L² majorant implies convergence in L². -/
theorem tendsto_of_dominated {fs : ℕ → Lp H 2 μ} {f : Lp H 2 μ} {g : X → ℝ}
    (hi : Integrable (fun x => g x ^ 2) μ)
    (hb : ∀ n, ∀ᵐ x ∂μ, ‖fs n x‖ ≤ g x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => fs n x) atTop (𝓝 (f x))) :
    Tendsto fs atTop (𝓝 f) := by
  have hbf : ∀ᵐ x ∂μ, ‖f x‖ ≤ g x := by
    filter_upwards [hl, ae_all_iff.mpr hb] with x hx hbx
    exact le_of_tendsto hx.norm (Eventually.of_forall hbx)
  have hbound : ∀ n, ∀ᵐ x ∂μ, ‖‖fs n x - f x‖ ^ 2‖ ≤ 4 * g x ^ 2 := by
    intro n
    filter_upwards [hb n, hbf] with x hn hfx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hg0 : 0 ≤ g x := (norm_nonneg _).trans hn
    have hdiff : ‖fs n x - f x‖ ≤ 2 * g x := (norm_sub_le _ _).trans (by linarith)
    have hsq := mul_self_le_mul_self (norm_nonneg _) hdiff
    nlinarith
  have hsquare : Tendsto (fun n => ∫ x, ‖fs n x - f x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (fun x => 4 * g x ^ 2)
      (fun n => ((Lp.memLp (fs n)).aestronglyMeasurable.sub
        (Lp.memLp f).aestronglyMeasurable).norm.pow 2)
      (hi.const_mul 4) hbound (hl.mono (fun x hx => by
        simpa using ((hx.sub_const (f x)).norm.pow 2)))
    simpa using h
  have hnormsq (n : ℕ) : ‖fs n - f‖ ^ 2 = ∫ x, ‖fs n x - f x‖ ^ 2 ∂μ := by
    rw [L2.norm_sq (𝕜 := ℂ)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (fs n) f] with x hx
    rw [hx]
    rfl
  have h := (Real.continuous_sqrt.tendsto 0).comp hsquare
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def, ← hnormsq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _),
    Real.sqrt_zero] using h

/-- Multiplication by a measurable indicator. -/
def cutoff (s : Set X) (hs : MeasurableSet s) : Lp H 2 μ →L[ℂ] Lp H 2 μ :=
  boundedMultiplier (s.indicator (fun _ => (1 : ℂ)))
    (measurable_const.indicator hs) (C := 1)
    (Eventually.of_forall (fun x => by by_cases hx : x ∈ s <;> simp [hx]))

theorem cutoff_ae (s : Set X) (hs : MeasurableSet s) (f : Lp H 2 μ) :
    s.indicator (f : X → H) =ᵐ[μ] cutoff s hs f := by
  have h := boundedMultiplier_ae (s.indicator (fun _ => (1 : ℂ)))
    (measurable_const.indicator hs) (C := 1)
    (Eventually.of_forall (fun x => by by_cases hx : x ∈ s <;> simp [hx])) f
  convert h using 1
  · ext x
    by_cases hx : x ∈ s <;> simp [hx]
  · rfl

theorem cutoff_norm_le (s : Set X) (hs : MeasurableSet s) (f : Lp H 2 μ) :
    ‖cutoff s hs f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [cutoff_ae s hs f] with x hx
  rw [← hx]
  exact norm_indicator_le_norm_self _ _

theorem cutoff_opNorm_le (s : Set X) (hs : MeasurableSet s) :
    ‖cutoff (H := H) (μ := μ) s hs‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by
    intro f
    simpa only [one_mul] using cutoff_norm_le s hs f)

/-- Every point is eventually included; monotonicity of the sets is unnecessary. -/
theorem cutoff_tendsto (s : ℕ → Set X) (hs : ∀ n, MeasurableSet (s n))
    (hex : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∈ s n) (f : Lp H 2 μ) :
    Tendsto (fun n => cutoff (s n) (hs n) f) atTop (𝓝 f) := by
  apply tendsto_of_dominated (g := fun x => ‖f x‖)
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp (Lp.memLp f))
  · intro n
    filter_upwards [cutoff_ae (s n) (hs n) f] with x hx
    rw [← hx]
    exact norm_indicator_le_norm_self _ _
  · filter_upwards [hex, ae_all_iff.mpr (fun n => cutoff_ae (s n) (hs n) f)] with x hx he
    apply tendsto_const_nhds.congr'
    exact hx.mono (fun n hn => by
      change f x = cutoff (s n) (hs n) f x
      rw [← he n, Set.indicator_of_mem hn])

end MathPhys.L2
