module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Strong continuity of bounded multipliers

Uniformly bounded coefficients which vary pointwise continuously induce
strongly continuous operators on L². The operator norm need not vary
continuously: dominated convergence is applied to each fixed input vector.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace MathPhys.L2

variable {T X H : Type*} [TopologicalSpace T] [FirstCountableTopology T]
  [MeasurableSpace X] {μ : Measure X} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Pointwise continuous, uniformly bounded scalar multipliers are strongly continuous. -/
theorem continuous_boundedMultiplier (a : T → X → ℂ)
    (ha : ∀ t, Measurable (a t)) (hc : ∀ x, Continuous (fun t => a t x))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ t x, ‖a t x‖ ≤ C) (u : Lp H 2 μ) :
    Continuous (fun t => boundedMultiplier (a t) (ha t)
      (Eventually.of_forall (hb t)) u) := by
  apply continuous_iff_continuousAt.mpr
  intro t₀
  let M := fun t => boundedMultiplier (a t) (ha t)
    (Eventually.of_forall (hb t)) u
  have hnorm (t : T) : ‖M t - M t₀‖ ^ 2 =
      ∫ x, ‖(a t x - a t₀ x) • u x‖ ^ 2 ∂μ := by
    rw [norm_sq (𝕜 := ℂ)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (M t) (M t₀),
      boundedMultiplier_ae (a t) (ha t) (Eventually.of_forall (hb t)) u,
      boundedMultiplier_ae (a t₀) (ha t₀) (Eventually.of_forall (hb t₀)) u]
      with x hs ht ht₀
    change ‖(M t - M t₀) x‖ ^ 2 = _
    rw [hs, Pi.sub_apply, ← ht, ← ht₀, sub_smul]
  have hbound (t : T) (x : X) :
      ‖‖(a t x - a t₀ x) • u x‖ ^ 2‖ ≤ (2 * C) ^ 2 * ‖u x‖ ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), norm_smul, mul_pow]
    have h : ‖a t x - a t₀ x‖ ≤ 2 * C :=
      (norm_sub_le (a t x) (a t₀ x)).trans (by linarith [hb t x, hb t₀ x])
    exact mul_le_mul_of_nonneg_right
      (sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr h) (sq_nonneg _)
  have hlim : Tendsto (fun t => ∫ x, ‖(a t x - a t₀ x) • u x‖ ^ 2 ∂μ)
      (𝓝 t₀) (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence
      (fun x => (2 * C) ^ 2 * ‖u x‖ ^ 2)
      (Eventually.of_forall (fun t =>
        (((ha t).sub (ha t₀)).aestronglyMeasurable.smul
          (Lp.memLp u).aestronglyMeasurable).norm.pow 2))
      (Eventually.of_forall (fun t => Eventually.of_forall (hbound t)))
      (((Lp.memLp u).integrable_norm_pow (p := 2) (by norm_num)).const_mul ((2 * C) ^ 2))
      (Eventually.of_forall (fun x => by
        simpa using (((hc x).continuousAt (x := t₀)).sub_const
          (a t₀ x) |>.smul_const (u x)).norm.pow 2))
    simpa using h
  have hs : Tendsto (fun t => ‖M t - M t₀‖ ^ 2) (𝓝 t₀) (𝓝 0) := by
    simpa only [hnorm] using hlim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := (Real.continuous_sqrt.tendsto 0).comp hs
  simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using h

end MathPhys.L2
