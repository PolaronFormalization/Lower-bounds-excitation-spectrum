module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Continuity in Hilbert direct sums

Coordinatewise continuity implies norm continuity when a single
square-summable sequence bounds the coordinate norms. This is the
dominated convergence criterion for Hilbert direct sums.
-/

@[expose] public section

open Filter
open scoped Topology ENNReal

namespace lp

variable {T ι : Type*} [TopologicalSpace T] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)]

/-- A square-summable coordinate majorant upgrades coordinate continuity to norm continuity. -/
theorem continuous_of_dominated (z : T → lp E 2) {b : ι → ℝ}
    (hb : Summable (fun i => b i ^ 2)) (hbound : ∀ t i, ‖z t i‖ ≤ b i)
    (hc : ∀ i, Continuous (fun t => z t i)) : Continuous z := by
  apply continuous_iff_continuousAt.mpr
  intro t₀
  have hsq (w : lp E 2) : ‖w‖ ^ 2 = ∑' i, ‖w i‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      norm_rpow_eq_tsum (show 0 < (2 : ℝ≥0∞).toReal by norm_num) w
  have hdom (t : T) (i : ι) : ‖‖z t i - z t₀ i‖ ^ 2‖ ≤ 4 * b i ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h0 : 0 ≤ b i := (norm_nonneg _).trans (hbound t i)
    have h : ‖z t i - z t₀ i‖ ≤ 2 * b i :=
      (norm_sub_le _ _).trans (by linarith [hbound t i, hbound t₀ i])
    have h' := mul_self_le_mul_self (norm_nonneg _) h
    nlinarith
  have hs : Tendsto (fun t => ‖z t - z t₀‖ ^ 2) (𝓝 t₀) (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (hb.mul_left 4)
      (fun i => by
        simpa using (((hc i).continuousAt (x := t₀)).sub_const (z t₀ i)).norm.pow 2)
      (Eventually.of_forall hdom)
    simp_rw [hsq]
    simpa only [coeFn_sub, Pi.sub_apply, tsum_zero] using h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := (Real.continuous_sqrt.tendsto 0).comp hs
  simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using h

end lp
