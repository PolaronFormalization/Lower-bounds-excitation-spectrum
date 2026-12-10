module

public import MathPhys.Analysis.Spaces.HilbertSum

/-!
# Dominated limits in Hilbert direct sums

Coordinatewise convergence and a common square-summable norm bound
imply convergence in Hilbert-sum norm. The parameter may be an arbitrary
filter; no countability or monotonicity of the approximating family is needed.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology ENNReal

namespace lp

variable {T ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  {l : Filter T}

theorem tendsto_of_dominated (z : T → lp E 2) (u : lp E 2) {b : ι → ℝ}
    (hb : Summable (fun i => b i ^ 2)) (hbound : ∀ t i, ‖z t i‖ ≤ b i)
    (hu : ∀ i, ‖u i‖ ≤ b i) (hl : ∀ i, Tendsto (fun t => z t i) l (𝓝 (u i))) :
    Tendsto z l (𝓝 u) := by
  have hsq (w : lp E 2) : ‖w‖ ^ 2 = ∑' i, ‖w i‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      norm_rpow_eq_tsum (show 0 < (2 : ℝ≥0∞).toReal by norm_num) w
  have hd (t : T) (i : ι) : ‖‖z t i - u i‖ ^ 2‖ ≤ 4 * b i ^ 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h0 : 0 ≤ b i := (norm_nonneg _).trans (hu i)
    have h : ‖z t i - u i‖ ≤ 2 * b i :=
      (norm_sub_le _ _).trans (by linarith [hbound t i, hu i])
    have h' := mul_self_le_mul_self (norm_nonneg _) h
    nlinarith
  have hs : Tendsto (fun t => ‖z t - u‖ ^ 2) l (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (hb.mul_left 4)
      (fun i => by simpa using (((hl i).sub_const (u i)).norm.pow 2))
      (Eventually.of_forall hd)
    simp_rw [hsq]
    simpa only [coeFn_sub, Pi.sub_apply, tsum_zero] using h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := (Real.continuous_sqrt.tendsto 0).comp hs
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _),
    Real.sqrt_zero] using h

end lp
