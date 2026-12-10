module

public import Froehlich.Gross.Energy
public import Froehlich.Gross.Cutoff

/-!
# Convergence of the finite Gross energy shift

For finite ultraviolet cutoff the scalar is the ordinary L² expression
`‖bΛ‖² + 2 Re⟪bΛ,vΛ⟫`. It equals the cutoff integral of the explicit
energy density and converges to the infinite-cutoff shift by dominated
convergence. This verifies the scalar normalization of the transformation.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped NNReal Topology InnerProductSpace

namespace Froehlich.Gross

/-- Scalar shift for the actual finite-cutoff displacement. -/
def cutoffEnergyShift (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (Λ : ℝ) : ℝ :=
  ‖cutoffCoefficientL2 α K hK Λ‖ ^ 2 +
    2 * (⟪cutoffCoefficientL2 α K hK Λ, cutoffL2 α Λ⟫_ℂ).re

theorem cutoffEnergyShift_eq_integral (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (Λ : ℝ) :
    cutoffEnergyShift α K hK Λ =
      ∫ k, (closedBall 0 Λ).indicator (energyDensity α K) k := by
  let b := cutoffCoefficientL2 α K hK Λ
  let v := cutoffL2 α Λ
  have hb : Integrable (fun k : Fock.Momentum => ‖b k‖ ^ 2) volume :=
    (Lp.memLp b).integrable_norm_pow (p := 2) (by norm_num)
  have hi := MeasureTheory.L2.integrable_inner (𝕜 := ℂ) b v
  have hire : Integrable (fun k : Fock.Momentum => (⟪b k, v k⟫_ℂ).re) volume := hi.re
  have hir := integral_re hi
  change (∫ k, (⟪b k, v k⟫_ℂ).re) = (∫ k, ⟪b k, v k⟫_ℂ).re at hir
  change ‖b‖ ^ 2 + 2 * (⟪b, v⟫_ℂ).re = _
  rw [MathPhys.L2.norm_sq (𝕜 := ℂ), MeasureTheory.L2.inner_def, ← hir,
    ← integral_const_mul, ← integral_add hb (hire.const_mul 2)]
  apply integral_congr_ae
  filter_upwards [cutoffCoefficientL2_ae α K hK Λ, cutoffL2_ae α Λ] with k hk hv
  change ‖cutoffCoefficientL2 α K hK Λ k‖ ^ 2 +
    2 * (⟪cutoffCoefficientL2 α K hK Λ k, cutoffL2 α Λ k⟫_ℂ).re = _
  rw [hk, hv]
  by_cases h : ‖k‖ ≤ Λ
  · simp only [h, ite_true, cutoffFormFactor, Set.indicator, mem_closedBall, dist_zero_right,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, RCLike.inner_apply', Complex.conj_ofReal,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, energyDensity]
    ring
  · simp [h, cutoffFormFactor, Set.indicator]

theorem cutoffEnergyShift_tendsto (α : ℝ≥0) (K : ℝ) (hK : 0 < K) :
    Tendsto (cutoffEnergyShift α K hK) atTop (𝓝 (energyShift α K)) := by
  have hm (Λ : ℝ) : AEStronglyMeasurable
      ((closedBall (0 : Fock.Momentum) Λ).indicator (energyDensity α K)) volume :=
    ((energyDensity_measurable α K).indicator measurableSet_closedBall).aestronglyMeasurable
  have hb (Λ : ℝ) : ∀ᵐ k : Fock.Momentum ∂volume,
      ‖(closedBall 0 Λ).indicator (energyDensity α K) k‖ ≤ ‖energyDensity α K k‖ :=
    Eventually.of_forall fun k => norm_indicator_le_norm_self _ _
  have hl : ∀ᵐ k : Fock.Momentum ∂volume,
      Tendsto (fun Λ : ℝ => (closedBall 0 Λ).indicator (energyDensity α K) k) atTop
        (𝓝 (energyDensity α K k)) := by
    filter_upwards [] with k
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ‖k‖] with Λ hΛ
    simp [Set.indicator, hΛ]
  have h := tendsto_integral_filter_of_dominated_convergence
    (fun k => ‖energyDensity α K k‖) (Eventually.of_forall hm) (Eventually.of_forall hb)
    (energyDensity_integrable α K hK).norm hl
  convert h using 1
  · ext Λ
    exact cutoffEnergyShift_eq_integral α K hK Λ
  · rfl

theorem cutoff_inner_eq (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (Λ : ℝ) :
    ⟪coefficientL2 α K hK, cutoffL2 α Λ⟫_ℂ =
      ⟪cutoffCoefficientL2 α K hK Λ, cutoffL2 α Λ⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coefficientL2_ae α K hK, cutoffCoefficientL2_ae α K hK Λ,
    cutoffL2_ae α Λ] with k hb hc hv
  rw [hb, hc, hv]
  by_cases h : ‖k‖ ≤ Λ <;> simp [h, cutoffFormFactor]

/-- A fixed full dressing has the same limiting scalar under cutoff interactions. -/
theorem fixedDressingEnergy_tendsto (α : ℝ≥0) (K : ℝ) (hK : 0 < K) :
    Tendsto (fun Λ => ‖coefficientL2 α K hK‖ ^ 2 +
      2 * (⟪coefficientL2 α K hK, cutoffL2 α Λ⟫_ℂ).re) atTop
      (𝓝 (energyShift α K)) := by
  have hn := (cutoffCoefficientL2_tendsto α K hK).norm.pow 2
  have he := ((cutoffEnergyShift_tendsto α K hK).sub hn).add_const
    (‖coefficientL2 α K hK‖ ^ 2)
  simp only [sub_add_cancel] at he
  apply he.congr'
  filter_upwards [] with Λ
  rw [cutoffEnergyShift, cutoff_inner_eq]
  ring

end Froehlich.Gross
