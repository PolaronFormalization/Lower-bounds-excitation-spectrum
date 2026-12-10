module

public import Froehlich.Fiber.Gross.ConvolutionLimit
public import Froehlich.Gross.CutoffConvolution

/-!
# The singular second-moment annihilation in Gross coordinates

The coefficient `|k|² b(k)` is generally not in one-particle L². Its actual
finite ultraviolet cutoffs nevertheless converge after annihilation on
the complete free graph carrier. The convolution estimate constructs this
limit with norm at most half the square root of the explicit tail constant.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology InnerProductSpace NNReal

namespace Froehlich.Fiber.Gross

/-- The singular annihilation action, defined by the literal ultraviolet cutoff limit. -/
def singularAnnihilation (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (P : Fock.Momentum) :
    Fock.Space →L[ℂ] Fock.Space :=
  annihilationLimit P (Froehlich.Gross.singularApproximation α K hK)

theorem singularAnnihilation_tendsto (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (P : Fock.Momentum) :
    Tendsto (fun Λ => annihilationGraph P (Froehlich.Gross.singularCutoffL2 α K Λ)) atTop
      (𝓝 (singularAnnihilation α K hK P)) :=
  annihilationGraph_tendsto P (Froehlich.Gross.singularApproximation α K hK)

/-- The ultraviolet error is uniform in total momentum in the shifted graph norm. -/
theorem singularAnnihilation_error (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (P : Fock.Momentum)
    (Λ : ℝ) (hΛ : K ≤ Λ) :
    ‖singularAnnihilation α K hK P - annihilationGraph P (Froehlich.Gross.singularCutoffL2 α K Λ)‖ ≤
      (1 / 2 : ℝ) * Real.sqrt (Froehlich.Gross.convolutionError α Λ) :=
  annihilationLimit_error P (Froehlich.Gross.singularApproximation α K hK) Λ Λ hΛ le_rfl

private theorem singularCutoff_at_lower (α : ℝ≥0) (K : ℝ) :
    Froehlich.Gross.singularCutoffL2 α K K = 0 := by
  apply Lp.ext
  filter_upwards [Froehlich.Gross.singularCutoffL2_ae α K K,
    Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure Fock.Momentum))] with k hk hz
  rw [hk, hz]
  by_cases h : ‖k‖ ≤ K
  · simp [h, Froehlich.Gross.singularCoefficient, Froehlich.Gross.coefficient, not_lt.mpr h]
  · simp [h]

theorem singularAnnihilation_norm_le (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (P : Fock.Momentum) :
    ‖singularAnnihilation α K hK P‖ ≤
      (1 / 2 : ℝ) * Real.sqrt (Froehlich.Gross.convolutionError α K) := by
  have h := singularAnnihilation_error α K hK P K le_rfl
  simpa only [singularCutoff_at_lower, annihilationGraph_zero, sub_zero] using h

/-- The limit consists of actual original annihilation actions on the physical graph vector. -/
theorem singularAnnihilation_apply_tendsto (α : ℝ≥0) (K : ℝ) (hK : 0 < K)
    (P : Fock.Momentum) (u : Fock.Space) :
    Tendsto (fun Λ => Fock.annihilationOnRoot (Froehlich.Gross.singularCutoffL2 α K Λ)
      (graphNumberInput P u)) atTop (𝓝 (singularAnnihilation α K hK P u)) :=
  annihilationLimit_apply_tendsto P (Froehlich.Gross.singularApproximation α K hK) u

end Froehlich.Fiber.Gross
