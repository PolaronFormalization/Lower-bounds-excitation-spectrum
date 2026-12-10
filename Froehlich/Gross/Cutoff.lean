module

public import Froehlich.Gross.Momentum
public import Froehlich.Gross.Singular
public import MathPhys.Analysis.Measure.CutoffLimit

/-!
# Ultraviolet approximations of the Gross coefficient

Closed-ball cutoffs give ordinary L² vectors for the dressing and its first
and second momentum moments. The first two converge strongly as the upper
cutoff tends to infinity. The second moment is retained as a cutoff family
for the free-graph annihilation limit.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory Filter
open scoped NNReal Topology

namespace Froehlich.Gross

/-- Dressing with a finite ultraviolet cutoff. -/
def cutoffCoefficientL2 (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (Λ : ℝ) : Fock.OneParticleSpace :=
  MathPhys.L2.cutoff (closedBall 0 Λ) measurableSet_closedBall (coefficientL2 α K hK)

theorem cutoffCoefficientL2_ae (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (Λ : ℝ) :
    cutoffCoefficientL2 α K hK Λ =ᵐ[volume]
      fun k => if ‖k‖ ≤ Λ then (coefficient α K k : ℂ) else 0 := by
  filter_upwards [MathPhys.L2.cutoff_ae (closedBall 0 Λ) measurableSet_closedBall
    (coefficientL2 α K hK), coefficientL2_ae α K hK] with k hk hb
  rw [cutoffCoefficientL2, ← hk]
  simp [Set.indicator, hb]

theorem cutoffCoefficientL2_tendsto (α : ℝ≥0) (K : ℝ) (hK : 0 < K) :
    Tendsto (cutoffCoefficientL2 α K hK) atTop (𝓝 (coefficientL2 α K hK)) := by
  apply MathPhys.L2.cutoff_tendsto_filter
  filter_upwards [] with k
  simpa only [mem_closedBall, dist_zero_right] using eventually_ge_atTop ‖k‖

/-- First momentum moment of the cutoff dressing. -/
def cutoffMomentumCoefficient (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (Λ : ℝ)
    (j : Fin 3) : Fock.OneParticleSpace :=
  MathPhys.L2.cutoff (closedBall 0 Λ) measurableSet_closedBall (momentumCoefficient α K hK j)

theorem cutoffMomentumCoefficient_ae (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (Λ : ℝ) (j : Fin 3) :
    cutoffMomentumCoefficient α K hK Λ j =ᵐ[volume]
      fun k => if ‖k‖ ≤ Λ then (k j : ℂ) * (coefficient α K k : ℂ) else 0 := by
  filter_upwards [MathPhys.L2.cutoff_ae (closedBall 0 Λ) measurableSet_closedBall
    (momentumCoefficient α K hK j), momentumCoefficient_ae α K hK j] with k hk hb
  rw [cutoffMomentumCoefficient, ← hk]
  simp [Set.indicator, hb]

theorem cutoffMomentumCoefficient_tendsto (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (j : Fin 3) :
    Tendsto (fun Λ => cutoffMomentumCoefficient α K hK Λ j) atTop
      (𝓝 (momentumCoefficient α K hK j)) := by
  apply MathPhys.L2.cutoff_tendsto_filter
  filter_upwards [] with k
  simpa only [mem_closedBall, dist_zero_right] using eventually_ge_atTop ‖k‖

theorem singularCutoff_memLp (α : ℝ≥0) (K Λ : ℝ) :
    MemLp (fun k => if ‖k‖ ≤ Λ then singularCoefficient α K k else 0) 2 volume := by
  apply (cutoffFormFactor_memLp α Λ).of_le
    ((singularCoefficient_measurable α K).ite
      (measurableSet_le measurable_norm measurable_const) measurable_const).aestronglyMeasurable
  filter_upwards [] with k
  by_cases hk : ‖k‖ ≤ Λ
  · simpa only [hk, ite_true, cutoffFormFactor, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (formFactor_nonneg α k)] using singularCoefficient_norm_le α K k
  · simp [cutoffFormFactor, hk]

/-- The finite second momentum moment as a genuine L² coefficient. -/
def singularCutoffL2 (α : ℝ≥0) (K Λ : ℝ) : Fock.OneParticleSpace :=
  (singularCutoff_memLp α K Λ).toLp _

theorem singularCutoffL2_ae (α : ℝ≥0) (K Λ : ℝ) :
    singularCutoffL2 α K Λ =ᵐ[volume]
      fun k => if ‖k‖ ≤ Λ then singularCoefficient α K k else 0 :=
  MemLp.coeFn_toLp _

end Froehlich.Gross
