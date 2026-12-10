module

public import Froehlich.Fiber.Gross.ConvolutionGraph
public import MathPhys.QFT.Fock.ConvolutionApproximation

/-!
# Singular annihilation as a limit on the free graph domain

Convolution Cauchy estimates for actual L² cutoff coefficients make their
annihilation maps Cauchy in operator norm on complete normalized graph
coordinates. The resulting limit has the same quantitative half-square-root
error and is unique. This is a construction of the singular graph action,
not an assumed extension of the ordinary one-particle annihilation operator.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Froehlich.Fiber.Gross

theorem annihilationGraph_difference (P : Fock.Momentum) (d : Fock.ConvolutionApproximation)
    (L R S : ℝ) (hL : d.lowerCutoff ≤ L) (hR : L ≤ R) (hS : L ≤ S) :
    ‖annihilationGraph P (d.coefficient R) - annihilationGraph P (d.coefficient S)‖ ≤
      (1 / 2 : ℝ) * Real.sqrt (d.error L) := by
  rw [← annihilationGraph_sub]
  exact annihilationGraph_norm_le P _ (d.error_nonneg L) (d.difference_bound L R S hL hR hS)

theorem annihilationGraph_cauchy (P : Fock.Momentum) (d : Fock.ConvolutionApproximation) :
    CauchySeq (fun R => annihilationGraph P (d.coefficient R)) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨R, hR⟩ := eventually_atTop.mp ((tendsto_order.mp d.sqrt_error_tendsto).2 ε hε)
  refine ⟨max d.lowerCutoff R, fun i hi j hj => ?_⟩
  rw [dist_eq_norm]
  exact (annihilationGraph_difference P d _ i j (le_max_left _ _) hi hj).trans_lt
    (hR _ (le_max_right _ _))

/-- The singular annihilation action, constructed by completeness of the bounded-map space. -/
def annihilationLimit (P : Fock.Momentum) (d : Fock.ConvolutionApproximation) :
    Fock.Space →L[ℂ] Fock.Space :=
  (cauchySeq_tendsto_of_complete (annihilationGraph_cauchy P d)).choose

theorem annihilationGraph_tendsto (P : Fock.Momentum) (d : Fock.ConvolutionApproximation) :
    Tendsto (fun R => annihilationGraph P (d.coefficient R)) atTop (𝓝 (annihilationLimit P d)) :=
  (cauchySeq_tendsto_of_complete (annihilationGraph_cauchy P d)).choose_spec

/-- The limit retains the quantitative convolution-tail approximation estimate. -/
theorem annihilationLimit_error (P : Fock.Momentum) (d : Fock.ConvolutionApproximation)
    (L R : ℝ) (hL : d.lowerCutoff ≤ L) (hR : L ≤ R) :
    ‖annihilationLimit P d - annihilationGraph P (d.coefficient R)‖ ≤
      (1 / 2 : ℝ) * Real.sqrt (d.error L) := by
  have ht := ((annihilationGraph_tendsto P d).sub_const (annihilationGraph P (d.coefficient R))).norm
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop L] with S hS
  exact annihilationGraph_difference P d L S R hL hS hR

theorem annihilationLimit_apply_tendsto (P : Fock.Momentum) (d : Fock.ConvolutionApproximation)
    (u : Fock.Space) :
    Tendsto (fun R => annihilationGraph P (d.coefficient R) u) atTop (𝓝 (annihilationLimit P d u)) :=
  ((ContinuousLinearMap.apply ℂ Fock.Space u).continuous.tendsto _).comp
    (annihilationGraph_tendsto P d)

theorem annihilationLimit_norm_le (P : Fock.Momentum) (d : Fock.ConvolutionApproximation)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ R, d.lowerCutoff ≤ R → ∀ q, Fock.convolutionIntegral (d.coefficient R) q ≤ C) :
    ‖annihilationLimit P d‖ ≤ (1 / 2 : ℝ) * Real.sqrt C := by
  apply le_of_tendsto (annihilationGraph_tendsto P d).norm
  filter_upwards [eventually_ge_atTop d.lowerCutoff] with R hR
  exact annihilationGraph_norm_le P _ hC (h R hR)

theorem annihilationLimit_unique (P : Fock.Momentum) (d : Fock.ConvolutionApproximation)
    (T : Fock.Space →L[ℂ] Fock.Space)
    (hT : Tendsto (fun R => annihilationGraph P (d.coefficient R)) atTop (𝓝 T)) :
    T = annihilationLimit P d := tendsto_nhds_unique hT (annihilationGraph_tendsto P d)

end Froehlich.Fiber.Gross
