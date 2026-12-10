module

public import Froehlich.Fiber.Gross.GraphWeights
public import Froehlich.Fiber.Gross.DressedBounds
public import Froehlich.Fiber.Continuity
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Norm-continuous fields of dressed graph actions

The regular graph maps are compositions of continuous normalized energy
and graph multipliers. The singular second-moment annihilation is their
uniform operator-norm limit, by the momentum-independent convolution
estimate. Thus the complete dressed graph action is norm continuous in
total momentum and uniformly bounded, providing a genuine operator field
for the full-space construction.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped NNReal Topology

namespace Froehlich.Fiber.Gross

theorem graphEmbedding_eq (P : Fock.Momentum) :
    graphEmbedding P = (energyEmbedding P).comp (energyEmbedding P).adjoint := by
  apply ContinuousLinearMap.ext
  intro u
  change graphEmbedding P u = energyEmbedding P ((energyEmbedding P).adjoint u)
  rw [← graphEnergyInput_eq_adjoint, graphEnergyInput_embedding]

theorem graphEmbedding_continuous : Continuous graphEmbedding := by
  apply (energyEmbedding_continuous.clm_comp
    (ContinuousLinearMap.adjoint.continuous.comp energyEmbedding_continuous)).congr
  intro P
  exact (graphEmbedding_eq P).symm

theorem graphEmbedding_norm_le (P : Fock.Momentum) : ‖graphEmbedding P‖ ≤ 1 :=
  lp.diagonalMap_opNorm_le _ zero_le_one (sectorGraphEmbedding_norm_le P)

theorem annihilationGraph_eq (P : Fock.Momentum) (f : Fock.OneParticleSpace) :
    annihilationGraph P f = ((kineticEnergy P).annihilationMap f).comp (energyEmbedding P).adjoint := by
  apply ContinuousLinearMap.ext
  intro u
  change Fock.annihilationOnRoot f (numberInput P (graphEnergyInput P u)) =
    Fock.annihilationOnRoot f (numberInput P ((energyEmbedding P).adjoint u))
  rw [graphEnergyInput_eq_adjoint]

theorem annihilationGraph_continuous (f : Fock.OneParticleSpace) :
    Continuous (fun P => annihilationGraph P f) := by
  apply ((annihilationMap_continuous f).clm_comp
    (ContinuousLinearMap.adjoint.continuous.comp energyEmbedding_continuous)).congr
  intro P
  exact (annihilationGraph_eq P f).symm

theorem fieldGraph_eq (P : Fock.Momentum) (f : Fock.OneParticleSpace) :
    fieldGraph P f = ((kineticEnergy P).creationMap f + (kineticEnergy P).annihilationMap f).comp
      (energyEmbedding P).adjoint := rfl

theorem fieldGraph_continuous (f : Fock.OneParticleSpace) : Continuous (fun P => fieldGraph P f) := by
  apply (((creationMap_continuous f).add (annihilationMap_continuous f)).clm_comp
    (ContinuousLinearMap.adjoint.continuous.comp energyEmbedding_continuous)).congr
  intro P
  exact (fieldGraph_eq P f).symm

theorem fieldMomentumGraph_continuous (j : Fin 3) (f : Fock.OneParticleSpace) :
    Continuous (fun P => fieldMomentumGraph P j f) :=
  continuous_const.clm_comp (momentumRootGraph_continuous j)

theorem fieldProductGraph_continuous (f g : Fock.OneParticleSpace) :
    Continuous (fun P => fieldProductGraph P f g) :=
  continuous_const.clm_comp freeNumberGraph_continuous

/-- The ultraviolet annihilation approximation converges uniformly in total momentum. -/
theorem singularAnnihilation_uniform (α : ℝ≥0) (K : ℝ) (hK : 0 < K) :
    TendstoUniformly (fun Λ P => annihilationGraph P (Froehlich.Gross.singularCutoffL2 α K Λ))
      (singularAnnihilation α K hK) atTop := by
  have he : Tendsto (fun Λ => (1 / 2 : ℝ) * Real.sqrt (Froehlich.Gross.convolutionError α Λ))
      atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.continuousAt.tendsto.comp
      (Froehlich.Gross.convolutionError_tendsto α)).const_mul (1 / 2 : ℝ)
    simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using h
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop K, he.eventually (gt_mem_nhds hε)] with Λ hΛ hεΛ
  intro P
  rw [dist_eq_norm]
  exact (singularAnnihilation_error α K hK P Λ hΛ).trans_lt hεΛ

theorem singularAnnihilation_continuous (α : ℝ≥0) (K : ℝ) (hK : 0 < K) :
    Continuous (singularAnnihilation α K hK) :=
  (singularAnnihilation_uniform α K hK).continuous
    (Filter.Eventually.of_forall (fun Λ =>
      annihilationGraph_continuous (Froehlich.Gross.singularCutoffL2 α K Λ))).frequently

theorem dressingCorrection_continuous (α : ℝ≥0) (K : ℝ) (hK : 0 < K) :
    Continuous (dressingCorrection α K hK) := by
  have hm := continuous_finsetSum Finset.univ (fun j (_ : j ∈ Finset.univ) =>
    fieldMomentumGraph_continuous j (Froehlich.Gross.momentumCoefficient α K hK j))
  have hs := continuous_finsetSum Finset.univ (fun j (_ : j ∈ Finset.univ) =>
    fieldProductGraph_continuous (Froehlich.Gross.momentumCoefficient α K hK j)
      (Froehlich.Gross.momentumCoefficient α K hK j))
  exact ((hm.const_smul (-(2 : ℂ))).sub
    ((singularAnnihilation_continuous α K hK).const_smul (2 : ℂ))).add hs

theorem dressingGraph_continuous (α : ℝ≥0) (K : ℝ) (hK : 0 < K) :
    Continuous (dressingGraph α K hK) :=
  ((fieldGraph_continuous (cutoffL2 α K)).add (dressingCorrection_continuous α K hK)).add
    (graphEmbedding_continuous.const_smul (Froehlich.Gross.energyShift α K : ℂ))

theorem dressingGraph_norm_le (α : ℝ≥0) (K : ℝ) (hK : 0 < K) (P : Fock.Momentum) :
    ‖dressingGraph α K hK P‖ ≤
      2 * ‖cutoffL2 α K‖ + dressingGraphError α K + |Froehlich.Gross.energyShift α K| := by
  have hs : ‖(Froehlich.Gross.energyShift α K : ℂ) • graphEmbedding P‖ ≤
      |Froehlich.Gross.energyShift α K| := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (graphEmbedding_norm_le P) (abs_nonneg _)
  exact (norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans
      (add_le_add (fieldGraph_norm_le P (cutoffL2 α K)) (dressingCorrection_bound α K hK P))) hs)

/-- The actual complete free resolvent as a bounded measurable field. -/
def graphEmbeddingField : MathPhys.OperatorField (volume : Measure Fock.Momentum) Fock.Space Fock.Space where
  operator := graphEmbedding
  measurable := graphEmbedding_continuous.aestronglyMeasurable
  bound := 1
  bound_nonneg := zero_le_one
  norm_le := Filter.Eventually.of_forall graphEmbedding_norm_le

/-- The explicit Gross perturbation is an actual bounded measurable graph-action field. -/
def dressingGraphField (α : ℝ≥0) (K : ℝ) (hK : 0 < K) :
    MathPhys.OperatorField (volume : Measure Fock.Momentum) Fock.Space Fock.Space where
  operator := dressingGraph α K hK
  measurable := (dressingGraph_continuous α K hK).aestronglyMeasurable
  bound := 2 * ‖cutoffL2 α K‖ + dressingGraphError α K + |Froehlich.Gross.energyShift α K|
  bound_nonneg := by have h := dressingGraphError_nonneg α hK; positivity
  norm_le := Filter.Eventually.of_forall (dressingGraph_norm_le α K hK)

end Froehlich.Fiber.Gross
