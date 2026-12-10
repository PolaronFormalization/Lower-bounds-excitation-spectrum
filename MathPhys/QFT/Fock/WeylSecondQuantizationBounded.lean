module

public import MathPhys.QFT.Fock.WeylSecondQuantizationCore
public import MathPhys.QFT.Fock.SecondQuantizationBounded
public import MathPhys.QFT.Fock.WeylNumber
public import MathPhys.QFT.Fock.NumberCutoff
public import MathPhys.QFT.Fock.FieldContinuity

/-!
# Weyl covariance for bounded one-particle coefficients

The exponential identity extends in complete number-graph coordinates.
The right side is bounded there, so closedness of the maximal
second-quantized multiplier proves the formula on all of `D(N)`.
No differentiability of the Weyl family or extra domain assumption is used.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace Topology

namespace Fock

variable (m : Momentum → ℝ) (hm : Measurable m) {C : ℝ} (hC : 0 ≤ C)
  (hb : ∀ k, |m k| ≤ C)

/-- The actual bounded one-particle product. -/
def boundedOneParticle : OneParticleSpace →L[ℂ] OneParticleSpace :=
  MathPhys.L2.boundedMultiplier (C := C) (fun k => (m k : ℂ))
    (Complex.continuous_ofReal.measurable.comp hm)
    (Filter.Eventually.of_forall (fun k => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hb k))

theorem boundedOneParticle_ae (g : OneParticleSpace) :
    (fun k => (m k : ℂ) * g k) =ᵐ[volume] boundedOneParticle m hm hb g := by
  unfold boundedOneParticle
  exact MathPhys.L2.boundedMultiplier_ae (fun k : Momentum => (m k : ℂ))
    (Complex.continuous_ofReal.measurable.comp hm)
    (Filter.Eventually.of_forall (fun k => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hb k)) g

theorem secondQuantizationGraphMap_exponential (g : OneParticleSpace) :
    secondQuantizationGraphMap m hm hC hb (weightedExponential 1 zero_le_one g) =
      creationOnRoot (boundedOneParticle m hm hb g) (exponentialRoot g) := by
  have h := secondQuantizationGraphMap_graph m hm hC hb (weightedExponential 1 zero_le_one g)
  rw [numberGraphEmbedding_exponential] at h
  exact (secondQuantization m hm).mem_graph_snd_inj h
    (secondQuantization_exponential_graph m hm _ g (boundedOneParticle_ae m hm hb g)) rfl

/-- Bounded conjugation right side in complete number-graph coordinates. -/
def weylSecondQuantizationRhs (f mf : OneParticleSpace) : Space →L[ℂ] Space :=
  (weyl f : Space →L[ℂ] Space).comp
    (secondQuantizationGraphMap m hm hC hb + numberGraphField mf +
      ⟪f,mf⟫_ℂ • numberGraphEmbedding)

theorem weyl_secondQuantization_numberGraph (f mf : OneParticleSpace)
    (hf : (fun k => (m k : ℂ) * f k) =ᵐ[volume] mf) (u : Space) :
    (weyl f (numberGraphEmbedding u),weylSecondQuantizationRhs m hm hC hb f mf u) ∈
      (secondQuantization m hm).graph := by
  let U := (weyl f : Space →L[ℂ] Space).comp numberGraphEmbedding
  let R := weylSecondQuantizationRhs m hm hC hb f mf
  let K := (secondQuantization m hm).graph.comap (U.prod R).toLinearMap
  have hspan : Submodule.span ℂ (Set.range
      (fun g : (⊤ : Submodule ℂ OneParticleSpace) => weightedExponential 1 zero_le_one g)) ≤ K := by
    apply Submodule.span_le.mpr
    rintro x ⟨g,rfl⟩
    change (weyl f (numberGraphEmbedding (weightedExponential 1 zero_le_one g)),
      weyl f (secondQuantizationGraphMap m hm hC hb (weightedExponential 1 zero_le_one g) +
        numberGraphField mf (weightedExponential 1 zero_le_one g) +
        ⟪f,mf⟫_ℂ • numberGraphEmbedding (weightedExponential 1 zero_le_one g))) ∈
        (secondQuantization m hm).graph
    rw [numberGraphEmbedding_exponential,secondQuantizationGraphMap_exponential,
      numberGraphField_apply,numberGraphRoot_exponential]
    exact weyl_secondQuantization_exponential_graph m hm f mf g
      (boundedOneParticle m hm hb g) hf (boundedOneParticle_ae m hm hb g)
  have hc : IsClosed (K : Set Space) :=
    (secondQuantization_isSelfAdjoint m hm).isClosed.preimage (U.prod R).continuous
  have hd : Dense (K : Set Space) :=
    (weightedExponential_span_dense 1 zero_le_one ⊤ (by simp)).mono hspan
  have he : (K : Set Space) = Set.univ := hc.closure_eq.symm.trans hd.closure_eq
  exact (Set.eq_univ_iff_forall.mp he) u

include hC hb in
/-- Bounded real coefficients satisfy covariance on the whole maximal number domain. -/
theorem weyl_secondQuantization_bounded_graph (f mf : OneParticleSpace)
    (hf : (fun k => (m k : ℂ) * f k) =ᵐ[volume] mf)
    (u : number.domain) (v : Space) (hu : ((u : Space),v) ∈ (secondQuantization m hm).graph) :
    (weyl f (u : Space),weyl f
      (v + field mf (numberRootInput u) + ⟪f,mf⟫_ℂ • (u : Space))) ∈
      (secondQuantization m hm).graph := by
  have h := weyl_secondQuantization_numberGraph m hm hC hb f mf hf (numberGraphCoordinates u)
  rw [numberGraphEmbedding_coordinates] at h
  have ha := secondQuantizationGraphMap_graph m hm hC hb (numberGraphCoordinates u)
  rw [numberGraphEmbedding_coordinates] at ha
  have hv := (secondQuantization m hm).mem_graph_snd_inj ha hu rfl
  change (weyl f (u : Space),weyl f
    (secondQuantizationGraphMap m hm hC hb (numberGraphCoordinates u) +
      numberGraphField mf (numberGraphCoordinates u) +
      ⟪f,mf⟫_ℂ • numberGraphEmbedding (numberGraphCoordinates u))) ∈ _ at h
  rw [hv,numberGraphField_apply,numberGraphEmbedding_coordinates] at h
  exact h

include hC hb in
/-- The bounded-coefficient identity extends to the exact joint number-root and observable domain. -/
theorem weyl_secondQuantization_bounded_root_graph (f mf : OneParticleSpace)
    (hf : (fun k => (m k : ℂ) * f k) =ᵐ[volume] mf)
    (u : NumberRoot) (v : Space) (hu : ((u : Space),v) ∈ (secondQuantization m hm).graph) :
    (weyl f (u : Space),weyl f
      (v + field mf u + ⟪f,mf⟫_ℂ • (u : Space))) ∈ (secondQuantization m hm).graph := by
  have hg (R : ℕ) :
      (weyl f (cutoff R u),weyl f
        (cutoff R v + field mf (cutoffRoot R u) + ⟪f,mf⟫_ℂ • cutoff R u)) ∈
          (secondQuantization m hm).graph := by
    apply weyl_secondQuantization_bounded_graph m hm hC hb f mf hf
      (cutoffNumberInput R u) (cutoff R v)
    exact realMultiplier_truncation_graph _ _ _ R hu
  have hl := (weyl f).continuous.tendsto (u : Space) |>.comp (cutoff_tendsto (u : Space))
  have hf' : Filter.Tendsto (fun R => field mf (cutoffRoot R u)) Filter.atTop (𝓝 (field mf u)) :=
    field_tendsto tendsto_const_nhds (cutoffRoot_coordinates_tendsto u)
  have hr := (weyl f).continuous.tendsto (v + field mf u + ⟪f,mf⟫_ℂ • (u : Space)) |>.comp
    (((cutoff_tendsto v).add hf').add ((cutoff_tendsto (u : Space)).const_smul ⟪f,mf⟫_ℂ))
  exact (secondQuantization_isSelfAdjoint m hm).isClosed.mem_of_tendsto
    (hl.prodMk_nhds hr) (Filter.Eventually.of_forall hg)

end Fock
