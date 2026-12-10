module

public import MathPhys.Analysis.Forms.Continuity
public import MathPhys.Analysis.Measure.OperatorField

/-!
# Uniform measurable families of coercive forms

A family of actual coercive forms on fixed Hilbert spaces has measurable
embedding and Riesz fields. Uniform bounds and a common real shift allow
the family to be integrated on Bochner L². Invertibility of the Riesz
operators also makes the inverse field measurable; this follows from
continuity of inversion on the open set of invertible bounded operators.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace MathPhys

variable {X Q H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A uniformly coercive measurable family on a fixed energy and ambient carrier. -/
structure FormField (μ : Measure X) (Q H : Type*)
    [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  fiber : X → CoerciveForm Q H
  embedding_measurable : AEStronglyMeasurable (fun x => (fiber x).embedding) μ
  riesz_measurable : AEStronglyMeasurable (fun x => (fiber x).riesz) μ
  embeddingBound : ℝ
  embeddingBound_nonneg : 0 ≤ embeddingBound
  embedding_norm_le : ∀ x, ‖(fiber x).embedding‖ ≤ embeddingBound
  shift : ℝ
  shift_eq : ∀ x, (fiber x).shift = shift
  lower : ℝ
  upper : ℝ
  lower_pos : 0 < lower
  lower_le_upper : lower ≤ upper
  lower_le : ∀ x, lower ≤ (fiber x).lower
  upper_le : ∀ x, (fiber x).upper ≤ upper

namespace CoerciveForm

omit [CompleteSpace H] in
/-- Pairings uniquely determine the bounded Riesz representative. -/
theorem riesz_eq_of_pairing (q : CoerciveForm Q H) (B : Q →L[ℂ] Q)
    (h : ∀ u v, q.shifted u v = ⟪u, B v⟫_ℂ) : q.riesz = B := by
  ext v
  apply ext_inner_left ℂ
  intro u
  exact (q.riesz_spec.1 u v).symm.trans (h u v)

omit [CompleteSpace H] in
/-- An explicit measurable representative proves measurability of the Riesz field. -/
theorem aestronglyMeasurable_riesz_of_operator (q : X → CoerciveForm Q H)
    (B : X → Q →L[ℂ] Q) (hB : AEStronglyMeasurable B μ)
    (h : ∀ x u v, (q x).shifted u v = ⟪u, B x v⟫_ℂ) :
    AEStronglyMeasurable (fun x => (q x).riesz) μ := by
  have he : (fun x => (q x).riesz) = B := funext (fun x => (q x).riesz_eq_of_pairing _ (h x))
  rwa [he]

omit [CompleteSpace H] in
/-- Strong measurability is preserved by inversion of the coercive Riesz field. -/
theorem aestronglyMeasurable_inverse (q : X → CoerciveForm Q H)
    (h : AEStronglyMeasurable (fun x => (q x).riesz) μ) :
    AEStronglyMeasurable (fun x => (q x).inverse) μ := by
  have hu (x : X) : IsUnit (q x).riesz := by
    refine ⟨⟨(q x).riesz, (q x).inverse, ?_, ?_⟩, rfl⟩
    · exact ContinuousLinearMap.ext (q x).inverse_right
    · exact ContinuousLinearMap.ext (q x).inverse_left
  let b : X → {B : Q →L[ℂ] Q // IsUnit B} := fun x => ⟨(q x).riesz, hu x⟩
  have hb : AEStronglyMeasurable b μ :=
    (Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff).mp h
  have hc : Continuous (fun B : {B : Q →L[ℂ] Q // IsUnit B} => Ring.inverse B.1) := by
    apply continuous_iff_continuousAt.mpr
    intro B
    have hi := NormedRing.inverse_continuousAt B.property.unit
    rw [B.property.unit_spec] at hi
    exact hi.comp continuous_subtype_val.continuousAt
  have hm := hc.comp_aestronglyMeasurable hb
  simpa only [b, inverse_eq_ringInverse] using hm

end CoerciveForm

namespace FormField

variable (f : FormField μ Q H)

/-- The physical embeddings as a bounded measurable operator field. -/
def embeddingField : OperatorField μ Q H where
  operator x := (f.fiber x).embedding
  measurable := f.embedding_measurable
  bound := f.embeddingBound
  bound_nonneg := f.embeddingBound_nonneg
  norm_le := Filter.Eventually.of_forall f.embedding_norm_le

/-- The bounded operators representing the shifted fiber forms. -/
def rieszField : OperatorField μ Q Q where
  operator x := (f.fiber x).riesz
  measurable := f.riesz_measurable
  bound := f.upper
  bound_nonneg := f.lower_pos.le.trans f.lower_le_upper
  norm_le := Filter.Eventually.of_forall (fun x =>
    (f.fiber x).riesz_spec.2.2.trans (f.upper_le x))

/-- The inverse Riesz field has a uniform bound from coercivity. -/
def inverseField : OperatorField μ Q Q where
  operator x := (f.fiber x).inverse
  measurable := CoerciveForm.aestronglyMeasurable_inverse f.fiber f.riesz_measurable
  bound := f.lower⁻¹
  bound_nonneg := inv_nonneg.mpr f.lower_pos.le
  norm_le := Filter.Eventually.of_forall (fun x =>
    (f.fiber x).inverse_norm_le.trans (by
      simpa only [one_div] using one_div_le_one_div_of_le f.lower_pos (f.lower_le x)))

/-- The actual fiber resolvents form a bounded measurable operator field. -/
def resolventField : OperatorField μ H H where
  operator x := (f.fiber x).resolvent
  measurable := by
    have hc : Continuous (fun p : (Q →L[ℂ] H) × (Q →L[ℂ] Q) =>
        p.1.comp (p.2.comp p.1.adjoint)) :=
      continuous_fst.clm_comp (continuous_snd.clm_comp
        (ContinuousLinearMap.adjoint.continuous.comp continuous_fst))
    exact hc.comp_aestronglyMeasurable
      (f.embedding_measurable.prodMk f.inverseField.measurable)
  bound := f.embeddingBound ^ 2 / f.lower
  bound_nonneg := div_nonneg (sq_nonneg _) f.lower_pos.le
  norm_le := Filter.Eventually.of_forall (fun x => by
    apply (f.fiber x).resolvent_norm_le.trans
    calc
      _ ≤ f.embeddingBound ^ 2 / (f.fiber x).lower := by
        apply div_le_div_of_nonneg_right _ (f.fiber x).lower_pos.le
        nlinarith [f.embedding_norm_le x, norm_nonneg (f.fiber x).embedding]
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) f.lower_pos (f.lower_le x))

end FormField
end MathPhys
