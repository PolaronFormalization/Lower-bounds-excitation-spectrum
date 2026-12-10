module

public import MathPhys.Analysis.Operators.MultiplierCutoff

/-!
# Complete weighted L² spaces

For a measurable weight `w ≥ 1`, weighted coordinates form a copy of L².
The ambient embedding multiplies by `w⁻¹`; its range is exactly the maximal
multiplication domain of `w`, and its norm is the L² norm of the product.
Thus this is a complete weighted norm, rather than the norm inherited by a
subspace of ambient L². The embedding is injective, contractive, and dense.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace MathPhys

variable {X : Type*} [MeasurableSpace X]

/-- A named copy of the complete L² coordinate space, with its original norm. -/
def WeightedL2 (H : Type*) [NormedAddCommGroup H] (_w : X → ℝ) (μ : Measure X) :=
  Lp H 2 μ

namespace WeightedL2
variable {H : Type*} [NormedAddCommGroup H] {w : X → ℝ} {μ : Measure X}
instance : NormedAddCommGroup (WeightedL2 H w μ) := inferInstanceAs (NormedAddCommGroup (Lp H 2 μ))
instance [NormedSpace ℂ H] : NormedSpace ℂ (WeightedL2 H w μ) :=
  inferInstanceAs (NormedSpace ℂ (Lp H 2 μ))
instance [InnerProductSpace ℂ H] : InnerProductSpace ℂ (WeightedL2 H w μ) :=
  inferInstanceAs (InnerProductSpace ℂ (Lp H 2 μ))
instance [CompleteSpace H] : CompleteSpace (WeightedL2 H w μ) :=
  inferInstanceAs (CompleteSpace (Lp H 2 μ))

variable [InnerProductSpace ℂ H]

/-- Coordinates in the named copy agree isometrically with the original L² space. -/
def coordinates : WeightedL2 H w μ ≃ₗᵢ[ℂ] Lp H 2 μ :=
  LinearIsometryEquiv.refl ℂ (Lp H 2 μ)

lemma reciprocal_bound (hw1 : ∀ x, 1 ≤ w x) :
    ∀ᵐ x ∂μ, ‖(((w x)⁻¹ : ℝ) : ℂ)‖ ≤ 1 := by
  apply Eventually.of_forall
  intro x
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le (hw1 x)))]
  exact inv_le_one_of_one_le₀ (hw1 x)

/-- The ambient embedding multiplies the normalized coordinates by the reciprocal weight. -/
def embedding (hw : Measurable w) (hw1 : ∀ x, 1 ≤ w x) :
    WeightedL2 H w μ →L[ℂ] Lp H 2 μ :=
  (L2.boundedMultiplier (fun x => (((w x)⁻¹ : ℝ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp hw.inv) (reciprocal_bound hw1)).comp
    coordinates.toLinearIsometry.toContinuousLinearMap

lemma embedding_ae (hw : Measurable w) (hw1 : ∀ x, 1 ≤ w x) (f : WeightedL2 H w μ) :
    (fun x => (((w x)⁻¹ : ℝ) : ℂ) • coordinates f x) =ᵐ[μ] embedding hw hw1 f :=
  L2.boundedMultiplier_ae _
    (Complex.continuous_ofReal.measurable.comp hw.inv) (reciprocal_bound hw1) (coordinates f)

lemma embedding_norm_le (hw : Measurable w) (hw1 : ∀ x, 1 ≤ w x) (f : WeightedL2 H w μ) :
    ‖embedding hw hw1 f‖ ≤ ‖f‖ := by
  calc
    ‖embedding hw hw1 f‖ ≤ 1 * ‖coordinates f‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [embedding_ae hw hw1 f, reciprocal_bound (μ := μ) hw1] with x hx hb
      rw [← hx, norm_smul]
      exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    _ = ‖f‖ := by rw [one_mul, LinearIsometryEquiv.norm_map]

/-- Multiplication by w recovers exactly the input coordinate class. -/
lemma product_embedding_ae (hw : Measurable w) (hw1 : ∀ x, 1 ≤ w x)
    (f : WeightedL2 H w μ) :
    (fun x => (w x : ℂ) • embedding hw hw1 f x) =ᵐ[μ] coordinates f := by
  filter_upwards [embedding_ae hw hw1 f] with x hx
  rw [← hx, smul_smul]
  have hne : w x ≠ 0 := ne_of_gt (zero_lt_one.trans_le (hw1 x))
  simp [hne]

/-- Every embedded vector lies in the actual maximal weighted domain. -/
lemma embedding_mem_domain (hw : Measurable w) (hw1 : ∀ x, 1 ≤ w x)
    (f : WeightedL2 H w μ) :
    embedding hw hw1 f ∈ L2.multiplierDomain (fun x => (w x : ℂ)) μ :=
  ⟨coordinates f, product_embedding_ae hw hw1 f⟩

lemma embedding_injective (hw : Measurable w) (hw1 : ∀ x, 1 ≤ w x) :
    Function.Injective (embedding (H := H) (μ := μ) hw hw1) := by
  intro f g h
  apply (coordinates (w := w) (μ := μ)).injective
  apply Lp.ext
  filter_upwards [product_embedding_ae hw hw1 f, product_embedding_ae hw hw1 g] with x hf hg
  rw [← hf, ← hg, h]

/-- The inverse coordinate of u is wu, with both domain and value witnesses. -/
lemma embedding_range (hw : Measurable w) (hw1 : ∀ x, 1 ≤ w x) :
    Set.range (embedding (H := H) hw hw1) =
      (L2.multiplierDomain (E := H) (fun x => (w x : ℂ)) μ : Set (Lp H 2 μ)) := by
  ext u
  constructor
  · rintro ⟨f, rfl⟩
    exact embedding_mem_domain hw hw1 f
  · intro hu
    let f := L2.multiplierValue (fun x => (w x : ℂ)) ⟨u, hu⟩
    refine ⟨coordinates.symm f, ?_⟩
    apply Lp.ext
    filter_upwards [embedding_ae hw hw1 (coordinates.symm f),
      L2.multiplierValue_ae (fun x => (w x : ℂ)) ⟨u, hu⟩] with x hx hy
    change (((w x)⁻¹ : ℝ) : ℂ) • f x = _ at hx
    rw [← hx, ← hy, smul_smul]
    have hne : w x ≠ 0 := ne_of_gt (zero_lt_one.trans_le (hw1 x))
    simp [hne]

/-- The weighted norm identity is an exact identity in the chosen complete carrier. -/
lemma product_embedding_norm (hw : Measurable w) (hw1 : ∀ x, 1 ≤ w x)
    (f : WeightedL2 H w μ) :
    ‖L2.multiplierValue (fun x => (w x : ℂ))
      ⟨embedding hw hw1 f, embedding_mem_domain hw hw1 f⟩‖ = ‖f‖ := by
  have heq : L2.multiplierValue (fun x => (w x : ℂ))
      ⟨embedding hw hw1 f, embedding_mem_domain hw hw1 f⟩ = coordinates f := by
    apply Lp.ext
    exact (L2.multiplierValue_ae _ _).symm.trans (product_embedding_ae hw hw1 f)
  rw [heq, LinearIsometryEquiv.norm_map]

/-- Bounded coefficient cutoffs prove density of the weighted embedding. -/
lemma embedding_denseRange (hw : Measurable w) (hw1 : ∀ x, 1 ≤ w x) :
    DenseRange (embedding (H := H) (μ := μ) hw hw1) := by
  intro u
  apply mem_closure_of_tendsto (L2.realCutoff_tendsto hw u)
  apply Eventually.of_forall
  intro n
  rw [embedding_range hw hw1]
  exact L2.realCutoff_mem_domain hw n u

/-- The reciprocal-weight embedding is a contraction. -/
lemma embedding_opNorm_le (hw : Measurable w) (hw1 : ∀ x, 1 ≤ w x) :
    ‖embedding (H := H) (μ := μ) hw hw1‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by
    intro f
    simpa only [one_mul] using embedding_norm_le hw hw1 f)

end WeightedL2
end MathPhys
