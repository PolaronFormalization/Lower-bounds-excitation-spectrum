module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import StrongCoupling.Analysis.Sobolev.Polarization
public import StrongCoupling.Analysis.Sobolev.Reflection

/-!
# Integration over reflected half-spaces

Pairing the two sides of the reflecting plane proves that polarization preserves
mass.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Set Filter
open scoped InnerProductSpace
namespace StrongCoupling.Analysis.Sobolev

lemma affinePositiveHalfSpace_compl_ae_eq_negative
    (n : ℝ³) (hn : ‖n‖ = 1) (b : ℝ) :
    (affinePositiveHalfSpace n b)ᶜ =ᵐ[(volume : Measure ℝ³)]
      affineNegativeHalfSpace n b := by
  have hplane : ∀ᵐ x : ℝ³ ∂volume, ⟪n, x⟫_ℝ ≠ b := by
    rw [ae_iff]
    simp only [not_not]
    change (volume : Measure ℝ³) (affineReflectionPlane n b) = 0
    exact volume_affineReflectionPlane n hn b
  filter_upwards [hplane] with x hx
  change (¬ b < ⟪n, x⟫_ℝ) ↔ ⟪n, x⟫_ℝ < b
  constructor <;> intro h <;> rcases lt_or_gt_of_ne hx with hn | hp <;> linarith

lemma integrable_halfSpaceReflection_comp (n : ℝ³) (b : ℝ)
    {F : ℝ³ → ℝ} (hF : Integrable F volume) :
    Integrable (fun x => F (halfSpaceReflection n b x)) volume :=
  (measurePreserving_halfSpaceReflection n b).integrable_comp_of_integrable hF

lemma integrable_halfSpaceReflection_pair (n : ℝ³) (b : ℝ)
    {F : ℝ³ → ℝ} (hF : Integrable F volume) :
    Integrable (fun x => F x + F (halfSpaceReflection n b x)) volume :=
  hF.add (integrable_halfSpaceReflection_comp n b hF)

/-- Reflection carries the integral over the positive side to the integral over the
negative side. -/
lemma integral_halfSpaceReflection_positive_eq_negative
    (n : ℝ³) (hn : ‖n‖ = 1) (b : ℝ)
    (F : ℝ³ → ℝ) :
    (∫ x in affinePositiveHalfSpace n b, F (halfSpaceReflection n b x)) =
      ∫ x in affineNegativeHalfSpace n b, F x := by
  have hpre : halfSpaceReflection n b ⁻¹' affineNegativeHalfSpace n b = affinePositiveHalfSpace n b := by
    ext x
    exact halfSpaceReflection_mem_negative_iff n hn b x
  have ht := (measurePreserving_halfSpaceReflection n b).setIntegral_preimage_emb
    (halfSpaceReflection n b).toHomeomorph.measurableEmbedding F (affineNegativeHalfSpace n b)
  rw [hpre] at ht
  exact ht

/-- The full ordinary integral equals the paired positive-side integral, for arbitrary
signed integrable F and any affine reflection plane. -/
theorem integral_halfSpaceReflection_pair
    (n : ℝ³) (hn : ‖n‖ = 1) (b : ℝ)
    {F : ℝ³ → ℝ} (hF : Integrable F volume) :
    (∫ x, F x) = ∫ x in affinePositiveHalfSpace n b, F x + F (halfSpaceReflection n b x) := by
  have hcomp := integrable_halfSpaceReflection_comp n b hF
  have hsplit := integral_add_compl (isOpen_affinePositiveHalfSpace n b).measurableSet hF
  rw [setIntegral_congr_set (affinePositiveHalfSpace_compl_ae_eq_negative n hn b)] at hsplit
  calc
    (∫ x, F x) = (∫ x in affinePositiveHalfSpace n b, F x) +
        ∫ x in affineNegativeHalfSpace n b, F x := hsplit.symm
    _ = (∫ x in affinePositiveHalfSpace n b, F x) +
        ∫ x in affinePositiveHalfSpace n b, F (halfSpaceReflection n b x) := by
      rw [integral_halfSpaceReflection_positive_eq_negative n hn b F]
    _ = _ := (integral_add hF.integrableOn hcomp.integrableOn).symm

end StrongCoupling.Analysis.Sobolev

end

section

open Classical
open MeasureTheory Filter Set
namespace StrongCoupling.Analysis.Sobolev

lemma measurable_halfSpacePolarization (n : ℝ³) (b : ℝ)
    {u : ℝ³ → ℝ} (hu : Measurable u) :
    Measurable (halfSpacePolarization n b u) := by
  have hr := hu.comp (halfSpaceReflection n b).toHomeomorph.measurable
  exact Measurable.ite (isOpen_affinePositiveHalfSpace n b).measurableSet
    (hu.max hr) (hu.min hr)

lemma halfSpacePolarization_sq_le (n : ℝ³) (b : ℝ)
    (u : ℝ³ → ℝ) (x : ℝ³) :
    halfSpacePolarization n b u x ^ 2 ≤ u x ^ 2 + u (halfSpaceReflection n b x) ^ 2 := by
  unfold halfSpacePolarization
  split_ifs
  · rcases le_total (u x) (u (halfSpaceReflection n b x)) with h | h
    · rw [max_eq_right h]
      nlinarith [sq_nonneg (u x)]
    · rw [max_eq_left h]
      nlinarith [sq_nonneg (u (halfSpaceReflection n b x))]
  · rcases le_total (u x) (u (halfSpaceReflection n b x)) with h | h
    · rw [min_eq_left h]
      nlinarith [sq_nonneg (u (halfSpaceReflection n b x))]
    · rw [min_eq_right h]
      nlinarith [sq_nonneg (u x)]

lemma integrable_halfSpacePolarization_sq (n : ℝ³) (b : ℝ)
    {u : ℝ³ → ℝ} (hu : Measurable u)
    (h2 : Integrable (fun x => u x ^ 2) volume) :
    Integrable (fun x => halfSpacePolarization n b u x ^ 2) volume := by
  have hr := integrable_halfSpaceReflection_comp n b h2
  apply (h2.add hr).mono' ((measurable_halfSpacePolarization n b hu).pow_const 2).aestronglyMeasurable
  filter_upwards [] with x
  change ‖halfSpacePolarization n b u x ^ 2‖ ≤ u x ^ 2 + u (halfSpaceReflection n b x) ^ 2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact halfSpacePolarization_sq_le n b u x

theorem integral_halfSpacePolarization_sq (n : ℝ³) (hn : ‖n‖ = 1)
    (b : ℝ) {u : ℝ³ → ℝ} (hu : Measurable u)
    (h2 : Integrable (fun x => u x ^ 2) volume) :
    (∫ x, halfSpacePolarization n b u x ^ 2) = ∫ x, u x ^ 2 := by
  rw [integral_halfSpaceReflection_pair n hn b (integrable_halfSpacePolarization_sq n b hu h2),
    integral_halfSpaceReflection_pair n hn b h2]
  apply setIntegral_congr_fun (isOpen_affinePositiveHalfSpace n b).measurableSet
  intro x hx
  exact halfSpacePolarization_reflected_pair_sq n hn b u x hx

lemma halfSpacePolarization_density_difference (n : ℝ³)
    (hn : ‖n‖ = 1) (b : ℝ) (u : ℝ³ → ℝ)
    (hu : ∀ x, 0 ≤ u x) (x : ℝ³)
    (hx : x ∈ affinePositiveHalfSpace n b) :
    halfSpacePolarization n b u x ^ 2 -
      halfSpacePolarization n b u (halfSpaceReflection n b x) ^ 2 =
        |u x ^ 2 - u (halfSpaceReflection n b x) ^ 2| := by
  have hs := (halfSpaceReflection_mem_negative_iff n hn b x).mpr hx
  have hnot : halfSpaceReflection n b x ∉ affinePositiveHalfSpace n b := by
    change ¬ b < inner ℝ n (halfSpaceReflection n b x)
    change inner ℝ n (halfSpaceReflection n b x) < b at hs
    linarith
  simp only [halfSpacePolarization, ite_eq_left hx, ite_eq_right hnot,
    halfSpaceReflection_involutive n b x]
  rcases le_total (u x) (u (halfSpaceReflection n b x)) with h | h
  · have hsq := (sq_le_sq₀ (hu x) (hu (halfSpaceReflection n b x))).mpr h
    rw [max_eq_right h, min_eq_right h, abs_of_nonpos (sub_nonpos.mpr hsq)]
    ring
  · have hsq := (sq_le_sq₀ (hu (halfSpaceReflection n b x)) (hu x)).mpr h
    rw [max_eq_left h, min_eq_left h, abs_of_nonneg (sub_nonneg.mpr hsq)]

/-- Exact preservation of mass on the real H¹ graph. -/
theorem normalPolarization_mass (n : ℝ³) (hn : ‖n‖ = 1)
    (u : RealWeakSpace 1) :
    ‖(normalPolarization n hn u).val (MultiIndex.zero 1)‖ ^ 2 =
      ‖u.val (MultiIndex.zero 1)‖ ^ 2 := by
  let f : ℝ³ → ℝ := fun x => (u.val (MultiIndex.zero 1) x).re
  have hf : Measurable f := Complex.measurable_re.comp
    (Lp.stronglyMeasurable (u.val (MultiIndex.zero 1))).measurable
  have h2 : Integrable (fun x => f x ^ 2) volume :=
    ((Lp.memLp (u.val (MultiIndex.zero 1))).re).integrable_sq
  rw [MathPhys.L2.norm_sq (𝕜 := ℂ), MathPhys.L2.norm_sq (𝕜 := ℂ)]
  calc
    (∫ x, ‖(normalPolarization n hn u).val (MultiIndex.zero 1) x‖ ^ 2) =
        ∫ x, halfSpacePolarization n 0 f x ^ 2 := by
      apply integral_congr_ae
      filter_upwards [normalPolarization_zeroth_ae n hn u] with x hx
      rw [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    _ = ∫ x, f x ^ 2 := integral_halfSpacePolarization_sq n hn 0 hf h2
    _ = ∫ x, ‖u.val (MultiIndex.zero 1) x‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [RealWeakSpace.coordinate_ae_real u (MultiIndex.zero 1)] with x hx
      have he : u.val (MultiIndex.zero 1) x =
          ((u.val (MultiIndex.zero 1) x).re : ℂ) := by
        apply Complex.ext <;> simp [hx]
      rw [he, Complex.norm_real, Real.norm_eq_abs, sq_abs]

end StrongCoupling.Analysis.Sobolev

end
