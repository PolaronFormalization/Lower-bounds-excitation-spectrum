module

public import StrongCoupling.Analysis.Sobolev.Test
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import StrongCoupling.Analysis.Sobolev.FiniteMeasure
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Convolution by integration of translates

The Bochner integral of translated Lᵖ classes has the ordinary convolution of
representatives as its almost-everywhere value.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

open MeasureTheory
open scoped ENNReal Topology
namespace StrongCoupling.Analysis.Sobolev

/-- Convolution as an integral of `Lᵖ` vectors. This uses no point evaluations. -/
def translationConvolution (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (k : Lp ℂ 1 (volume : Measure ℝ³))
    (u : Lp ℂ p (volume : Measure ℝ³)) :
    Lp ℂ p (volume : Measure ℝ³) :=
  ∫ a, k a • lpTranslation p a u

theorem integrable_translationConvolution (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (k : Lp ℂ 1 (volume : Measure ℝ³))
    (u : Lp ℂ p (volume : Measure ℝ³)) :
    Integrable (fun a => k a • lpTranslation p a u) volume := by
  have ht : Continuous (fun a : ℝ³ => lpTranslation p a u) :=
    (continuous_lpTranslation p hp).comp (continuous_id.prodMk continuous_const)
  apply ((L1.integrable_coeFn k).norm.mul_const ‖u‖).mono'
    ((Lp.stronglyMeasurable k).smul ht.stronglyMeasurable).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun a => by
    change ‖k a • lpTranslation p a u‖ ≤ ‖k a‖ * ‖u‖
    rw [norm_smul, (lpTranslation p a).norm_map])

/-- Young's bound for the vector integral, with precisely the kernel's `L¹` norm. -/
theorem norm_translationConvolution_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (k : Lp ℂ 1 (volume : Measure ℝ³))
    (u : Lp ℂ p (volume : Measure ℝ³)) :
    ‖translationConvolution p k u‖ ≤ ‖k‖ * ‖u‖ := by
  calc
    ‖translationConvolution p k u‖ ≤ ∫ a, ‖k a • lpTranslation p a u‖ :=
      norm_integral_le_integral_norm _
    _ = ‖k‖ * ‖u‖ := by
      simp only [norm_smul, LinearIsometry.norm_map]
      rw [integral_mul_const, ← L1.norm_eq_integral_norm]

end StrongCoupling.Analysis.Sobolev

open MeasureTheory
open scoped ENNReal
namespace StrongCoupling.Analysis.Sobolev

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]
variable (k : Lp ℂ 1 (volume : Measure ℝ³))
variable (u : Lp ℂ p (volume : Measure ℝ³))

/-- The ordinary scalar integrand, using the canonical measurable `Lp` representatives. -/
def convolutionIntegrand (z : ℝ³ × ℝ³) : ℂ :=
  k z.1 * u (z.2 - z.1)

omit [Fact (1 ≤ p)] in
lemma stronglyMeasurable_convolutionIntegrand :
    StronglyMeasurable (convolutionIntegrand p k u) :=
  ((Lp.stronglyMeasurable k).comp_measurable measurable_fst).mul
    ((Lp.stronglyMeasurable u).comp_measurable (measurable_snd.sub measurable_fst))

/-- The translated `Lp` vector represents each spatial slice. -/
lemma translationConvolution_slice_ae (a : ℝ³) :
    (k a • lpTranslation p a u : Lp ℂ p (volume : Measure ℝ³))
      =ᵐ[volume] fun x => convolutionIntegrand p k u (a, x) := by
  filter_upwards [Lp.coeFn_smul (k a) (lpTranslation p a u), lpTranslation_ae p a u]
    with x hsmul htranslation
  simpa only [convolutionIntegrand, Pi.smul_apply, smul_eq_mul, htranslation] using hsmul

variable (hp : p ≠ ⊤) (s : Set ℝ³)
variable [IsFiniteMeasure ((volume : Measure ℝ³).restrict s)]

include hp in
lemma integrable_convolutionIntegrand_slice (a : ℝ³) :
    Integrable (fun x => convolutionIntegrand p k u (a, x)) (volume.restrict s) :=
  (Lp.integrableOn_of_finiteMeasureRestriction volume p hp s (k a • lpTranslation p a u)).congr
    (ae_restrict_of_ae (translationConvolution_slice_ae p k u a))

lemma integral_norm_convolutionIntegrand_slice_le (a : ℝ³) :
    (∫ x in s, ‖convolutionIntegrand p k u (a, x)‖) ≤
      (‖Lp.restrictToL1OfFiniteMeasure volume p hp s‖ * ‖u‖) * ‖k a‖ := by
  calc
    (∫ x in s, ‖convolutionIntegrand p k u (a, x)‖) =
        ∫ x in s, ‖(k a • lpTranslation p a u :
          Lp ℂ p (volume : Measure ℝ³)) x‖ :=
      by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae (translationConvolution_slice_ae p k u a)] with x hx
        exact congrArg norm hx.symm
    _ ≤ ‖Lp.restrictToL1OfFiniteMeasure volume p hp s‖ * ‖k a • lpTranslation p a u‖ :=
      Lp.integral_norm_le_restrictToL1_bound volume p hp s _
    _ = _ := by rw [norm_smul, (lpTranslation p a).norm_map]; ring

include hp in
/-- Integrability on the restricted product space allows Fubini’s theorem to be applied. -/
lemma integrable_convolutionIntegrand_restrict :
    Integrable (convolutionIntegrand p k u)
      ((volume : Measure ℝ³).prod (volume.restrict s)) := by
  apply (integrable_prod_iff
    (stronglyMeasurable_convolutionIntegrand p k u).aestronglyMeasurable).mpr
  constructor
  · exact Filter.Eventually.of_forall (integrable_convolutionIntegrand_slice p k u hp s)
  · apply ((L1.integrable_coeFn k).norm.const_mul
      (‖Lp.restrictToL1OfFiniteMeasure volume p hp s‖ * ‖u‖)).mono'
      ((stronglyMeasurable_convolutionIntegrand p k u).norm.integral_prod_right').aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro a
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun x => norm_nonneg _))]
    exact integral_norm_convolutionIntegrand_slice_le p k u hp s a

/-- Ordinary scalar convolution, prior to identifying its class with the vector integral. -/
def ordinaryConvolution (x : ℝ³) : ℂ :=
  ∫ a, convolutionIntegrand p k u (a, x)

include hp in
lemma integrableOn_ordinaryConvolution : IntegrableOn (ordinaryConvolution p k u) s volume :=
  (integrable_convolutionIntegrand_restrict p k u hp s).integral_prod_right

include hp in
lemma ordinaryConvolution_integrable_slice_ae :
    ∀ᵐ x ∂(volume.restrict s), Integrable (fun a => convolutionIntegrand p k u (a, x)) volume :=
  (integrable_convolutionIntegrand_restrict p k u hp s).prod_left_ae

end StrongCoupling.Analysis.Sobolev

open MeasureTheory Set
open scoped ENNReal Topology
namespace StrongCoupling.Analysis.Sobolev

/-- The vector integral and ordinary convolution have the same integrals on finite sets. -/
theorem translationConvolution_setIntegral_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (k : Lp ℂ 1 (volume : Measure ℝ³))
    (u : Lp ℂ p (volume : Measure ℝ³))
    (s : Set ℝ³) [IsFiniteMeasure (volume.restrict s)] :
    (∫ x in s, translationConvolution p k u x) =
      ∫ x in s, ordinaryConvolution p k u x := by
  let L := Lp.setIntegralOfFiniteMeasure (volume : Measure ℝ³) p hp s
  calc
    (∫ x in s, translationConvolution p k u x) = L (translationConvolution p k u) :=
      (Lp.setIntegralOfFiniteMeasure_apply volume p hp s _).symm
    _ = ∫ a, L (k a • lpTranslation p a u) :=
      (L.integral_comp_comm (integrable_translationConvolution p hp k u)).symm
    _ = ∫ a, ∫ x in s, k a * u (x - a) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun a => by
        dsimp only [L]
        rw [Lp.setIntegralOfFiniteMeasure_apply]
        exact integral_congr_ae (ae_restrict_of_ae (translationConvolution_slice_ae p k u a)))
    _ = ∫ x in s, ordinaryConvolution p k u x := by
      exact integral_integral_swap (integrable_convolutionIntegrand_restrict p k u hp s)

/-- The ordinary integral is a representative of the `Lᵖ` vector integral. -/
theorem translationConvolution_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (k : Lp ℂ 1 (volume : Measure ℝ³))
    (u : Lp ℂ p (volume : Measure ℝ³)) :
    translationConvolution p k u =ᵐ[volume] ordinaryConvolution p k u := by
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro s hs hfinite
    let : IsFiniteMeasure ((volume : Measure ℝ³).restrict s) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using hfinite⟩
    exact Lp.integrableOn_of_finiteMeasureRestriction volume p hp s _
  · intro s hs hfinite
    let : IsFiniteMeasure ((volume : Measure ℝ³).restrict s) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using hfinite⟩
    exact integrableOn_ordinaryConvolution p k u hp s
  · intro s hs hfinite
    let : IsFiniteMeasure ((volume : Measure ℝ³).restrict s) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using hfinite⟩
    exact translationConvolution_setIntegral_eq p hp k u s

/-- The scalar defining integral exists for almost every spatial point. -/
theorem ordinaryConvolution_integrable_ae (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (k : Lp ℂ 1 (volume : Measure ℝ³))
    (u : Lp ℂ p (volume : Measure ℝ³)) :
    ∀ᵐ x ∂volume, Integrable (fun a => k a * u (x - a)) volume := by
  apply ae_of_forall_measure_lt_top_ae_restrict
  intro s hs hfinite
  let : IsFiniteMeasure ((volume : Measure ℝ³).restrict s) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hfinite⟩
  exact ordinaryConvolution_integrable_slice_ae p k u hp s

/-- Arbitrary a.e.-equal representatives give the same totalized ordinary convolution. -/
theorem ordinaryConvolution_eq_of_ae_eq (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (k : Lp ℂ 1 (volume : Measure ℝ³))
    (u : Lp ℂ p (volume : Measure ℝ³))
    {k' u' : ℝ³ → ℂ}
    (hk : k =ᵐ[volume] k') (hu : u =ᵐ[volume] u') :
    ordinaryConvolution p k u = fun x => ∫ a, k' a * u' (x - a) := by
  exact MeasureTheory.convolution_congr (L := ContinuousLinearMap.mul ℂ ℂ) hk hu

end StrongCoupling.Analysis.Sobolev
