module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Group.Prod

/-!
# Convolution of the inverse square root on the positive half-line

The beta integral at `(1/2,1/2)` equals π. A shear reduces the double time
integral against `(st)^(-1/2) F(s+t)` to π times the integral of `F`.
The extended integral identity also applies to an infinite right-hand side.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped ENNReal
open MeasureTheory Set Filter

namespace StrongCoupling.Analysis.Riesz

private lemma complex_beta_half_half : Complex.betaIntegral (1 / 2) (1 / 2) = (Real.pi : ℂ) := by
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by norm_num) (by norm_num)]
  rw [show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, Complex.Gamma_one, div_one]
  simp only [Complex.Gamma_one_half_eq]
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [← Complex.cpow_add _ _ hp]
  norm_num

private def complexHalfPowerConvolutionIntegrand (a t : ℝ) : ℂ :=
  (t : ℂ) ^ (-(1 : ℂ) / 2) * ((a : ℂ) - t) ^ (-(1 : ℂ) / 2)

def halfPowerConvolutionIntegrand (a t : ℝ) : ℝ :=
  t ^ (-(1 : ℝ) / 2) * (a - t) ^ (-(1 : ℝ) / 2)

private lemma integral_complexHalfPowerConvolution (a : ℝ) (ha : 0 < a) :
    (∫ t in (0 : ℝ)..a, complexHalfPowerConvolutionIntegrand a t) = (Real.pi : ℂ) := by
  have hh := Complex.betaIntegral_scaled (1 / 2) (1 / 2) ha
  have hm : (1 / 2 : ℂ) - 1 = -(1 : ℂ) / 2 := by norm_num
  have hz : (1 / 2 : ℂ) + 1 / 2 - 1 = 0 := by norm_num
  simpa only [hm, hz, Complex.cpow_zero, one_mul, complex_beta_half_half,
    complexHalfPowerConvolutionIntegrand] using hh

private lemma intervalIntegrable_complexHalfPowerConvolution (a : ℝ) (ha : 0 < a) :
    IntervalIntegrable (complexHalfPowerConvolutionIntegrand a) volume 0 a := by
  by_contra hn
  have hzero := intervalIntegral.integral_undef hn
  have hh := integral_complexHalfPowerConvolution a ha
  rw [hzero] at hh
  exact (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hh.symm

private lemma complexHalfPower_eq_ofReal {a t : ℝ} (ht : 0 ≤ t) (hta : t ≤ a) :
    complexHalfPowerConvolutionIntegrand a t = (halfPowerConvolutionIntegrand a t : ℂ) := by
  have h₁ := Complex.ofReal_cpow ht (-(1 : ℝ) / 2)
  have h₂ := Complex.ofReal_cpow (sub_nonneg.mpr hta) (-(1 : ℝ) / 2)
  unfold complexHalfPowerConvolutionIntegrand halfPowerConvolutionIntegrand
  rw [Complex.ofReal_mul]
  simpa only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_ofNat] using (congrArg₂ (fun z w : ℂ => z * w) h₁ h₂).symm

/-- The singularities at both endpoints are integrable, on the open simplex. -/
theorem integrableOn_halfPowerConvolution (a : ℝ) (ha : 0 < a) :
    IntegrableOn (halfPowerConvolutionIntegrand a) (Ioo 0 a) volume := by
  have hc := ((intervalIntegrable_complexHalfPowerConvolution a ha).1.mono_set
    Ioo_subset_Ioc_self).re
  apply hc.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [complexHalfPower_eq_ofReal ht.1.le ht.2.le]
  change ((halfPowerConvolutionIntegrand a t : ℂ).re) = _
  rfl

/-- The interval length cancels, leaving exactly pi. -/
theorem integral_halfPowerConvolution (a : ℝ) (ha : 0 < a) :
    (∫ t in Ioo (0 : ℝ) a, halfPowerConvolutionIntegrand a t) = Real.pi := by
  have hc : IntegrableOn (complexHalfPowerConvolutionIntegrand a) (Ioo 0 a) volume :=
    (intervalIntegrable_complexHalfPowerConvolution a ha).1.mono_set Ioo_subset_Ioc_self
  have he := integral_complexHalfPowerConvolution a ha
  rw [intervalIntegral.integral_of_le ha.le, integral_Ioc_eq_integral_Ioo] at he
  have hm := Complex.reCLM.integral_comp_comm hc
  change (∫ t in Ioo (0 : ℝ) a, (complexHalfPowerConvolutionIntegrand a t).re) =
    (∫ t in Ioo (0 : ℝ) a, complexHalfPowerConvolutionIntegrand a t).re at hm
  rw [he, Complex.ofReal_re] at hm
  calc
    _ = ∫ t in Ioo (0 : ℝ) a, (complexHalfPowerConvolutionIntegrand a t).re := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [complexHalfPower_eq_ofReal ht.1.le ht.2.le, Complex.ofReal_re]
    _ = _ := hm

/-- The nonnegative extended integral is the form needed for Tonelli. -/
theorem lintegral_halfPowerConvolution (a : ℝ) (ha : 0 < a) :
    (∫⁻ t in Ioo (0 : ℝ) a, ENNReal.ofReal (halfPowerConvolutionIntegrand a t)) =
      ENNReal.ofReal Real.pi := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_halfPowerConvolution a ha) ?_,
    integral_halfPowerConvolution a ha]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)

private def halfPowerWeight (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (t ^ (-(1 : ℝ) / 2))
private lemma measurable_halfPowerWeight : Measurable halfPowerWeight :=
  ENNReal.measurable_ofReal.comp (measurable_id.pow_const (-(1 : ℝ) / 2))

private def positiveTimeShearProfile (F : ℝ → ℝ≥0∞) (q : ℝ × ℝ) : ℝ≥0∞ :=
  if 0 < q.1 ∧ q.1 < q.2 then
    halfPowerWeight q.1 * halfPowerWeight (q.2 - q.1) * F q.2 else 0

private lemma measurable_positiveTimeShearProfile {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    Measurable (positiveTimeShearProfile F) := by
  have hzero : MeasurableSet {q : ℝ × ℝ | 0 < q.1} :=
    measurableSet_lt measurable_const measurable_fst
  have hlt : MeasurableSet {q : ℝ × ℝ | q.1 < q.2} :=
    measurableSet_lt measurable_fst measurable_snd
  have hd : MeasurableSet {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2} := hzero.inter hlt
  have hp : Measurable (fun q : ℝ × ℝ =>
      halfPowerWeight q.1 * halfPowerWeight (q.2 - q.1) * F q.2) := by
    simpa only [Function.comp_def, Pi.mul_def, Pi.sub_def, id_eq] using
      ((measurable_halfPowerWeight.comp measurable_fst).mul
        (measurable_halfPowerWeight.comp (measurable_snd.sub measurable_fst))).mul
          (hF.comp measurable_snd)
  exact Measurable.ite hd hp measurable_const

private lemma lintegral_positiveTimeShearProfile {F : ℝ → ℝ≥0∞} (_hF : Measurable F) (u : ℝ) :
    (∫⁻ s, positiveTimeShearProfile F (s, u)) =
      (Ioi (0 : ℝ)).indicator (fun u => ENNReal.ofReal Real.pi * F u) u := by
  have he : (fun s : ℝ => positiveTimeShearProfile F (s, u)) =
      (Ioo (0 : ℝ) u).indicator (fun s => halfPowerWeight s * halfPowerWeight (u - s) * F u) := by
    funext s
    by_cases hs : 0 < s ∧ s < u <;>
      simp [positiveTimeShearProfile, Set.mem_Ioo, hs]
  rw [he, lintegral_indicator measurableSet_Ioo]
  by_cases hu : 0 < u
  · rw [Set.indicator_of_mem (show u ∈ Ioi (0 : ℝ) from hu)]
    have hp : Measurable (fun s : ℝ => halfPowerWeight s * halfPowerWeight (u - s)) := by
      simpa only [Function.comp_def, Pi.mul_def, Pi.sub_def, id_eq] using measurable_halfPowerWeight.mul
        (measurable_halfPowerWeight.comp (measurable_const.sub measurable_id))
    rw [lintegral_mul_const (F u) hp]
    have hc : (∫⁻ s in Ioo (0 : ℝ) u, halfPowerWeight s * halfPowerWeight (u - s)) =
        ENNReal.ofReal Real.pi := by
      calc
        _ = ∫⁻ s in Ioo (0 : ℝ) u, ENNReal.ofReal (halfPowerConvolutionIntegrand u s) := by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          exact (ENNReal.ofReal_mul (Real.rpow_nonneg hs.1.le _)).symm
        _ = _ := lintegral_halfPowerConvolution u hu
    rw [hc]
  · rw [Ioo_eq_empty_of_le (le_of_not_gt hu), Measure.restrict_empty, lintegral_zero_measure,
      Set.indicator_of_notMem (show u ∉ Ioi (0 : ℝ) from hu)]

/-- The exact time-simplex coefficient after the volume-preserving shear
(s,t) ↦ (s,s+t). This remains valid when either side is infinite. -/
theorem lintegral_halfPower_sum (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (s ^ (-(1 : ℝ) / 2)) * ENNReal.ofReal (t ^ (-(1 : ℝ) / 2)) * F (s + t)) =
        ENNReal.ofReal Real.pi * ∫⁻ u in Ioi (0 : ℝ), F u := by
  let B : ℝ × ℝ → ℝ≥0∞ := fun q => halfPowerWeight q.1 * halfPowerWeight q.2 * F (q.1 + q.2)
  let S : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
  have hB : Measurable B := by
    exact ((measurable_halfPowerWeight.comp measurable_fst).mul
      (measurable_halfPowerWeight.comp measurable_snd)).mul
        (hF.comp (measurable_fst.add measurable_snd))
  have hS : MeasurableSet S := measurableSet_Ioi.prod measurableSet_Ioi
  have he : (fun q : ℝ × ℝ => positiveTimeShearProfile F (q.1, q.1 + q.2)) = S.indicator B := by
    funext q
    by_cases hs : 0 < q.1
    · by_cases ht : 0 < q.2
      · have hm : q ∈ S := ⟨hs, ht⟩
        have hd : 0 < q.1 ∧ q.1 < q.1 + q.2 := ⟨hs, by linarith⟩
        simp only [positiveTimeShearProfile, ite_eq_left hd, Set.indicator_of_mem hm, B,
          add_sub_cancel_left]
      · have hm : q ∉ S := fun h => ht h.2
        have hd : ¬(0 < q.1 ∧ q.1 < q.1 + q.2) := fun h => ht (by linarith [h.2])
        simp only [positiveTimeShearProfile, ite_eq_right hd, Set.indicator_of_notMem hm]
    · have hm : q ∉ S := fun h => hs h.1
      have hd : ¬(0 < q.1 ∧ q.1 < q.1 + q.2) := fun h => hs h.1
      simp only [positiveTimeShearProfile, ite_eq_right hd, Set.indicator_of_notMem hm]
  have hW := measurable_positiveTimeShearProfile hF
  have hMP : MeasurePreserving (fun q : ℝ × ℝ => (q.1, q.1 + q.2))
      ((volume : Measure ℝ).prod volume) ((volume : Measure ℝ).prod volume) :=
    measurePreserving_prod_add _ _
  calc
    _ = ∫⁻ q in S, B q :=
      (setLIntegral_prod (μ := (volume : Measure ℝ)) (ν := volume)
        (s := Ioi (0 : ℝ)) (t := Ioi (0 : ℝ)) B hB.aemeasurable).symm
    _ = ∫⁻ q, S.indicator B q := (lintegral_indicator hS B).symm
    _ = ∫⁻ q : ℝ × ℝ, positiveTimeShearProfile F (q.1, q.1 + q.2) := by rw [he]
    _ = ∫⁻ q : ℝ × ℝ, positiveTimeShearProfile F q := hMP.lintegral_comp hW
    _ = ∫⁻ u : ℝ, ∫⁻ s : ℝ, positiveTimeShearProfile F (s, u) :=
      lintegral_prod_symm _ hW.aemeasurable
    _ = ∫⁻ u : ℝ, (Ioi (0 : ℝ)).indicator (fun u => ENNReal.ofReal Real.pi * F u) u :=
      lintegral_congr (fun u => lintegral_positiveTimeShearProfile hF u)
    _ = ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal Real.pi * F u :=
      lintegral_indicator measurableSet_Ioi _
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end StrongCoupling.Analysis.Riesz
