module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Group.Integral

/-!
# The heat semigroup on ℝ³

Completing the square in the product of two heat kernels gives the convolution
law with respect to Euclidean volume. We prove absolute integrability before
evaluating the convolution.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped ContDiff
open scoped InnerProductSpace Convolution

namespace StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The heat kernel for the Laplacian in dimension three. -/
def heatKernel (t : ℝ) (x : ℝ³) : ℝ :=
  (4 * Real.pi * t) ^ (-(3 : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * t))

lemma heatKernel_pos {t : ℝ} (ht : 0 < t) (x : ℝ³) :
    0 < heatKernel t x := by
  unfold heatKernel
  apply mul_pos
  · exact Real.rpow_pos_of_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) ht) _
  · exact Real.exp_pos _

lemma heatKernel_nonneg {t : ℝ} (ht : 0 < t) (x : ℝ³) :
    0 ≤ heatKernel t x := (heatKernel_pos ht x).le

/-- Spatial smoothness also holds for the totalized definition at other times. -/
lemma contDiff_heatKernel (t : ℝ) : ContDiff ℝ ∞ (heatKernel t) :=
  contDiff_const.mul (((contDiff_norm_sq ℝ).neg.div_const (4 * t)).exp)

private lemma integrable_gaussian {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ³ => Real.exp (-b * ‖x‖ ^ 2)) volume := by
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := ℝ³) (b := (b : ℂ)) (show 0 < (b : ℂ).re from hb)
    (0 : ℂ) (0 : ℝ³)
  simp only [zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
    ← Complex.ofReal_mul, ← Complex.ofReal_exp] at hc
  have hr := hc.re
  change Integrable (fun x : ℝ³ =>
    (Real.exp (-b * ‖x‖ ^ 2) : ℂ).re) volume at hr
  simpa only [Complex.ofReal_re] using hr

private lemma heatKernel_gaussian (t : ℝ) :
    heatKernel t = fun x : ℝ³ =>
      (4 * Real.pi * t) ^ (-(3 : ℝ) / 2) *
        Real.exp (-(1 / (4 * t)) * ‖x‖ ^ 2) := by
  funext x
  unfold heatKernel
  congr 2
  ring

lemma integrable_heatKernel {t : ℝ} (ht : 0 < t) :
    Integrable (heatKernel t) (volume : Measure ℝ³) := by
  rw [heatKernel_gaussian]
  exact (integrable_gaussian (div_pos zero_lt_one (mul_pos (by norm_num) ht))).const_mul _

/-- The heat kernel has total mass one at each positive time. -/
theorem integral_heatKernel {t : ℝ} (ht : 0 < t) :
    (∫ x : ℝ³, heatKernel t x) = 1 := by
  have hb : 0 < 1 / (4 * t) := div_pos zero_lt_one (mul_pos (by norm_num) ht)
  have hA : 0 < 4 * Real.pi * t := mul_pos (mul_pos (by norm_num) Real.pi_pos) ht
  have hbase : Real.pi / (1 / (4 * t)) = 4 * Real.pi * t := by
    field_simp [ht.ne']
  have hdim : Module.finrank ℝ ℝ³ = 3 := by
    simp
  rw [heatKernel_gaussian, integral_const_mul,
    GaussianFourier.integral_rexp_neg_mul_sq_norm hb, hdim, hbase,
    ← Real.rpow_add hA]
  norm_num

/-- Complete the square in the two heat kernel exponents. -/
lemma complete_square {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (x y : ℝ³) :
    ‖x - y‖ ^ 2 / (4 * t) + ‖y‖ ^ 2 / (4 * s) =
      ‖x‖ ^ 2 / (4 * (t + s)) +
        ‖y - (s / (t + s)) • x‖ ^ 2 / (4 * (t * s / (t + s))) := by
  simp only [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_smul_right, real_inner_comm y x]
  field_simp [ht.ne', hs.ne', (add_pos ht hs).ne']
  ring

private lemma normalization_product {t s : ℝ}
    (ht : 0 < t) (hs : 0 < s) :
    (4 * Real.pi * t) ^ (-(3 : ℝ) / 2) *
        (4 * Real.pi * s) ^ (-(3 : ℝ) / 2) =
      (4 * Real.pi * (t + s)) ^ (-(3 : ℝ) / 2) *
        (4 * Real.pi * (t * s / (t + s))) ^ (-(3 : ℝ) / 2) := by
  have hA : 0 < 4 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hm : 0 < t * s / (t + s) := div_pos (mul_pos ht hs) (add_pos ht hs)
  rw [← Real.mul_rpow (mul_pos hA ht).le (mul_pos hA hs).le,
    ← Real.mul_rpow (mul_pos hA (add_pos ht hs)).le (mul_pos hA hm).le]
  congr 1
  field_simp [(add_pos ht hs).ne']

/-- Factor the product into two normalized heat kernels. -/
theorem heatKernel_product {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (x y : ℝ³) :
    heatKernel t (x - y) * heatKernel s y =
      heatKernel (t + s) x *
        heatKernel (t * s / (t + s)) (y - (s / (t + s)) • x) := by
  unfold heatKernel
  calc
    _ = ((4 * Real.pi * t) ^ (-(3 : ℝ) / 2) *
        (4 * Real.pi * s) ^ (-(3 : ℝ) / 2)) *
        Real.exp (-(‖x - y‖ ^ 2 / (4 * t) + ‖y‖ ^ 2 / (4 * s))) := by
      rw [neg_add, Real.exp_add]
      simp only [neg_div]
      ring
    _ = ((4 * Real.pi * (t + s)) ^ (-(3 : ℝ) / 2) *
        (4 * Real.pi * (t * s / (t + s))) ^ (-(3 : ℝ) / 2)) *
        Real.exp (-(‖x‖ ^ 2 / (4 * (t + s)) +
          ‖y - (s / (t + s)) • x‖ ^ 2 / (4 * (t * s / (t + s))))) := by
      rw [normalization_product ht hs, complete_square ht hs]
    _ = _ := by
      rw [neg_add, Real.exp_add]
      simp only [neg_div]
      ring

lemma integrable_heatKernel_product {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (x : ℝ³) :
    Integrable (fun y => heatKernel t (x - y) * heatKernel s y) volume := by
  have hm : 0 < t * s / (t + s) := div_pos (mul_pos ht hs) (add_pos ht hs)
  have htranslate :=
    (measurePreserving_sub_right (volume : Measure ℝ³)
      ((s / (t + s)) • x)).integrable_comp_of_integrable (integrable_heatKernel hm)
  change Integrable (fun y : ℝ³ =>
    heatKernel (t * s / (t + s)) (y - (s / (t + s)) • x)) volume at htranslate
  simp_rw [heatKernel_product ht hs]
  exact htranslate.const_mul _

/-- The ordinary convolution integral, with absolute integrability proved above. -/
theorem integral_heatKernel_product {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (x : ℝ³) :
    (∫ y, heatKernel t (x - y) * heatKernel s y) = heatKernel (t + s) x := by
  have hm : 0 < t * s / (t + s) := div_pos (mul_pos ht hs) (add_pos ht hs)
  simp_rw [heatKernel_product ht hs]
  rw [integral_const_mul]
  have htranslation : (∫ y : ℝ³,
      heatKernel (t * s / (t + s)) (y - (s / (t + s)) • x)) =
      ∫ y : ℝ³, heatKernel (t * s / (t + s)) y := by
    simpa only [sub_eq_add_neg] using
      integral_add_right_eq_self (heatKernel (t * s / (t + s))) (-((s / (t + s)) • x))
  rw [htranslation, integral_heatKernel hm, mul_one]

/-- The heat kernels form a convolution semigroup. -/
theorem convolution_heatKernel {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (x : ℝ³) :
    (heatKernel t ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] heatKernel s) x =
      heatKernel (t + s) x := by
  change (∫ y, heatKernel t y * heatKernel s (x - y)) = _
  simp_rw [mul_comm (heatKernel t _) (heatKernel s _)]
  rw [integral_heatKernel_product hs ht, add_comm s t]

end StrongCoupling.Analysis.Riesz
