module

public import MathPhys.Analysis.Fourier.Physical
public import StrongCoupling.Analysis.Riesz.Convolution
public import StrongCoupling.Analysis.Riesz.ConvolutionOperator
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.FourierProduct
public import StrongCoupling.Analysis.Sobolev.WeightedNorm

/-!
# Polynomial weights on the convolution of two Fourier transforms

The radial polynomial weight of a sum is bounded by a multiple of the sum of
the individual weights. This permits a weighted convolution estimate.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter
open scoped ENNReal
namespace StrongCoupling.Analysis.Sobolev
local notation "E" => ℝ³

theorem polynomialWeight_add_le (m : ℕ) (x y : E) :
    polynomialWeight m (x + y) ≤ (2 : ℝ) ^ m *
      (polynomialWeight m x + polynomialWeight m y) := by
  have hpow : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by
    calc
      _ = ((2 : ℝ) ^ 2) ^ m := by norm_num
      _ = _ := pow_right_comm _ _ _
  have hhalf (p q : E) (hpq : ‖p‖ ^ 2 ≤ ‖q‖ ^ 2) :
      polynomialWeight m (p + q) ≤ (2 : ℝ) ^ m * polynomialWeight m q := by
    have hn : ‖p + q‖ ^ 2 ≤ 2 * (‖p‖ ^ 2 + ‖q‖ ^ 2) := by
      have hh := pow_le_pow_left₀ (norm_nonneg (p + q)) (norm_add_le p q) 2
      nlinarith [sq_nonneg (‖p‖ - ‖q‖)]
    have hbase : 1 + ‖p + q‖ ^ 2 ≤ 4 * (1 + ‖q‖ ^ 2) := by nlinarith
    have hs := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 + ‖p + q‖ ^ 2) hbase m
    rw [mul_pow, ← polynomialWeight_sq, ← polynomialWeight_sq, hpow, ← mul_pow] at hs
    exact (sq_le_sq₀ (polynomialWeight_nonneg m _)
      (mul_nonneg (pow_nonneg (by norm_num) m) (polynomialWeight_nonneg m q))).mp hs
  rcases le_total (‖x‖ ^ 2) (‖y‖ ^ 2) with hxy | hyx
  · exact (hhalf x y hxy).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (polynomialWeight_nonneg m x)) (by positivity))
  · have hh := hhalf y x hyx
    rw [add_comm y x] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (polynomialWeight_nonneg m y)) (by positivity))

lemma test_weighted_fourier_memLp (m : ℕ) (f : Test) :
    MemLp (fun k => (polynomialWeight m k : ℂ) * fourierIntegral f.val k)
      2 (volume : Measure E) := by
  have hi := memLp_weightedFourier_of_graph (ofTest m f)
  rw [ofTest_zeroth] at hi
  apply hi.ae_eq
  filter_upwards [physicalFourier_schwartz_ae f.val] with k hk
  change (physicalFourier ℝ³ ℂ) (Test.toLp 2 f) k =
    fourierIntegral f.val k at hk
  change (polynomialWeight m k : ℂ) * (physicalFourier ℝ³ ℂ)
      (Test.toLp 2 f) k =
    (polynomialWeight m k : ℂ) * fourierIntegral f.val k
  rw [hk]

lemma test_weighted_fourier_norm_memLp (m : ℕ) (f : Test) :
    MemLp (fun k => polynomialWeight m k * ‖fourierIntegral f.val k‖)
      2 (volume : Measure E) := by
  have hi := (test_weighted_fourier_memLp m f).norm
  apply hi.ae_eq
  filter_upwards [] with k
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (polynomialWeight_nonneg m k)]

private lemma test_fourier_norm_memLp (f : Test) :
    MemLp (fun k => ‖fourierIntegral f.val k‖) 2 (volume : Measure E) := by
  have hi : MemLp ((physicalFourier ℝ³ ℂ) (Test.toLp 2 f)) 2
      (volume : Measure E) := Lp.memLp _
  have he : MemLp (fourierIntegral f.val) 2 (volume : Measure E) :=
    hi.ae_eq (physicalFourier_schwartz_ae f.val)
  exact he.norm

lemma integrable_weighted_fourier_product_left (m : ℕ) (f g : Test) (k : E) :
    Integrable (fun q => (polynomialWeight m q * ‖fourierIntegral f.val q‖) *
      ‖fourierIntegral g.val (k - q)‖) (volume : Measure E) := by
  have hg : MemLp (fun q => ‖fourierIntegral g.val (k - q)‖) 2 (volume : Measure E) := by
    simpa only [Function.comp_def] using (test_fourier_norm_memLp g).comp_measurePreserving
      ((volume : Measure E).measurePreserving_sub_left k)
  have hi := (test_weighted_fourier_norm_memLp m f).integrable_mul hg
  change Integrable (fun q => (polynomialWeight m q * ‖fourierIntegral f.val q‖) *
    ‖fourierIntegral g.val (k - q)‖) (volume : Measure E) at hi
  exact hi

lemma integrable_weighted_fourier_product_right (m : ℕ) (f g : Test) (k : E) :
    Integrable (fun q => ‖fourierIntegral f.val q‖ *
      (polynomialWeight m (k - q) * ‖fourierIntegral g.val (k - q)‖))
      (volume : Measure E) := by
  have hg : MemLp (fun q => polynomialWeight m (k - q) *
      ‖fourierIntegral g.val (k - q)‖) 2 (volume : Measure E) := by
    simpa only [Function.comp_def] using (test_weighted_fourier_norm_memLp m g).comp_measurePreserving
      ((volume : Measure E).measurePreserving_sub_left k)
  have hi := (test_fourier_norm_memLp f).integrable_mul hg
  change Integrable (fun q => ‖fourierIntegral f.val q‖ *
    (polynomialWeight m (k - q) * ‖fourierIntegral g.val (k - q)‖))
      (volume : Measure E) at hi
  exact hi

/-- The weighted convolution bound, before taking its L² norm.
Its two right-hand integrals are finite by the preceding lemmas. -/
theorem test_weighted_fourier_product_pointwise (m : ℕ) (f g : Test) (k : E) :
    polynomialWeight m k *
      ‖fourierIntegral (fun x => f.val x * g.val x) k‖ ≤
        dilationAmplitude ℝ³ (2 * Real.pi) * (2 : ℝ) ^ m *
          ((∫ q, (polynomialWeight m q * ‖fourierIntegral f.val q‖) *
            ‖fourierIntegral g.val (k - q)‖) +
           (∫ q, ‖fourierIntegral f.val q‖ *
            (polynomialWeight m (k - q) * ‖fourierIntegral g.val (k - q)‖))) := by
  have hi := physicalFourier_product_integrand_integrable f.val g.val k
  have hl := integrable_weighted_fourier_product_left m f g k
  have hr := integrable_weighted_fourier_product_right m f g k
  have hbound : (∫ q, polynomialWeight m k *
      ‖fourierIntegral f.val q * fourierIntegral g.val (k - q)‖) ≤
      (2 : ℝ) ^ m *
        ((∫ q, (polynomialWeight m q * ‖fourierIntegral f.val q‖) *
          ‖fourierIntegral g.val (k - q)‖) +
         (∫ q, ‖fourierIntegral f.val q‖ *
          (polynomialWeight m (k - q) * ‖fourierIntegral g.val (k - q)‖))) := by
    rw [← integral_add hl hr, ← integral_const_mul]
    apply integral_mono (hi.norm.const_mul _) ((hl.add hr).const_mul _)
    intro q
    dsimp only [Pi.add_apply]
    rw [norm_mul]
    have hw := polynomialWeight_add_le m q (k - q)
    have he : q + (k - q) = k := by abel
    rw [he] at hw
    calc
      _ ≤ ((2 : ℝ) ^ m * (polynomialWeight m q + polynomialWeight m (k - q))) *
          (‖fourierIntegral f.val q‖ * ‖fourierIntegral g.val (k - q)‖) :=
        mul_le_mul_of_nonneg_right hw (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  have hA : 0 ≤ dilationAmplitude ℝ³ (2 * Real.pi) :=
    (Real.rpow_pos_of_pos fourierScale_pos _).le
  rw [fourierIntegral_test_product, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA]
  calc
    _ = dilationAmplitude ℝ³ (2 * Real.pi) * (polynomialWeight m k *
        ‖∫ q, fourierIntegral f.val q * fourierIntegral g.val (k - q)‖) := by ring
    _ ≤ dilationAmplitude ℝ³ (2 * Real.pi) * (polynomialWeight m k *
        ∫ q, ‖fourierIntegral f.val q * fourierIntegral g.val (k - q)‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
        (polynomialWeight_nonneg m k)) hA
    _ = dilationAmplitude ℝ³ (2 * Real.pi) * (∫ q, polynomialWeight m k *
        ‖fourierIntegral f.val q * fourierIntegral g.val (k - q)‖) := by
      rw [integral_const_mul]
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hbound hA
      convert hh using 1
      ring

end StrongCoupling.Analysis.Sobolev

end
