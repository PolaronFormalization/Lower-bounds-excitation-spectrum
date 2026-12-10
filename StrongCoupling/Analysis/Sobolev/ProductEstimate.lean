module

public import MathPhys.Analysis.Fourier.Physical
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.IntegrableFourier
public import StrongCoupling.Analysis.Sobolev.ProductWeight

/-!
# Sobolev product estimate on the smooth compact core

For m ≥ 2 the Fourier transform belongs to L¹. Applying Young’s inequality to
the two weighted convolution terms bounds the Hᵐ norm of the product.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2 StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter Set
namespace StrongCoupling.Analysis.Sobolev
local notation "E" => ℝ³

private lemma integrable_test_fourier (f : Test) :
    Integrable (fourierIntegral f.val) (volume : Measure E) := by
  have he : fourierIntegral f.val = (schwartzFourier f.val : E → ℂ) := by
    funext k
    exact (schwartzFourier_apply f.val k).symm
  rw [he]
  exact (schwartzFourier f.val).integrable (μ := (volume : Measure E))

private def absFourierOne (f : Test) : Lp ℂ 1 (volume : Measure E) :=
  (((memLp_one_iff_integrable.mpr (integrable_test_fourier f).norm).ofReal (K := ℂ))).toLp
    (fun k => (‖fourierIntegral f.val k‖ : ℂ))

private lemma absFourierOne_ae (f : Test) :
    absFourierOne f =ᵐ[volume] (fun k => (‖fourierIntegral f.val k‖ : ℂ)) :=
  MemLp.coeFn_toLp _

private lemma absFourierOne_norm (f : Test) :
    ‖absFourierOne f‖ = ∫ k, ‖fourierIntegral f.val k‖ := by
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [absFourierOne_ae f] with k hk
  rw [hk, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]

private def absWeightedFourierTwo (m : ℕ) (f : Test) : L²₃ :=
  ((test_weighted_fourier_norm_memLp m f).ofReal (K := ℂ)).toLp
    (fun k => ((polynomialWeight m k * ‖fourierIntegral f.val k‖ : ℝ) : ℂ))

private lemma absWeightedFourierTwo_ae (m : ℕ) (f : Test) :
    absWeightedFourierTwo m f =ᵐ[volume]
      (fun k => ((polynomialWeight m k * ‖fourierIntegral f.val k‖ : ℝ) : ℂ)) :=
  MemLp.coeFn_toLp _

private lemma absWeightedFourierTwo_norm (m : ℕ) (f : Test) :
    ‖absWeightedFourierTwo m f‖ =
      lpNorm (fun k => (polynomialWeight m k : ℂ) * fourierIntegral f.val k) 2 volume := by
  rw [absWeightedFourierTwo, Lp.norm_toLp]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_norm_ae
    ((test_weighted_fourier_norm_memLp m f).ofReal (K := ℂ)).aestronglyMeasurable
    (test_weighted_fourier_memLp m f).aestronglyMeasurable
  filter_upwards [] with k
  rw [RCLike.norm_ofReal, abs_of_nonneg
    (mul_nonneg (polynomialWeight_nonneg m k) (norm_nonneg _)),
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (polynomialWeight_nonneg m k)]

private def realWeightedConvolution (m : ℕ) (f g : Test) (k : E) : ℝ :=
  ∫ q, ‖fourierIntegral f.val q‖ *
    (polynomialWeight m (k - q) * ‖fourierIntegral g.val (k - q)‖)

private lemma realWeightedConvolution_nonneg (m : ℕ) (f g : Test) (k : E) :
    0 ≤ realWeightedConvolution m f g k :=
  integral_nonneg fun _ => mul_nonneg (norm_nonneg _)
    (mul_nonneg (polynomialWeight_nonneg m _) (norm_nonneg _))

private def weightedConvolutionClass (m : ℕ) (f g : Test) : L²₃ :=
  translationConvolution 2 (absFourierOne f) (absWeightedFourierTwo m g)

private lemma weightedConvolutionClass_ae (m : ℕ) (f g : Test) :
    weightedConvolutionClass m f g =ᵐ[volume]
      (fun k => (realWeightedConvolution m f g k : ℂ)) := by
  have ha := translationConvolution_ae 2 (by norm_num) (absFourierOne f) (absWeightedFourierTwo m g)
  have he := ordinaryConvolution_eq_of_ae_eq 2 (absFourierOne f) (absWeightedFourierTwo m g)
    (absFourierOne_ae f) (absWeightedFourierTwo_ae m g)
  filter_upwards [ha] with k hk
  change weightedConvolutionClass m f g k =
    ordinaryConvolution 2 (absFourierOne f) (absWeightedFourierTwo m g) k at hk
  rw [hk, he]
  unfold realWeightedConvolution
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  exact Eventually.of_forall fun q => (Complex.ofReal_mul _ _).symm

private lemma weightedConvolutionClass_norm_le (m : ℕ) (f g : Test) :
    ‖weightedConvolutionClass m f g‖ ≤ ‖absFourierOne f‖ * ‖absWeightedFourierTwo m g‖ :=
  norm_translationConvolution_le 2 _ _

private lemma weightedConvolution_swap (m : ℕ) (f g : Test) (k : E) :
    (∫ q, (polynomialWeight m q * ‖fourierIntegral f.val q‖) *
      ‖fourierIntegral g.val (k - q)‖) = realWeightedConvolution m g f k := by
  calc
    _ = ∫ q, ‖fourierIntegral g.val (k - q)‖ *
        (polynomialWeight m (k - (k - q)) * ‖fourierIntegral f.val (k - (k - q))‖) := by
      apply integral_congr_ae
      filter_upwards [] with q
      rw [sub_sub_cancel]
      ring
    _ = _ := by
      let F : E → ℝ := fun q => ‖fourierIntegral g.val q‖ *
        (polynomialWeight m (k - q) * ‖fourierIntegral f.val (k - q)‖)
      have ht := ((volume : Measure E).measurePreserving_sub_left k).integral_comp
        (Homeomorph.subLeft k).measurableEmbedding F
      change (∫ q, F (k - q)) = ∫ q, F q
      exact ht

/-- Weighted Fourier L² estimate at every order. The algebra estimate for m ≥ 2
uses the L¹ bounds for the Fourier factors. -/
theorem test_weighted_fourier_product_l2_bound (m : ℕ) (f g : Test) :
    lpNorm (fun k => (polynomialWeight m k : ℂ) *
      fourierIntegral (fun x => f.val x * g.val x) k) 2 volume ≤
      dilationAmplitude ℝ³ (2 * Real.pi) * (2 : ℝ) ^ m *
        (lpNorm (fun k => (polynomialWeight m k : ℂ) * fourierIntegral f.val k) 2 volume *
            (∫ k, ‖fourierIntegral g.val k‖) +
          (∫ k, ‖fourierIntegral f.val k‖) *
            lpNorm (fun k => (polynomialWeight m k : ℂ) * fourierIntegral g.val k) 2 volume) := by
  let φ := Test.mulSmooth f.val (f.val.smooth (⊤ : ℕ∞)) g
  have hφ : (φ.val : E → ℂ) = (fun x => f.val x * g.val x) := by
    funext x
    rfl
  have hp : MemLp (fun k => (polynomialWeight m k : ℂ) *
      fourierIntegral (fun x => f.val x * g.val x) k) 2 (volume : Measure E) := by
    have hi := test_weighted_fourier_memLp m φ
    rwa [hφ] at hi
  let W : L²₃ := hp.toLp _
  let C : L²₃ := weightedConvolutionClass m g f + weightedConvolutionClass m f g
  have hA : 0 ≤ dilationAmplitude ℝ³ (2 * Real.pi) * (2 : ℝ) ^ m :=
    mul_nonneg (Real.rpow_pos_of_pos fourierScale_pos _).le (pow_nonneg (by norm_num) _)
  have hb : ‖W‖ ≤ (dilationAmplitude ℝ³ (2 * Real.pi) * (2 : ℝ) ^ m) * ‖C‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hp.coeFn_toLp, weightedConvolutionClass_ae m g f,
      weightedConvolutionClass_ae m f g,
      Lp.coeFn_add (weightedConvolutionClass m g f) (weightedConvolutionClass m f g)]
      with k hw hgf hfg hc
    change ‖W k‖ ≤ _
    change W k = _ at hw
    change C k = weightedConvolutionClass m g f k + weightedConvolutionClass m f g k at hc
    rw [hw, hc, hgf, hfg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (polynomialWeight_nonneg m k), ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_of_nonneg (add_nonneg
        (realWeightedConvolution_nonneg m g f k) (realWeightedConvolution_nonneg m f g k))]
    have hh := test_weighted_fourier_product_pointwise m f g k
    rw [weightedConvolution_swap] at hh
    exact hh
  have hC : ‖C‖ ≤ ‖absFourierOne g‖ * ‖absWeightedFourierTwo m f‖ +
      ‖absFourierOne f‖ * ‖absWeightedFourierTwo m g‖ :=
    (norm_add_le _ _).trans (add_le_add (weightedConvolutionClass_norm_le m g f)
      (weightedConvolutionClass_norm_le m f g))
  have hh := hb.trans (mul_le_mul_of_nonneg_left hC hA)
  rw [absFourierOne_norm, absFourierOne_norm, absWeightedFourierTwo_norm,
    absWeightedFourierTwo_norm] at hh
  change ‖hp.toLp _‖ ≤ _ at hh
  rw [Lp.norm_toLp] at hh
  rw [toReal_eLpNorm] at hh
  convert hh using 1; ring

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter
namespace StrongCoupling.Analysis.Sobolev

lemma test_weighted_lpNorm_eq (m : ℕ) (f : Test) :
    lpNorm (fun k => (polynomialWeight m k : ℂ) * fourierIntegral f.val k) 2 volume =
      ‖weightedFourierClass (ofTest m f)‖ := by
  have he : weightedFourierClass (ofTest m f) =ᵐ[volume]
      (fun k => (polynomialWeight m k : ℂ) * fourierIntegral f.val k) := by
    filter_upwards [weightedFourierClass_ae (ofTest m f),
      physicalFourier_schwartz_ae f.val] with k hw hf
    rw [hw]
    rw [ofTest_zeroth]
    change (physicalFourier ℝ³ ℂ) (Test.toLp 2 f) k = fourierIntegral f.val k at hf
    change (polynomialWeight m k : ℂ) * (physicalFourier ℝ³ ℂ)
      (Test.toLp 2 f) k = _
    rw [hf]
  rw [Lp.norm_def, eLpNorm_congr_ae he]
  rfl

lemma polynomialWeight_two_le {m : ℕ} (hm : 2 ≤ m) (k : ℝ³) :
    polynomialWeight 2 k ≤ polynomialWeight m k := by
  apply (sq_le_sq₀ (polynomialWeight_nonneg 2 k) (polynomialWeight_nonneg m k)).mp
  rw [polynomialWeight_sq, polynomialWeight_sq]
  exact pow_le_pow_right₀ (by nlinarith [sq_nonneg ‖k‖]) hm

lemma weightedFourierClass_norm_le_sobolev {m : ℕ} (u : WeakSpace m) :
    ‖weightedFourierClass u‖ ≤ (2 : ℝ) ^ m * ‖u‖ := by
  have hp : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by
    calc
      _ = ((2 : ℝ) ^ 2) ^ m := by norm_num
      _ = _ := pow_right_comm _ _ _
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (pow_nonneg (by norm_num) m) (norm_nonneg _))).mp
  rw [mul_pow, ← hp]
  exact weightedFourierClass_norm_sq_le_sobolev u

lemma sobolev_norm_le_weightedFourierClass {m : ℕ} (u : WeakSpace m) :
    ‖u‖ ≤ Real.sqrt (Fintype.card (MultiIndex m)) * ‖weightedFourierClass u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  exact sobolev_norm_sq_le_weightedFourierClass u

/-- The verified reciprocal quadratic Fourier weight controls the L¹ factor
directly at order m; no lower-order graph is introduced. -/
lemma test_fourier_l1_le_weighted {m : ℕ} (hm : 2 ≤ m) (f : Test) :
    (∫ k, ‖fourierIntegral f.val k‖) ≤
      Real.pi * ‖weightedFourierClass (ofTest m f)‖ := by
  let u := ofTest m f
  let u0 := u.val (MultiIndex.zero m)
  have hmW := memLp_weightedFourier_of_graph u
  have htwo : MemLp (weightedFourier 2 u0) 2 volume := by
    apply hmW.of_le_mul (c := 1) (aestronglyMeasurable_weightedFourier 2 u0)
    filter_upwards [] with k
    change ‖(polynomialWeight 2 k : ℂ) * (physicalFourier ℝ³ ℂ) u0 k‖ ≤
      1 * ‖(polynomialWeight m k : ℂ) * (physicalFourier ℝ³ ℂ) u0 k‖
    rw [one_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (polynomialWeight_nonneg 2 k),
      Real.norm_of_nonneg (polynomialWeight_nonneg m k)]
    exact mul_le_mul_of_nonneg_right (polynomialWeight_two_le hm k) (norm_nonneg _)
  have hnorm : ‖htwo.toLp (weightedFourier 2 u0)‖ ≤ ‖weightedFourierClass u‖ := by
    refine (Lp.norm_le_mul_norm_of_ae_le_mul (c := 1) ?_).trans_eq (one_mul _)
    filter_upwards [htwo.coeFn_toLp, weightedFourierClass_ae u] with k h2 hmk
    rw [h2, hmk]
    change ‖(polynomialWeight 2 k : ℂ) * (physicalFourier ℝ³ ℂ) u0 k‖ ≤
      1 * ‖(polynomialWeight m k : ℂ) * (physicalFourier ℝ³ ℂ) u0 k‖
    rw [one_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (polynomialWeight_nonneg 2 k),
      Real.norm_of_nonneg (polynomialWeight_nonneg m k)]
    exact mul_le_mul_of_nonneg_right (polynomialWeight_two_le hm k) (norm_nonneg _)
  calc
    _ = ∫ k, ‖(physicalFourier ℝ³ ℂ) u0 k‖ := by
      apply integral_congr_ae
      filter_upwards [physicalFourier_schwartz_ae f.val] with k hk
      change (physicalFourier ℝ³ ℂ) u0 k = fourierIntegral f.val k at hk
      rw [hk]
    _ ≤ Real.pi * ‖htwo.toLp (weightedFourier 2 u0)‖ :=
      integral_norm_fourier_le_pi_weighted u0 htwo
    _ ≤ _ := mul_le_mul_of_nonneg_left hnorm Real.pi_pos.le

def testProductConstant (m : ℕ) : ℝ :=
  Real.sqrt (Fintype.card (MultiIndex m)) *
    (2 * Real.pi * dilationAmplitude ℝ³ (2 * Real.pi) * ((2 : ℝ) ^ m) ^ 3)

lemma testProductConstant_nonneg (m : ℕ) : 0 ≤ testProductConstant m := by
  have hA : 0 ≤ dilationAmplitude ℝ³ (2 * Real.pi) :=
    (Real.rpow_pos_of_pos fourierScale_pos _).le
  unfold testProductConstant
  positivity

theorem test_product_norm_le {m : ℕ} (hm : 2 ≤ m) (f g : Test) :
    ‖ofTest m (Test.mul f g)‖ ≤
      testProductConstant m * ‖ofTest m f‖ * ‖ofTest m g‖ := by
  let F := ofTest m f
  let G := ofTest m g
  let P := ofTest m (Test.mul f g)
  have hc := test_weighted_fourier_product_l2_bound m f g
  have he : ((Test.mul f g).val : ℝ³ → ℂ) =
      (fun x => f.val x * g.val x) := by
    funext x
    rfl
  rw [← he, test_weighted_lpNorm_eq, test_weighted_lpNorm_eq,
    test_weighted_lpNorm_eq] at hc
  have hL := test_fourier_l1_le_weighted hm f
  have hR := test_fourier_l1_le_weighted hm g
  have hinside := add_le_add
    (mul_le_mul_of_nonneg_left hR (norm_nonneg (weightedFourierClass F)))
    (mul_le_mul_of_nonneg_right hL (norm_nonneg (weightedFourierClass G)))
  have hA : 0 ≤ dilationAmplitude ℝ³ (2 * Real.pi) * (2 : ℝ) ^ m :=
    mul_nonneg (Real.rpow_pos_of_pos fourierScale_pos _).le (pow_nonneg (by norm_num) _)
  have hprod : ‖weightedFourierClass P‖ ≤
      (2 * Real.pi * dilationAmplitude ℝ³ (2 * Real.pi) * (2 : ℝ) ^ m) *
        (‖weightedFourierClass F‖ * ‖weightedFourierClass G‖) := by
    have hh := hc.trans (mul_le_mul_of_nonneg_left hinside hA)
    convert hh using 1; ring
  have hweights := mul_le_mul (weightedFourierClass_norm_le_sobolev F)
    (weightedFourierClass_norm_le_sobolev G) (norm_nonneg _)
    (mul_nonneg (pow_nonneg (by norm_num) _) (norm_nonneg _))
  have hcoef : 0 ≤ 2 * Real.pi * dilationAmplitude ℝ³ (2 * Real.pi) * (2 : ℝ) ^ m := by
    have hAA : 0 ≤ dilationAmplitude ℝ³ (2 * Real.pi) :=
      (Real.rpow_pos_of_pos fourierScale_pos _).le
    positivity
  have hh := (sobolev_norm_le_weightedFourierClass P).trans
    (mul_le_mul_of_nonneg_left (hprod.trans (mul_le_mul_of_nonneg_left hweights hcoef))
      (Real.sqrt_nonneg _))
  unfold testProductConstant
  convert hh using 1; ring

theorem exists_test_sobolev_product_bound (m : ℕ) (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f g : Test,
      ‖ofTest m (Test.mul f g)‖ ≤
        C * ‖ofTest m f‖ * ‖ofTest m g‖ :=
  ⟨testProductConstant m, testProductConstant_nonneg m,
    test_product_norm_le hm⟩

end StrongCoupling.Analysis.Sobolev

end
