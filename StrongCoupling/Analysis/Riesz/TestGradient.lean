module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Riesz.Fourier
public import StrongCoupling.Analysis.Riesz.Tests
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Fourier

/-!
# Weak derivatives of the potential of a test function
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter Finset
open scoped Topology ENNReal InnerProductSpace
namespace StrongCoupling.Analysis.Riesz

local instance testGradientSix : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Fourier representative of the jth derivative, on the compact test class. -/
def testGradientFourier (j : Fin 3) (φ : Test)
    (k : ℝ³) : ℂ :=
  Complex.I * (k j : ℂ) * ((‖k‖⁻¹ : ℝ) •
    (physicalFourier ℝ³ ℂ) (Test.toLp 2 φ) k)

private lemma measurable_testGradientFourier (j : Fin 3) (φ : Test) :
    AEStronglyMeasurable (testGradientFourier j φ) volume := by
  have hc : Measurable (fun k : ℝ³ => Complex.I * (k j : ℂ)) := by
    simpa only [Pi.mul_def, Function.comp_def] using
      (measurable_const (a := Complex.I)).mul
        (Complex.measurable_ofReal.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).measurable)
  have hr : Measurable (fun k : ℝ³ => (‖k‖⁻¹ : ℝ)) := measurable_norm.fun_inv
  have hm := hc.aestronglyMeasurable.mul (hr.aestronglyMeasurable.smul
    (Lp.aestronglyMeasurable ((physicalFourier ℝ³ ℂ) (Test.toLp 2 φ))))
  change AEStronglyMeasurable (fun k : ℝ³ =>
    Complex.I * (k j : ℂ) * ((‖k‖⁻¹ : ℝ) • (physicalFourier ℝ³ ℂ) (Test.toLp 2 φ) k)) volume
  simpa only [Pi.mul_def, Pi.smul_def'] using hm

lemma norm_testGradientFourier_le (j : Fin 3) (φ : Test)
    {k : ℝ³} (hk : k ≠ 0) :
    ‖testGradientFourier j φ k‖ ≤
      ‖(physicalFourier ℝ³ ℂ) (Test.toLp 2 φ) k‖ := by
  have hc : |k j| ≤ ‖k‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le k j
  have hb : |k j| * ‖k‖⁻¹ ≤ 1 := by
    exact (mul_le_mul_of_nonneg_right hc (inv_nonneg.mpr (norm_nonneg k))).trans_eq
      (mul_inv_cancel₀ (norm_ne_zero_iff.mpr hk))
  change ‖Complex.I * (k j : ℂ) * ((‖k‖⁻¹ : ℝ) •
    (physicalFourier ℝ³ ℂ) (Test.toLp 2 φ) k)‖ ≤ _
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg k)), ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans_eq (one_mul _)

lemma memLp_testGradientFourier (j : Fin 3) (φ : Test) :
    MemLp (testGradientFourier j φ) 2 volume := by
  apply (Lp.memLp ((physicalFourier ℝ³ ℂ) (Test.toLp 2 φ))).of_le
    (measurable_testGradientFourier j φ)
  have hn : ∀ᵐ k : ℝ³ ∂volume, k ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hn] with k hk
  exact norm_testGradientFourier_le j φ hk

/-- Actual L² derivative classes, using the inverse physical unitary. -/
def testDerivative (j : Fin 3) (φ : Test) : L²₃ :=
  (physicalFourier ℝ³ ℂ).symm ((memLp_testGradientFourier j φ).toLp (testGradientFourier j φ))

lemma physicalFourier_testDerivative_ae (j : Fin 3) (φ : Test) :
    (physicalFourier ℝ³ ℂ) (testDerivative j φ) =ᵐ[volume] testGradientFourier j φ := by
  unfold testDerivative
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (memLp_testGradientFourier j φ).coeFn_toLp

private lemma physicalFourier_testConvolutionLp_test_ae (φ : Test) :
    (physicalFourier ℝ³ ℂ) (testConvolutionLp φ) =ᵐ[volume]
      (fun k => (‖k‖⁻¹ : ℝ) • (physicalFourier ℝ³ ℂ) (Test.toLp 2 φ) k) := by
  have hu : (physicalFourier ℝ³ ℂ) (testConvolutionLp φ) =ᵐ[volume]
      inverseRadiusFourierTest φ := by
    unfold testConvolutionLp
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (memLp_inverse_radius_physicalFourier_test φ).coeFn_toLp
  filter_upwards [hu, physicalFourier_schwartz_ae φ.val] with k hu hφ
  rw [hu]
  exact congrArg (fun z : ℂ => (‖k‖⁻¹ : ℝ) • z) hφ.symm

lemma testDerivative_weak_identity (j : Fin 3) (φ : Test) :
    ∀ ψ : Test,
      ⟪Test.toLp 2 ψ, testDerivative j φ⟫_ℂ =
        -⟪Test.toLp 2 (Test.coordinateDerivative j ψ),
          testConvolutionLp φ⟫_ℂ := by
  apply weak_coordinate_identity_of_fourier j
  filter_upwards [physicalFourier_testConvolutionLp_test_ae φ,
    physicalFourier_testDerivative_ae j φ] with k hu hd
  rw [hu, hd]
  simp only [testGradientFourier, Complex.real_smul, Complex.ofReal_inv, mul_assoc]

/-- Membership of the test convolution in the closed H¹ graph. -/
def testSobolev (φ : Test) : WeakSpace 1 :=
  firstOrderOfWeakDerivatives (testConvolutionLp φ) (testDerivative · φ)
    (fun j => testDerivative_weak_identity j φ)

lemma testSobolev_zero (φ : Test) :
    (testSobolev φ).val (MultiIndex.zero 1) = testConvolutionLp φ :=
  firstOrderCoordinates_zero _ _

lemma testSobolev_first (φ : Test) (j : Fin 3) :
    (testSobolev φ).val (firstIndex j) = testDerivative j φ :=
  firstOrderCoordinates_first _ _ _

private lemma testGradientFourier_norm_sum (φ : Test)
    {k : ℝ³} (hk : k ≠ 0) :
    (∑ j : Fin 3, ‖testGradientFourier j φ k‖ ^ 2) =
      ‖(physicalFourier ℝ³ ℂ) (Test.toLp 2 φ) k‖ ^ 2 := by
  have he (j : Fin 3) : ‖testGradientFourier j φ k‖ ^ 2 =
      (k j) ^ 2 * ((‖k‖⁻¹) ^ 2 *
        ‖(physicalFourier ℝ³ ℂ) (Test.toLp 2 φ) k‖ ^ 2) := by
    simp only [testGradientFourier, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, norm_smul,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg k)), mul_pow, sq_abs]
  simp_rw [he]
  rw [← Finset.sum_mul, ← EuclideanSpace.real_norm_sq_eq]
  field_simp [norm_ne_zero_iff.mpr hk]

/-- Exact gradient energy: the three multipliers k_j/|k| have squared sum one a.e. -/
theorem testSobolev_gradient_energy (φ : Test) :
    (∑ j : Fin 3, ‖(testSobolev φ).val (firstIndex j)‖ ^ 2) =
      ‖Test.toLp 2 φ‖ ^ 2 := by
  have hi (j : Fin 3) : Integrable (fun k => ‖testGradientFourier j φ k‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (measurable_testGradientFourier j φ)).mp
      (memLp_testGradientFourier j φ)
  have hn (j : Fin 3) : ‖testDerivative j φ‖ ^ 2 =
      ∫ k, ‖testGradientFourier j φ k‖ ^ 2 := by
    rw [← (physicalFourier ℝ³ ℂ).norm_map (testDerivative j φ), MathPhys.L2.norm_sq (𝕜 := ℂ)]
    apply integral_congr_ae
    exact (physicalFourier_testDerivative_ae j φ).mono (fun k hk => congrArg (fun z : ℂ => ‖z‖ ^ 2) hk)
  simp_rw [testSobolev_first, hn]
  rw [← integral_finsetSum Finset.univ (fun j _ => hi j)]
  calc
    _ = ∫ k, ‖(physicalFourier ℝ³ ℂ) (Test.toLp 2 φ) k‖ ^ 2 := by
      apply integral_congr_ae
      have hn : ∀ᵐ k : ℝ³ ∂volume, k ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hn] with k hk
      exact testGradientFourier_norm_sum φ hk
    _ = ‖(physicalFourier ℝ³ ℂ) (Test.toLp 2 φ)‖ ^ 2 := (MathPhys.L2.norm_sq (𝕜 := ℂ) _).symm
    _ = _ := by rw [(physicalFourier ℝ³ ℂ).norm_map]

lemma testSobolev_gradient_norm (φ : Test) :
    gradientNorm (testSobolev φ) = ‖Test.toLp 2 φ‖ := by
  unfold gradientNorm
  rw [testSobolev_gradient_energy, Real.sqrt_sq (norm_nonneg _)]

/-- The L⁶ Riesz test class, obtained by the already proved H¹ Sobolev inequality. -/
def testLpSix (φ : Test) :
    Lp ℂ 6 (volume : Measure ℝ³) := toLpSix (testSobolev φ)

lemma testLpSix_ae (φ : Test) :
    testLpSix φ =ᵐ[volume] testConvolution φ := by
  have he := toLpSix_ae (testSobolev φ)
  rw [testSobolev_zero] at he
  exact he.trans (testConvolutionLp_ae φ)

/-- The source sharp test bound needed to extend I₁:L²→L⁶ by density. -/
theorem norm_testLpSix_le (φ : Test) :
    ‖testLpSix φ‖ ≤ (4 / Real.sqrt 3) * ‖Test.toLp 2 φ‖ := by
  exact (toLpSix_norm_le (testSobolev φ)).trans_eq
    (congrArg (fun r : ℝ => (4 / Real.sqrt 3) * r) (testSobolev_gradient_norm φ))

end StrongCoupling.Analysis.Riesz

end
