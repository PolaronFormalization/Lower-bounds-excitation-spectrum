module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.Analysis.InnerProductSpace.Dual
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Riesz.Fourier
public import StrongCoupling.Analysis.Riesz.Gradient
public import StrongCoupling.Analysis.Riesz.Homogeneous
public import StrongCoupling.Analysis.Riesz.TestGradient
public import StrongCoupling.Analysis.Riesz.Tests
public import StrongCoupling.Analysis.Sobolev

/-!
# The Riesz transform from L² to L⁶ and its adjoint
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace
namespace StrongCoupling.Analysis.Riesz

local instance dualitySix : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩

lemma gradientComponent_test (j : Fin 3) (φ : Test) :
    gradientComponent j (Test.toLp 2 φ) = testDerivative j φ := by
  apply (physicalFourier ℝ³ ℂ).injective
  apply Lp.ext
  filter_upwards [physicalFourier_gradientComponent_ae j (Test.toLp 2 φ),
    physicalFourier_testDerivative_ae j φ] with k hG hD
  rw [hG, hD]
  simp only [gradientSymbol, testGradientFourier, Complex.real_smul,
    Complex.ofReal_inv, mul_assoc]

/-- The all-L² gradient map agrees with the weak gradient on the test domain. -/
lemma gradientOperator_test (φ : Test) :
    gradientOperator (Test.toLp 2 φ) = gradientMap (testSobolev φ) := by
  apply WithLp.ofLp_injective 2
  funext j
  change gradientComponent j (Test.toLp 2 φ) =
    (testSobolev φ).val (firstIndex j)
  rw [testSobolev_first, gradientComponent_test]

/-- Density places the gradient of every original L² vector in the
already verified closed gradient completion. -/
theorem gradientOperator_mem_homogeneous (u : L²₃) :
    gradientOperator u ∈ gradientRange.topologicalClosure := by
  have hc : IsClosed {u : L²₃ |
      gradientOperator u ∈ gradientRange.topologicalClosure} :=
    gradientRange.isClosed_topologicalClosure.preimage gradientOperator.continuous
  refine (Test.denseRange_toLp 2 (by norm_num)).induction_on u hc ?_
  intro φ
  rw [gradientOperator_test]
  exact gradientRange.le_topologicalClosure ⟨testSobolev φ, rfl⟩

/-- The continuous linear gradient map with codomain restricted to the
original homogeneous Sobolev completion. -/
def homogeneousGradient : L²₃ →L[ℂ] HomogeneousSobolevSpace :=
  gradientOperator.codRestrict gradientRange.topologicalClosure
    gradientOperator_mem_homogeneous

@[simp] lemma homogeneousGradient_val (u : L²₃) :
    (homogeneousGradient u).val = gradientOperator u := rfl

lemma homogeneousGradient_norm (u : L²₃) :
    ‖homogeneousGradient u‖ = ‖u‖ := gradientOperator_norm u

/-- The bounded L²→L⁶ Riesz extension, composed with the existing
homogeneous value map. Its weak gradient remains in the original L² product. -/
def sobolevOperator : L²₃ →L[ℂ]
    Lp ℂ 6 (volume : Measure ℝ³) :=
  homogeneousSobolevValue.comp homogeneousGradient

/-- The exact source Sobolev constant is retained for every L² input. -/
theorem sobolevOperator_norm_le (u : L²₃) :
    ‖sobolevOperator u‖ ≤ (4 / Real.sqrt 3) * ‖u‖ := by
  change ‖homogeneousSobolevValue (homogeneousGradient u)‖ ≤ _
  exact (homogeneousSobolevValue_norm_le _).trans_eq
    (congrArg (fun r : ℝ => (4 / Real.sqrt 3) * r) (homogeneousGradient_norm u))

lemma norm_sobolevOperator_le : ‖sobolevOperator‖ ≤ 4 / Real.sqrt 3 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  exact sobolevOperator_norm_le

/-- The extension has the L² weak gradient G, in the ordinary compact-test pairing. -/
theorem sobolevOperator_weak_gradient (u : L²₃)
    (j : Fin 3) (φ : Test) :
    ⟪Test.toLp 2 φ, gradientComponent j u⟫_ℂ =
      -compactDerivativePairingSix j φ (sobolevOperator u) := by
  exact homogeneousSobolev_weak_gradient (homogeneousGradient u) j φ

/-- On the original compact test domain the extension is the already identified
actual singular convolution class. -/
theorem sobolevOperator_test (φ : Test) :
    sobolevOperator (Test.toLp 2 φ) = testLpSix φ := by
  let q : gradientRange := ⟨gradientMap (testSobolev φ),
    ⟨testSobolev φ, rfl⟩⟩
  have hq : homogeneousGradient (Test.toLp 2 φ) =
      homogeneousGradientInclusion q := by
    apply Subtype.ext
    exact gradientOperator_test φ
  change homogeneousSobolevValue (homogeneousGradient (Test.toLp 2 φ)) = _
  calc
    _ = homogeneousSobolevValue (homogeneousGradientInclusion q) := congrArg homogeneousSobolevValue hq
    _ = gradientRangeValue q := homogeneousSobolevValue_inclusion q
    _ = testLpSix φ := gradientRangeValueLinear_apply (testSobolev φ)

lemma sobolevOperator_test_ae (φ : Test) :
    sobolevOperator (Test.toLp 2 φ) =ᵐ[volume] testConvolution φ := by
  rw [sobolevOperator_test]
  exact testLpSix_ae φ

end StrongCoupling.Analysis.Riesz

end

section

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace
namespace StrongCoupling.Analysis.Riesz

private lemma sixFifths_coe : ((6 / 5 : ℝ≥0) : ℝ≥0∞) = (6 / 5 : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0)]
  norm_num
local instance dualitySix2 : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance dualitySixFifths : Fact (1 ≤ (6 / 5 : ℝ≥0∞)) := ⟨by
  rw [← sixFifths_coe]
  exact_mod_cast (show (1 : ℝ≥0) ≤ 6 / 5 by
    exact_mod_cast (show (1 : ℝ) ≤ 6 / 5 by norm_num))⟩
local instance dualityHolder : ENNReal.HolderConjugate (6 / 5) 6 := by
  constructor
  rw [← sixFifths_coe, ← ENNReal.coe_inv (by norm_num : (6 / 5 : ℝ≥0) ≠ 0)]
  have h6 : ((6 : ℝ≥0) : ℝ≥0∞) = 6 := by norm_num
  rw [← h6, ← ENNReal.coe_inv (by norm_num : (6 : ℝ≥0) ≠ 0), ← ENNReal.coe_add]
  norm_num

def dualValue (g : Lp ℂ (6 / 5) (volume : Measure ℝ³)) :
    L²₃ :=
  (InnerProductSpace.toDual ℂ L²₃).symm
    ((conjugatePairing (q := 6) g).comp sobolevOperator)

theorem inner_dualValue (g : Lp ℂ (6 / 5) (volume : Measure ℝ³))
    (f : L²₃) :
    ⟪dualValue g, f⟫_ℂ = ∫ x, star (g x) * sobolevOperator f x := by
  rw [dualValue, InnerProductSpace.toDual_symm_apply]
  exact conjugatePairing_apply g (sobolevOperator f)

theorem dualValue_norm_le
    (g : Lp ℂ (6 / 5) (volume : Measure ℝ³)) :
    ‖dualValue g‖ ≤ (4 / Real.sqrt 3) * ‖g‖ := by
  unfold dualValue
  rw [(InnerProductSpace.toDual ℂ L²₃).symm.norm_map]
  calc
    _ ≤ ‖conjugatePairing (q := 6) g‖ * ‖sobolevOperator‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖g‖ * (4 / Real.sqrt 3) := mul_le_mul (norm_conjugatePairing_le g)
      norm_sobolevOperator_le (norm_nonneg _) (norm_nonneg _)
    _ = _ := mul_comm _ _

def dualLinear : Lp ℂ (6 / 5) (volume : Measure ℝ³) →ₗ[ℂ]
    L²₃ where
  toFun := dualValue
  map_add' g h := by
    apply ext_inner_right ℂ
    intro f
    rw [inner_add_left, inner_dualValue, inner_dualValue, inner_dualValue]
    calc
      _ = ∫ x, star (g x) * sobolevOperator f x +
          star (h x) * sobolevOperator f x := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add g h] with x hx
        simp only [hx, Pi.add_apply, star_add, add_mul]
      _ = _ := integral_add (integrable_conjugatePairing g (sobolevOperator f))
        (integrable_conjugatePairing h (sobolevOperator f))
  map_smul' c g := by
    apply ext_inner_right ℂ
    intro f
    rw [inner_smul_left, inner_dualValue, inner_dualValue]
    calc
      _ = ∫ x, star c * (star (g x) * sobolevOperator f x) := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c g] with x hx
        simp only [hx, Pi.smul_apply, smul_eq_mul, star_mul]
        ring
      _ = _ := integral_const_mul (star c) _

def dualSobolevOperator :
    Lp ℂ (6 / 5) (volume : Measure ℝ³) →L[ℂ] L²₃ :=
  dualLinear.mkContinuous (4 / Real.sqrt 3) dualValue_norm_le

theorem dualSobolevOperator_norm_le
    (g : Lp ℂ (6 / 5) (volume : Measure ℝ³)) :
    ‖dualSobolevOperator g‖ ≤ (4 / Real.sqrt 3) * ‖g‖ := dualValue_norm_le g

theorem dualSobolevOperator_pairing
    (g : Lp ℂ (6 / 5) (volume : Measure ℝ³)) (f : L²₃) :
    ⟪dualSobolevOperator g, f⟫_ℂ = ∫ x, star (g x) * sobolevOperator f x :=
  inner_dualValue g f

end StrongCoupling.Analysis.Riesz

end

section

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace
namespace StrongCoupling.Analysis.Riesz

private lemma sixFifths_coe_RieszTestCompatibility : ((6 / 5 : ℝ≥0) : ℝ≥0∞) = (6 / 5 : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0)]
  norm_num
local instance dualitySix3 : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance dualitySixFifths2 : Fact (1 ≤ (6 / 5 : ℝ≥0∞)) := ⟨by
  rw [← sixFifths_coe_RieszTestCompatibility]
  exact_mod_cast (show (1 : ℝ≥0) ≤ 6 / 5 by
    exact_mod_cast (show (1 : ℝ) ≤ 6 / 5 by norm_num))⟩

/-- The dual extension gives the square-integrable spatial convolution
on every compact test, with no pointwise Fourier assertion for arbitrary L² data. -/
theorem dualSobolevOperator_test (φ : Test) :
    dualSobolevOperator (Test.toLp (6 / 5) φ) =
      testConvolutionLp φ := by
  apply (Test.denseRange_toLp 2 (by norm_num)).eq_of_inner_left ℂ
  intro ψ
  rw [dualSobolevOperator_pairing]
  calc
    _ = ∫ x, star (φ.val x) * testConvolution ψ x := by
      apply integral_congr_ae
      filter_upwards [Test.toLp_ae (6 / 5) φ,
        sobolevOperator_test_ae ψ] with x hφ hψ
      rw [hφ, hψ]
    _ = ⟪Test.toLp 2 φ, testConvolutionLp ψ⟫_ℂ :=
      integral_star_test_mul_testConvolution φ ψ
    _ = _ := inner_testConvolution_symmetric φ ψ

/-- The dual test value has the same continuous ordinary-convolution representative. -/
theorem dualSobolevOperator_test_ae (φ : Test) :
    dualSobolevOperator (Test.toLp (6 / 5) φ) =ᵐ[volume]
      testConvolution φ := by
  rw [dualSobolevOperator_test]
  exact testConvolutionLp_ae φ

/-- Although their target exponents differ, the two initial extensions agree
as measurable functions on every compact test. -/
theorem sobolevOperator_test_agrees_dual (φ : Test) :
    sobolevOperator (Test.toLp 2 φ) =ᵐ[volume]
      dualSobolevOperator (Test.toLp (6 / 5) φ) :=
  (sobolevOperator_test_ae φ).trans (dualSobolevOperator_test_ae φ).symm

end StrongCoupling.Analysis.Riesz

end
