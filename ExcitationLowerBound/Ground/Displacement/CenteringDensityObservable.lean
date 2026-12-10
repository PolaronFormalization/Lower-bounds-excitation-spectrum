import ExcitationLowerBound.Center.Geometry.CollectiveCenterCovariance
import ExcitationLowerBound.Center.Partition.EmpiricalCenterWorkingIncrement
import ExcitationLowerBound.Ground.Displacement.L2TranslationPeriods
import ExcitationLowerBound.Ground.Displacement.PekarOverlapSeparation
import ExcitationLowerBound.Moments.DensityPolynomialLinearity
import StrongCoupling.Analysis.Sobolev.Embedding
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Probability.FiniteCutoffExtraction

/-!
# Centering Density Observable
-/

section

noncomputable section
namespace Spatial.Analysis

/-- The source explicit lambda bound controls the negative local quartic term. -/
theorem pekarCenteringPolynomial_local_lower (lam γ C₂ r x : ℝ)
    (hlam : 0 ≤ lam) (hC₂ : 0 ≤ C₂) (hr : 0 ≤ r) (hx : 0 ≤ x) (hxr : x ≤ r)
    (hcap : lam ≤ 1/(8*(1+γ^2*C₂^2*r^2)))
    (z : Spatial.EuclideanSpace3) (t : ℝ) (hz : x/2 ≤ ‖z‖)
    (ht : |t-pekarFieldFourthMoment| ≤ C₂*x^2) :
    x^2/8 ≤ pekarCenteringPolynomial lam γ z t := by
  let k := γ^2*C₂^2*r^2
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  have hden : 0 < 8*(1+k) := by positivity
  have hl : lam*(8*(1+k)) ≤ 1 := (le_div_iff₀ hden).mp hcap
  have hlk : lam*k ≤ 1/8 := by nlinarith only [hl,hlam]
  have hx2 : x^2 ≤ r^2 := (sq_le_sq₀ hx hr).mpr hxr
  have hs : (t-pekarFieldFourthMoment)^2 ≤ C₂^2*x^4 := by
    have h := (sq_le_sq₀ (abs_nonneg (t-pekarFieldFourthMoment)) (mul_nonneg hC₂ (sq_nonneg x))).mpr ht
    rw [sq_abs] at h
    nlinarith only [h]
  have hbase : lam*γ^2*C₂^2*x^2 ≤ lam*k := by
    calc
      _ ≤ lam*γ^2*C₂^2*r^2 := mul_le_mul_of_nonneg_left hx2 (by positivity)
      _ = lam*k := by dsimp only [k]; ring
  have hneg : lam*γ^2*(t-pekarFieldFourthMoment)^2 ≤ (1/8)*x^2 := by
    calc
      _ ≤ lam*γ^2*(C₂^2*x^4) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = (lam*γ^2*C₂^2*x^2)*x^2 := by ring
      _ ≤ (lam*k)*x^2 := mul_le_mul_of_nonneg_right hbase (sq_nonneg _)
      _ ≤ (1/8)*x^2 := mul_le_mul_of_nonneg_right hlk (sq_nonneg _)
  have hz2 : x^2/4 ≤ ‖z‖^2 := by nlinarith only [hz,hx,norm_nonneg z]
  have hp : 0 ≤ lam*(t-pekarFieldFourthMoment)^4 := by positivity
  unfold pekarCenteringPolynomial
  nlinarith only [hz2,hneg,hp]

/-- The exact exterior source constant is 12 lambda gamma to the fourth. -/
theorem pekarCenteringPolynomial_far_lower (lam γ : ℝ) (hlam : 0 ≤ lam) (hγ : 0 ≤ γ)
    (z : Spatial.EuclideanSpace3) (t : ℝ) (ht : 2*γ ≤ |t-pekarFieldFourthMoment|) :
    12*lam*γ^4 ≤ pekarCenteringPolynomial lam γ z t := by
  have hs2 : 4*γ^2 ≤ (t-pekarFieldFourthMoment)^2 := by
    have h := (sq_le_sq₀ (by positivity : 0 ≤ 2*γ) (abs_nonneg (t-pekarFieldFourthMoment))).mpr ht
    rw [sq_abs] at h
    nlinarith only [h]
  have hd : 3*γ^2 ≤ (t-pekarFieldFourthMoment)^2-γ^2 := by linarith only [hs2]
  have hprod := mul_le_mul hs2 hd (by positivity : 0 ≤ 3*γ^2) (sq_nonneg (t-pekarFieldFourthMoment))
  have hscaled := mul_le_mul_of_nonneg_left hprod hlam
  unfold pekarCenteringPolynomial
  nlinarith only [hscaled,sq_nonneg ‖z‖]

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

/-- Exact explicit source polynomial constants on the entire original Pekar
translation manifold. Gamma is chosen before lambda and every displacement. -/
theorem overlapPolynomialSeparation :
    ∃ γ : ℝ, 0 < γ ∧ ∀ lam : ℝ, 0 < lam →
      lam ≤ 1/(8*(1+γ^2*pekarOverlapGradientConstant^2*pekarOrbitScoreRadius^2)) →
      let c := min (1/8) (12*lam*γ^4)
      0 < c ∧ ∀ q : Spatial.EuclideanSpace3,
        c*min (‖q‖^2) 1 ≤ pekarCenteringPolynomial lam γ (pekarOrbitScore q)
          (pekarTranslatedOverlap (fieldDensityMeasure StrongCoupling.Pekar.centeredField) q) ∧
        ‖StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField-StrongCoupling.Pekar.centeredField‖^2 ≤
          (c⁻¹*max (StrongCoupling.Analysis.Sobolev.gradientNorm pekarChosenFieldH1Input^2) (4*‖StrongCoupling.Pekar.centeredField‖^2))*
          pekarCenteringPolynomial lam γ (pekarOrbitScore q)
            (pekarTranslatedOverlap (fieldDensityMeasure StrongCoupling.Pekar.centeredField) q) := by
  obtain ⟨γ,hγ,hsep⟩ := pekarTranslatedOverlap_reference_separated pekarOrbitScoreRadius pekarOrbitScoreRadius_pos
  refine ⟨γ,hγ,?_⟩
  intro lam hlam hcap
  let c : ℝ := min (1/8) (12*lam*γ^4)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hpoly (q : Spatial.EuclideanSpace3) :
      c*min (‖q‖^2) 1 ≤ pekarCenteringPolynomial lam γ (pekarOrbitScore q)
        (pekarTranslatedOverlap (fieldDensityMeasure StrongCoupling.Pekar.centeredField) q) := by
    let S := pekarTranslatedOverlap (fieldDensityMeasure StrongCoupling.Pekar.centeredField) q
    have hnon : 0 ≤ min (‖q‖^2) 1 := le_min (sq_nonneg _) (by norm_num)
    by_cases hq : ‖q‖ ≤ pekarOrbitScoreRadius
    · have hgap := pekarTranslatedOverlap_reference_quadratic_gap q
      have habs : |S-pekarFieldFourthMoment| ≤ pekarOverlapGradientConstant*‖q‖^2 := by
        rw [abs_of_nonpos (sub_nonpos.mpr (pekarTranslatedOverlap_reference_le q))]
        linarith only [hgap.2]
      have hl := pekarCenteringPolynomial_local_lower lam γ pekarOverlapGradientConstant
        pekarOrbitScoreRadius ‖q‖ hlam.le pekarOverlapGradientConstant_nonneg pekarOrbitScoreRadius_pos.le
        (norm_nonneg q) hq hcap (pekarOrbitScore q) S (pekarOrbitScore_local_lower q hq) habs
      have h1 := mul_le_mul_of_nonneg_right (min_le_left (1/8:ℝ) (12*lam*γ^4)) hnon
      have h2 := mul_le_mul_of_nonneg_left (min_le_left (‖q‖^2) (1:ℝ)) (by norm_num : (0:ℝ) ≤ 1/8)
      change c*min (‖q‖^2) 1 ≤ pekarCenteringPolynomial lam γ (pekarOrbitScore q) S
      linarith only [hl,h1,h2]
    · have hgap := hsep q (le_of_not_ge hq)
      have habs : 2*γ ≤ |S-pekarFieldFourthMoment| := by
        have h := neg_le_abs (S-pekarFieldFourthMoment)
        linarith only [hgap,h]
      have hf := pekarCenteringPolynomial_far_lower lam γ hlam.le hγ.le (pekarOrbitScore q) S habs
      have h1 := mul_le_mul_of_nonneg_left (min_le_right (‖q‖^2) (1:ℝ)) hc.le
      calc
        _ ≤ c := by simpa only [mul_one] using h1
        _ ≤ 12*lam*γ^4 := min_le_right _ _
        _ ≤ _ := hf
  refine ⟨hc,?_⟩
  intro q
  refine ⟨hpoly q,?_⟩
  let K := max (StrongCoupling.Analysis.Sobolev.gradientNorm pekarChosenFieldH1Input^2) (4*‖StrongCoupling.Pekar.centeredField‖^2)
  have hK : 0 ≤ K := (by positivity : (0:ℝ) ≤ 4*‖StrongCoupling.Pekar.centeredField‖^2).trans (le_max_right _ _)
  have hp : min (‖q‖^2) 1 ≤
      pekarCenteringPolynomial lam γ (pekarOrbitScore q)
        (pekarTranslatedOverlap (fieldDensityMeasure StrongCoupling.Pekar.centeredField) q)/c := by
    apply (le_div_iff₀ hc).mpr
    nlinarith only [hpoly q]
  calc
    _ ≤ K*min (‖q‖^2) 1 := pekarChosenField_translation_min_bound q
    _ ≤ K*(pekarCenteringPolynomial lam γ (pekarOrbitScore q)
        (pekarTranslatedOverlap (fieldDensityMeasure StrongCoupling.Pekar.centeredField) q)/c) :=
      mul_le_mul_of_nonneg_left hp hK
    _ = _ := by dsimp only [K]; ring

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

/-- The original source fourth-degree polynomial controls translations on
the Pekar manifold for every sufficiently small positive lambda. This makes
no positivity assertion for arbitrary empirical measures. -/
theorem polynomialCenteringObservable :
    ∃ γ lam₀ : ℝ, 0 < γ ∧ 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ q : Spatial.EuclideanSpace3,
        c*min (‖q‖^2) 1 ≤ pekarCenteringPolynomial lam γ (pekarOrbitScore q)
          (pekarTranslatedOverlap (fieldDensityMeasure StrongCoupling.Pekar.centeredField) q) ∧
        ‖StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField-StrongCoupling.Pekar.centeredField‖^2 ≤
          C*pekarCenteringPolynomial lam γ (pekarOrbitScore q)
            (pekarTranslatedOverlap (fieldDensityMeasure StrongCoupling.Pekar.centeredField) q) := by
  obtain ⟨γ,hγ,hpoly⟩ := overlapPolynomialSeparation
  let lam₀ : ℝ := 1/(8*(1+γ^2*pekarOverlapGradientConstant^2*pekarOrbitScoreRadius^2))
  have hlam₀ : 0 < lam₀ := by dsimp only [lam₀]; positivity
  refine ⟨γ,lam₀,hγ,hlam₀,?_⟩
  intro lam hlam hcap
  obtain ⟨hc,hall⟩ := hpoly lam hlam hcap
  let c : ℝ := min (1/8) (12*lam*γ^4)
  let K := max (StrongCoupling.Analysis.Sobolev.gradientNorm pekarChosenFieldH1Input^2) (4*‖StrongCoupling.Pekar.centeredField‖^2)
  have hK : 0 < K := (mul_pos (by norm_num : (0:ℝ)<4) pekarChosenField_mass_pos).trans_le (le_max_right _ _)
  refine ⟨c,c⁻¹*K,hc,mul_pos (inv_pos.mpr hc) hK,?_⟩
  exact hall

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

def condensationPolynomialGamma : ℝ := polynomialCenteringObservable.choose

def condensationPolynomialLambdaThreshold : ℝ := polynomialCenteringObservable.choose_spec.choose

theorem condensationPolynomialGamma_pos : 0 < condensationPolynomialGamma :=
  polynomialCenteringObservable.choose_spec.choose_spec.1

theorem condensationPolynomialLambdaThreshold_pos : 0 < condensationPolynomialLambdaThreshold :=
  polynomialCenteringObservable.choose_spec.choose_spec.2.1

/-- Orbit coercivity for the same γ and all sufficiently small λ. Here no off-manifold polynomial positivity is asserted. -/
theorem condensationPolynomial_control (lam : ℝ) (hlam : 0 < lam)
    (hcap : lam ≤ condensationPolynomialLambdaThreshold) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ q : Spatial.EuclideanSpace3,
      c * min (‖q‖ ^ 2) 1 ≤ pekarCenteringPolynomial lam condensationPolynomialGamma (pekarOrbitScore q)
        (pekarTranslatedOverlap (fieldDensityMeasure StrongCoupling.Pekar.centeredField) q) ∧
      ‖StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField - StrongCoupling.Pekar.centeredField‖ ^ 2 ≤
        C * pekarCenteringPolynomial lam condensationPolynomialGamma (pekarOrbitScore q)
          (pekarTranslatedOverlap (fieldDensityMeasure StrongCoupling.Pekar.centeredField) q) :=
  polynomialCenteringObservable.choose_spec.choose_spec.2.2 lam hlam hcap

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis
open Spatial.Bosons

/-- Degree-two kernel for the squared three-component score mean. -/
def densityScoreKernel (f : Fin 3 → Spatial.EuclideanSpace3 → ℝ) : Coordinates 2 → ℝ :=
  fun Y => ∑ j : Fin 3, densityPowerKernel 2 (f j) Y

theorem densityScoreKernel_measurable (f : Fin 3 → Spatial.EuclideanSpace3 → ℝ)
    (hf : ∀ j, Measurable (f j)) : Measurable (densityScoreKernel f) := by
  unfold densityScoreKernel densityPowerKernel
  exact Finset.measurable_fun_sum _ (fun j _ => densityProductKernel_measurable _ (fun _ => hf j))

theorem densityScoreKernel_bound (f : Fin 3 → Spatial.EuclideanSpace3 → ℝ)
    (A : ℝ) (hA : 0 ≤ A) (hf : ∀ j y, |f j y| ≤ A) (Y : Coordinates 2) :
    |densityScoreKernel f Y| ≤ 3 * A ^ 2 := by
  calc
    _ ≤ ∑ j : Fin 3, |densityPowerKernel 2 (f j) Y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 3, A ^ 2 := Finset.sum_le_sum
      (fun j _ => densityProductKernel_bound _ A hA (fun _ y => hf j y) Y)
    _ = _ := by simp

theorem densityPolynomialObservable_score (f : Fin 3 → Spatial.EuclideanSpace3 → ℝ)
    (hf : ∀ j, Measurable (f j)) (A : ℝ) (hA : 0 ≤ A) (hb : ∀ j y, |f j y| ≤ A)
    (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] :
    densityPolynomialObservable (densityScoreKernel f) ν =
      ‖(WithLp.toLp 2 (fun j : Fin 3 => ∫ y, f j y ∂ν) : Spatial.EuclideanSpace3)‖ ^ 2 := by
  have he := densityPolynomialObservable_finset_sum (k := 2) Finset.univ
    (fun j : Fin 3 => densityPowerKernel 2 (f j))
    (fun j _ => densityProductKernel_measurable _ (fun _ => hf j))
    (fun _ => A ^ 2) (fun j _ Y => densityProductKernel_bound _ A hA (fun _ y => hb j y) Y) ν
  change densityPolynomialObservable (densityScoreKernel f) ν = _ at he
  rw [he]
  simp_rw [densityPolynomialObservable_power]
  exact (EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (fun j : Fin 3 => ∫ y, f j y ∂ν))).symm

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

def centeringDensityConstant (lam γ : ℝ) : ℝ :=
  lam * (pekarFieldFourthMoment ^ 4 - γ ^ 2 * pekarFieldFourthMoment ^ 2)

def centeringDensityCoefficientOne (lam γ : ℝ) : ℝ :=
  lam * (2 * pekarFieldFourthMoment * γ ^ 2 - 4 * pekarFieldFourthMoment ^ 3)

def centeringDensityCoefficientTwo (lam γ : ℝ) : ℝ :=
  lam * (6 * pekarFieldFourthMoment ^ 2 - γ ^ 2)

def centeringDensityCoefficientThree (lam : ℝ) : ℝ := -4 * lam * pekarFieldFourthMoment

def centeringDensityKernelOne (lam γ : ℝ) (a : Spatial.EuclideanSpace3 → ℝ) : Coordinates 1 → ℝ :=
  fun Y => centeringDensityCoefficientOne lam γ * densityPowerKernel 1 a Y

def centeringDensityKernelTwo (lam γ : ℝ) (f : Fin 3 → Spatial.EuclideanSpace3 → ℝ)
    (a : Spatial.EuclideanSpace3 → ℝ) : Coordinates 2 → ℝ :=
  fun Y => densityScoreKernel f Y + centeringDensityCoefficientTwo lam γ * densityPowerKernel 2 a Y

def centeringDensityKernelThree (lam : ℝ) (a : Spatial.EuclideanSpace3 → ℝ) : Coordinates 3 → ℝ :=
  fun Y => centeringDensityCoefficientThree lam * densityPowerKernel 3 a Y

def centeringDensityKernelFour (lam : ℝ) (a : Spatial.EuclideanSpace3 → ℝ) : Coordinates 4 → ℝ :=
  fun Y => lam * densityPowerKernel 4 a Y

theorem centeringDensityKernelTwo_measurable (lam γ : ℝ)
    (f : Fin 3 → Spatial.EuclideanSpace3 → ℝ) (a : Spatial.EuclideanSpace3 → ℝ)
    (hf : ∀ j, Measurable (f j)) (ha : Measurable a) : Measurable (centeringDensityKernelTwo lam γ f a) :=
  (densityScoreKernel_measurable f hf).add
    (measurable_const.mul (densityProductKernel_measurable _ (fun _ => ha)))

theorem centeringDensityKernelTwo_bound (lam γ : ℝ)
    (f : Fin 3 → Spatial.EuclideanSpace3 → ℝ) (a : Spatial.EuclideanSpace3 → ℝ)
    (F A : ℝ) (hF : 0 ≤ F) (hA : 0 ≤ A) (hf : ∀ j y, |f j y| ≤ F) (ha : ∀ y, |a y| ≤ A)
    (Y : Coordinates 2) :
    |centeringDensityKernelTwo lam γ f a Y| ≤
      3 * F ^ 2 + |centeringDensityCoefficientTwo lam γ| * A ^ 2 := by
  have hb := densityProductKernel_bound (fun _ : Fin 2 => a) A hA (fun _ => ha) Y
  have hp := mul_le_mul_of_nonneg_left hb (abs_nonneg (centeringDensityCoefficientTwo lam γ))
  rw [← abs_mul] at hp
  exact (abs_add_le _ _).trans (add_le_add (densityScoreKernel_bound f F hF hf Y) hp)

/-- The exact fourth-degree source polynomial is a constant plus literal
density kernels of degrees1--4 for every finite measure. Diagonal and vacuum
configurations are retained. No probability normalization is introduced. -/
theorem centeringPolynomial_density_decomposition (lam γ : ℝ)
    (f : Fin 3 → Spatial.EuclideanSpace3 → ℝ) (a : Spatial.EuclideanSpace3 → ℝ)
    (hf : ∀ j, Measurable (f j)) (ha : Measurable a)
    (F A : ℝ) (hF : 0 ≤ F) (hA : 0 ≤ A) (hbF : ∀ j y, |f j y| ≤ F) (hbA : ∀ y, |a y| ≤ A)
    (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] :
    pekarCenteringPolynomial lam γ (WithLp.toLp 2 (fun j : Fin 3 => ∫ y, f j y ∂ν)) (∫ y, a y ∂ν) =
      centeringDensityConstant lam γ +
      densityPolynomialObservable (centeringDensityKernelOne lam γ a) ν +
      densityPolynomialObservable (centeringDensityKernelTwo lam γ f a) ν +
      densityPolynomialObservable (centeringDensityKernelThree lam a) ν +
      densityPolynomialObservable (centeringDensityKernelFour lam a) ν := by
  have hb : ∀ Y : Coordinates 2,
      |centeringDensityCoefficientTwo lam γ * densityPowerKernel 2 a Y| ≤
      |centeringDensityCoefficientTwo lam γ| * A ^ 2 := by
    intro Y
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (densityProductKernel_bound _ A hA (fun _ => hbA) Y) (abs_nonneg _)
  have hadd := densityPolynomialObservable_add (densityScoreKernel f)
    (fun Y => centeringDensityCoefficientTwo lam γ * densityPowerKernel 2 a Y)
    (densityScoreKernel_measurable f hf)
    (measurable_const.mul (densityProductKernel_measurable _ (fun _ => ha)))
    (3 * F ^ 2) (|centeringDensityCoefficientTwo lam γ| * A ^ 2)
    (densityScoreKernel_bound f F hF hbF) hb ν
  unfold centeringDensityKernelOne centeringDensityKernelTwo centeringDensityKernelThree centeringDensityKernelFour
  rw [hadd]
  simp_rw [densityPolynomialObservable_const_mul, densityPolynomialObservable_power,
    densityPolynomialObservable_score f hf F hF hbF ν]
  unfold pekarCenteringPolynomial centeringDensityConstant centeringDensityCoefficientOne
    centeringDensityCoefficientTwo centeringDensityCoefficientThree
  ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

def centeringDensityObservable (lam γ : ℝ) (ν : Measure Spatial.EuclideanSpace3) : ℝ :=
  pekarCenteringPolynomial lam γ (centerScoreMap ν 0) (∫ y, pekarFieldSquareValue y ∂ν)

theorem centerScoreMap_zero_coordinates (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] :
    centerScoreMap ν 0 = WithLp.toLp 2 (fun j : Fin 3 => ∫ y, pekarTranslationScore j y ∂ν) := by
  ext j
  simpa only [sub_zero] using centerScoreMap_apply ν 0 j

theorem exists_centeringDensity_scalar_bounds :
    ∃ S A : ℝ, 0 ≤ S ∧ 0 ≤ A ∧
      (∀ j y, |pekarTranslationScore j y| ≤ S) ∧ (∀ y, |pekarFieldSquareValue y| ≤ A) := by
  obtain ⟨S, hS, hbS⟩ := exists_pekarTranslationScoreVector_bound
  obtain ⟨A, L, hbA, hL⟩ := pekarFieldSquareValue_bounded_lipschitz
  refine ⟨S, A, hS, A.coe_nonneg, ?_, hbA⟩
  intro j y
  have hc := PiLp.norm_apply_le (pekarTranslationScoreVector y) j
  change ‖pekarTranslationScore j y‖ ≤ ‖pekarTranslationScoreVector y‖ at hc
  rw [Real.norm_eq_abs] at hc
  exact hc.trans (hbS y)

/-- The source P4 on its actual calibrated score and actual original field
square is EXACTLY constant plus the four literal density kernels. -/
theorem centeringDensityObservable_decomposition (lam γ : ℝ)
    (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν] :
    centeringDensityObservable lam γ ν = centeringDensityConstant lam γ +
      densityPolynomialObservable (centeringDensityKernelOne lam γ pekarFieldSquareValue) ν +
      densityPolynomialObservable (centeringDensityKernelTwo lam γ pekarTranslationScore pekarFieldSquareValue) ν +
      densityPolynomialObservable (centeringDensityKernelThree lam pekarFieldSquareValue) ν +
      densityPolynomialObservable (centeringDensityKernelFour lam pekarFieldSquareValue) ν := by
  obtain ⟨S, A, hS, hA, hbS, hbA⟩ := exists_centeringDensity_scalar_bounds
  have hm : Measurable pekarFieldSquareValue := by
    exact pekarFieldConvolutionRepresentative_contDiff.continuous.measurable.pow_const 2
  unfold centeringDensityObservable
  rw [centerScoreMap_zero_coordinates]
  exact centeringPolynomial_density_decomposition lam γ pekarTranslationScore pekarFieldSquareValue
    (fun j => (pekarTranslationScore_contDiff j).continuous.measurable) hm S A hS hA hbS hbA ν

/-- The orbit value is the actual translated unnormalized density, with
the source F0(q) and S0(q), not a probability-rescaled substitute. -/
theorem centeringDensityObservable_orbit (lam γ : ℝ) (q : Spatial.EuclideanSpace3) :
    centeringDensityObservable lam γ (fieldDensityMeasure (StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField)) =
      pekarCenteringPolynomial lam γ (pekarOrbitScore q)
        (pekarTranslatedOverlap (fieldDensityMeasure StrongCoupling.Pekar.centeredField) q) := by
  unfold centeringDensityObservable
  rw [fieldDensityMeasure_translation]
  have h := centerScoreMap_translate (fieldDensityMeasure StrongCoupling.Pekar.centeredField) q (-q)
  rw [neg_add_cancel] at h
  rw [h]
  rfl

end Spatial.Analysis

end
end
