import ExcitationLowerBound.Gaussian.Energy.GaussianLiftScoreMajorantNorm
import ExcitationLowerBound.Gaussian.Energy.FiberPolynomialGaussianBound
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Hessian.Covariance

/-!
# Center Response Estimate
-/

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Sharp source density moment, with its literal Fourier/calibration
coefficient and alpha^(-2-1/29) error on the original lifted Born law. -/
theorem centerResponse_sharpDensity {J : Type*} (B : HilbertBasis J ℂ OneBoson) (D₀ : ℝ) :
    ∃ ε A C : ℝ, 0 < ε ∧ ε ≤ centerLiftTubeRadius ∧ 1 ≤ A ∧ 0 < C ∧
      ∀ (α δ : ℝ) (ha : 1 ≤ α), A ≤ α → (hδ : δ ≤ centerLiftTubeRadius) → δ ≤ ε →
      ∀ (u : centerTubeFockSpace α δ) (hu : u.val ∈ (jointMomentumNumber B).domain),
      ‖u.val‖=1 →
      (zeroMomentumPhysicalForm B α ha ⟨u.val,hu⟩ ⟨u.val,hu⟩).re ≤ StrongCoupling.Pekar.massEnergy 1+D₀*α⁻¹^2 →
      |(∫ c, jointConfigurationScoreSquared α c
        ∂jointConfigurationMeasure (centerGaussianLiftAlpha α (lt_of_lt_of_le zero_lt_one ha) δ u))-
        3/(4*StrongCoupling.Pekar.fieldTranslationGramConstant*α^2)| ≤ C*α^(-(2:ℝ)-(1:ℝ)/29) := by
  obtain ⟨ε,A,T,hε,hεtube,hA,hT,htrace⟩ := centerResponse_traceMean B D₀
  obtain ⟨E,hE,hscore⟩ := exists_gaussianLift_score_trace_bound
  let k : ℝ := (2*StrongCoupling.Pekar.fieldTranslationGramConstant)⁻¹/2
  have hk : 0 ≤ k := by
    have hG := StrongCoupling.Pekar.fieldTranslationGramConstant_pos
    dsimp only [k]
    positivity
  refine ⟨ε,A,E+k*T+1,hε,hεtube,hA,by positivity,?_⟩
  intro α δ ha hα hδ hδε u hu hunit henergy
  have hαpos : 0 < α := lt_of_lt_of_le zero_lt_one ha
  let S := ∫ c, jointConfigurationScoreSquared α c
    ∂jointConfigurationMeasure (centerGaussianLiftAlpha α hαpos δ u)
  let R := ∫ c, fiberResponseTrace α c ∂fiberConfigurationMeasure u.val
  let w := centerLiftWidthSquared α/2
  have hw : w = k*α⁻¹^2 := by
    dsimp only [w,k]
    rw [centerLiftWidthSquared_factor]
    ring
  have hcoef : 3/(4*StrongCoupling.Pekar.fieldTranslationGramConstant*α^2) = 3*w := by
    rw [← centerLiftWidthSquared_center_coefficient]
    dsimp only [w]
    ring
  have hs : |S-w*R| ≤ E*α⁻¹^3 := hscore α δ ha hδ u hunit
  have ht : |R-3| ≤ T*α^(-(1:ℝ)/29) := htrace α δ ha hα hδ hδε u hu hunit henergy
  have hwpos : 0 ≤ w := by rw [hw]; positivity
  have hsecond : |w*(R-3)| ≤ k*α⁻¹^2*(T*α^(-(1:ℝ)/29)) := by
    rw [abs_mul,abs_of_nonneg hwpos]
    exact (mul_le_mul_of_nonneg_left ht hwpos).trans_eq (by rw [hw])
  have hinv : α⁻¹ ≤ α^(-(1:ℝ)/29) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
  have hthird : E*α⁻¹^3 ≤ E*(α⁻¹^2*α^(-(1:ℝ)/29)) := by
    have h := mul_le_mul_of_nonneg_left hinv (mul_nonneg hE.le (sq_nonneg α⁻¹))
    nlinarith only [h]
  have hp : α⁻¹^2*α^(-(1:ℝ)/29) = α^(-(2:ℝ)-(1:ℝ)/29) := by
    have hsq : α⁻¹^2=α^(-(2:ℝ)) := by rw [Real.rpow_neg_eq_inv_rpow,Real.rpow_two,inv_pow]
    rw [hsq,← Real.rpow_add hαpos]
    congr 1
    ring
  have htri : |S-3*w| ≤ |S-w*R|+|w*(R-3)| := by
    have he : S-3*w=(S-w*R)+w*(R-3) := by ring
    rw [he]
    exact abs_add_le _ _
  rw [hcoef]
  change |S-3*w| ≤ (E+k*T+1)*α^(-(2:ℝ)-(1:ℝ)/29)
  have hr : 0 ≤ α⁻¹^2*α^(-(1:ℝ)/29) := mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hαpos.le _)
  rw [← hp]
  nlinarith only [htri,hs,hsecond,hthird,hr]

end Spatial.Analysis

end
end
