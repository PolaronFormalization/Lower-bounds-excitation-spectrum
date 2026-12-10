import ExcitationLowerBound.Ground.Displacement.CenteringDensityObservable
import ExcitationLowerBound.Ground.Displacement.FreeFormRadialNumberGraph
import ExcitationLowerBound.Ground.Displacement.NumberProfileMultiplier
import ExcitationLowerBound.Ground.Displacement.UnshiftedBornMomentTransfer
import ExcitationLowerBound.Ground.Preparation.PhysicalSingularInteractionDecay
import ExcitationLowerBound.Moments.ProbabilityQuadraticBounds
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Basic

/-!
# Centered Condensation First Moment
-/

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- Exact P4 transfer for ONE common translation probability law. The next
native concentration theorem supplies the uniform moment premise from the
original physical energy estimate, before any kernel is chosen. -/
theorem centeringDensityMomentTransfer (lam γ : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (α C δ : ℝ) (N : ℕ) (u : FreeFormDomain), ‖u.val‖ = 1 →
      (cutoff Sector N).compLp u.val = u.val →
      ∀ (μ : Measure Spatial.EuclideanSpace3) [IsProbabilityMeasure μ],
      (∀ (k : ℕ), k+1 ≤ 4 → ∀ (F : Coordinates (k+1) → ℝ) (hF : Measurable F)
        (A : ℝ) (hA : 0 ≤ A) (hb : ∀ z, |F z| ≤ A),
        Integrable (fun q => fieldDensityPolynomial F (StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField)) μ ∧
        |(inner ℂ u.val ((empiricalPolynomialCutoffAction α A (k+1) N F hF hA hb).compLpL 2 volume u.val)).re -
          (∫ q, fieldDensityPolynomial F (StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField) ∂μ)| ≤ C*A*δ) →
      Integrable (fun cfg : JointConfiguration => centeringDensityObservable lam γ
        (scaledEmpiricalConfigurationMeasure α cfg.2)) (jointConfigurationMeasure u.val) ∧
      Integrable (fun q => centeringDensityObservable lam γ
        (fieldDensityMeasure (StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField))) μ ∧
      |(∫ cfg : JointConfiguration, centeringDensityObservable lam γ
          (scaledEmpiricalConfigurationMeasure α cfg.2) ∂jointConfigurationMeasure u.val) -
        (∫ q, centeringDensityObservable lam γ
          (fieldDensityMeasure (StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField)) ∂μ)| ≤ 4*C*B*δ := by
  obtain ⟨B, hB, h1, h2, h3, h4⟩ := exists_centeringDensityKernel_bounds lam γ
  refine ⟨B, hB, ?_⟩
  intro α C δ N u hunit hcut μ _ hpoly
  let : IsProbabilityMeasure (jointConfigurationMeasure u.val) := jointConfigurationMeasure_isProbability u.val hunit
  let F1 := centeringDensityKernelOne lam γ pekarFieldSquareValue
  let E1 := fun cfg : JointConfiguration => densityPolynomialObservable F1 (scaledEmpiricalConfigurationMeasure α cfg.2)
  let O1 := fun q => fieldDensityPolynomial F1 (StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField)
  have p1 := unshiftedBornMomentTransfer α B 1 N F1 h1.1 hB.le h1.2 u.val hcut μ (C*B*δ)
    (hpoly 0 (by norm_num) F1 h1.1 B hB.le h1.2)
  have r1 : |(∫ cfg, E1 cfg ∂jointConfigurationMeasure u.val) - (∫ q, O1 q ∂μ)| ≤ C*B*δ := p1.2.2
  let F2 := centeringDensityKernelTwo lam γ pekarTranslationScore pekarFieldSquareValue
  let E2 := fun cfg : JointConfiguration => densityPolynomialObservable F2 (scaledEmpiricalConfigurationMeasure α cfg.2)
  let O2 := fun q => fieldDensityPolynomial F2 (StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField)
  have p2 := unshiftedBornMomentTransfer α B 2 N F2 h2.1 hB.le h2.2 u.val hcut μ (C*B*δ)
    (hpoly 1 (by norm_num) F2 h2.1 B hB.le h2.2)
  have r2 : |(∫ cfg, E2 cfg ∂jointConfigurationMeasure u.val) - (∫ q, O2 q ∂μ)| ≤ C*B*δ := p2.2.2
  let F3 := centeringDensityKernelThree lam pekarFieldSquareValue
  let E3 := fun cfg : JointConfiguration => densityPolynomialObservable F3 (scaledEmpiricalConfigurationMeasure α cfg.2)
  let O3 := fun q => fieldDensityPolynomial F3 (StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField)
  have p3 := unshiftedBornMomentTransfer α B 3 N F3 h3.1 hB.le h3.2 u.val hcut μ (C*B*δ)
    (hpoly 2 (by norm_num) F3 h3.1 B hB.le h3.2)
  have r3 : |(∫ cfg, E3 cfg ∂jointConfigurationMeasure u.val) - (∫ q, O3 q ∂μ)| ≤ C*B*δ := p3.2.2
  let F4 := centeringDensityKernelFour lam pekarFieldSquareValue
  let E4 := fun cfg : JointConfiguration => densityPolynomialObservable F4 (scaledEmpiricalConfigurationMeasure α cfg.2)
  let O4 := fun q => fieldDensityPolynomial F4 (StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField)
  have p4 := unshiftedBornMomentTransfer α B 4 N F4 h4.1 hB.le h4.2 u.val hcut μ (C*B*δ)
    (hpoly 3 (by norm_num) F4 h4.1 B hB.le h4.2)
  have r4 : |(∫ cfg, E4 cfg ∂jointConfigurationMeasure u.val) - (∫ q, O4 q ∂μ)| ≤ C*B*δ := p4.2.2
  have heP (cfg : JointConfiguration) : centeringDensityObservable lam γ
      (scaledEmpiricalConfigurationMeasure α cfg.2) = centeringDensityConstant lam γ +
      E1 cfg + E2 cfg + E3 cfg + E4 cfg := by
    let : IsFiniteMeasure (scaledEmpiricalConfigurationMeasure α cfg.2) := by
      unfold scaledEmpiricalConfigurationMeasure
      infer_instance
    exact centeringDensityObservable_decomposition lam γ _
  have heQ (q : Spatial.EuclideanSpace3) : centeringDensityObservable lam γ
      (fieldDensityMeasure (StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField)) = centeringDensityConstant lam γ +
      O1 q + O2 q + O3 q + O4 q :=
    centeringDensityObservable_decomposition lam γ _
  have hiP := integrable_const_add_four (jointConfigurationMeasure u.val) (centeringDensityConstant lam γ)
    E1 E2 E3 E4 p1.1 p2.1 p3.1 p4.1
  have hiQ := integrable_const_add_four μ (centeringDensityConstant lam γ) O1 O2 O3 O4 p1.2.1 p2.2.1 p3.2.1 p4.2.1
  refine ⟨hiP.1.congr (Filter.Eventually.of_forall (fun cfg => (heP cfg).symm)),
    hiQ.1.congr (Filter.Eventually.of_forall (fun q => (heQ q).symm)), ?_⟩
  have hp := integral_congr_ae (μ := jointConfigurationMeasure u.val) (Filter.Eventually.of_forall heP)
  have hq := integral_congr_ae (μ := μ) (Filter.Eventually.of_forall heQ)
  rw [hp, hq, hiP.2, hiQ.2]
  exact (centering_four_moment_error _ _ _ _ _ _ _ _ _ _ r1 r2 r3 r4).trans_eq (by ring)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- Actual original energy estimate chooses ONE translation law, then the
literal P4 expectation and displaced-number observable are controlled with
that same law. Constants precede alpha/state/cutoff. -/
theorem centeredPolynomialConcentration {J : Type*} (B₀ : HilbertBasis J ℂ OneBoson)
    (C₀ lam γ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (ha : 1 ≤ α) (ε : ℝ), 0 ≤ ε → ε ≤ 1 →
      ∀ N : ℕ, (N : ℝ) ≤ C₀ * α ^ 2 → ∀ u : FreeFormDomain, ‖u.val‖ = 1 →
      (cutoff Sector N).compLp u.val = u.val →
      (fullSpacePhysicalForm α ha (show freeFormOperator.domain from u)
        (show freeFormOperator.domain from u)).re ≤ StrongCoupling.Pekar.massEnergy 1 + ε →
      ∃ μ : Measure Spatial.EuclideanSpace3, IsProbabilityMeasure μ ∧
        Integrable (fun cfg : JointConfiguration => centeringDensityObservable lam γ
          (scaledEmpiricalConfigurationMeasure α cfg.2)) (jointConfigurationMeasure u.val) ∧
        Integrable (fun q => centeringDensityObservable lam γ
          (fieldDensityMeasure (StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField))) μ ∧
        |(∫ cfg : JointConfiguration, centeringDensityObservable lam γ
            (scaledEmpiricalConfigurationMeasure α cfg.2) ∂jointConfigurationMeasure u.val) -
          (∫ q, centeringDensityObservable lam γ
            (fieldDensityMeasure (StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField)) ∂μ)| ≤
          C * max (Real.sqrt ε) (concentrationRate α) ∧
        ∃ w : (physicalNumberPower (1 / 2)).domain,
          w.val = (fiberWeylUnitary (fun _ => (α : ℂ) • StrongCoupling.Pekar.centeredField) stronglyMeasurable_const).symm u.val ∧
          Integrable (fun q => ‖StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField - StrongCoupling.Pekar.centeredField‖ ^ 2) μ ∧
          |α⁻¹ ^ 2 * ‖physicalNumberPower (1 / 2) w‖ ^ 2 -
            (∫ q, ‖StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField - StrongCoupling.Pekar.centeredField‖ ^ 2 ∂μ)| ≤
            C * max (Real.sqrt ε) (concentrationRate α) := by
  obtain ⟨Ce, hCe, hconc⟩ := simultaneousPekarConcentration_cutoff B₀ 4 (by norm_num) C₀ hC₀ StrongCoupling.Pekar.centeredField
  obtain ⟨B, hB, htransfer⟩ := centeringDensityMomentTransfer lam γ
  let C := 1 + 4 * Ce * B + Ce
  have hC : 0 < C := by dsimp only [C]; positivity
  have h1 : 4 * Ce * B ≤ C := by dsimp only [C]; linarith
  have hterm : 0 ≤ 4 * Ce * B := by positivity
  have h2 : Ce ≤ C := by dsimp only [C]; linarith only [hterm]
  refine ⟨C, hC, ?_⟩
  intro α ha ε hε hε1 N hN u hunit hcut henergy
  obtain ⟨μ, hprob, hpoly, hshift⟩ := hconc α ha ε hε hε1 N hN u hunit hcut henergy
  let := hprob
  have hp := htransfer α Ce (max (Real.sqrt ε) (concentrationRate α)) N u hunit hcut μ hpoly
  have hδ : 0 ≤ max (Real.sqrt ε) (concentrationRate α) :=
    (Real.sqrt_nonneg ε).trans (le_max_left _ _)
  refine ⟨μ, hprob, hp.1, hp.2.1, hp.2.2.trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right h1 hδ
  · obtain ⟨w, hw, hi, hs⟩ := hshift
    refine ⟨w, hw, hi, ?_⟩
    simpa only [inv_pow] using hs.trans (mul_le_mul_of_nonneg_right h2 hδ)

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

theorem concentrationRate_eq_densityObservableRate (α : ℝ) : concentrationRate α = densityObservableRate α := rfl

theorem condensation_inverse_le_rate (α : ℝ) (ha : 1 ≤ α) : α⁻¹ ≤ densityObservableRate α := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le ha (by norm_num)

theorem condensation_energyWindow_rate (D α : ℝ) (hD : 0 ≤ D) (ha : 1 ≤ α) :
    max (Real.sqrt (D * α⁻¹ ^ 2)) (concentrationRate α) ≤
      (Real.sqrt D + 1) * densityObservableRate α := by
  rw [Real.sqrt_mul hD, Real.sqrt_sq (inv_nonneg.mpr (by linarith : 0 ≤ α)),
    concentrationRate_eq_densityObservableRate]
  have hi := mul_le_mul_of_nonneg_left (condensation_inverse_le_rate α ha) (Real.sqrt_nonneg D)
  have hr : 0 ≤ densityObservableRate α := Real.rpow_nonneg (by linarith) _
  have hp := mul_nonneg (Real.sqrt_nonneg D) hr
  apply max_le <;> nlinarith only [hi, hr, hp]

theorem condensation_energyWindow_admissible (D α : ℝ) (hD : 0 ≤ D) (ha : 1 ≤ α) (hDα : D ≤ α) :
    0 ≤ D * α⁻¹ ^ 2 ∧ D * α⁻¹ ^ 2 ≤ 1 := by
  refine ⟨mul_nonneg hD (sq_nonneg _), ?_⟩
  have hsq : D ≤ α ^ 2 := by nlinarith
  calc
    _ ≤ α ^ 2 * α⁻¹ ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ (by linarith : α ≠ 0), one_pow]

/-- Absorb the bounded-coupling interval using only a cutoff first moment. -/
theorem condensation_bounded_alpha_rate (A α : ℝ) (ha : 1 ≤ α) (hαA : α ≤ A) :
    1 ≤ A ^ ((2 : ℝ) / 29) * densityObservableRate α := by
  have hp : 0 < α := by linarith
  have h := Real.rpow_le_rpow hp.le hαA (by norm_num : (0 : ℝ) ≤ 2 / 29)
  have hm := mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hp.le (-(2 : ℝ) / 29))
  have hc : α ^ ((2 : ℝ) / 29) * α ^ (-(2 : ℝ) / 29) = 1 := by
    rw [← Real.rpow_add hp]
    norm_num
  rw [hc] at hm
  exact hm

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- Identify an original inverse-Weyl Nhalf graph output with the original
full form state's native Nhalf action by graph uniqueness. -/
theorem displacedNumberRoot_action (α : ℝ) (Ψ : FreeFormDomain)
    (w : (physicalNumberPower (1 / 2)).domain)
    (hw : w.val = (fiberWeylUnitary (fun _ => (α : ℂ) • StrongCoupling.Pekar.centeredField) stronglyMeasurable_const).symm Ψ.val) :
    physicalNumberPower (1 / 2) (uniformRootInput (pekarDisplacedFormInput α Ψ)) = physicalNumberPower (1 / 2) w :=
  (physicalNumberPower (1 / 2)).mem_graph_snd_inj
    ((physicalNumberPower (1 / 2)).mem_graph (uniformRootInput (pekarDisplacedFormInput α Ψ)))
    ((physicalNumberPower (1 / 2)).mem_graph w) ((pekarDisplacedFormInput_value α Ψ).trans hw.symm)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem condensationLaw_integral_control (lam : ℝ) (hlam : 0 < lam)
    (hcap : lam ≤ condensationPolynomialLambdaThreshold) :
    ∃ T : ℝ, 0 < T ∧ ∀ μ : Measure Spatial.EuclideanSpace3,
      Integrable (fun q => centeringDensityObservable lam condensationPolynomialGamma
        (fieldDensityMeasure (StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField))) μ →
      Integrable (fun q => ‖StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField - StrongCoupling.Pekar.centeredField‖ ^ 2) μ →
      0 ≤ (∫ q, centeringDensityObservable lam condensationPolynomialGamma
        (fieldDensityMeasure (StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField)) ∂μ) ∧
      (∫ q, ‖StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField - StrongCoupling.Pekar.centeredField‖ ^ 2 ∂μ) ≤
        T * (∫ q, centeringDensityObservable lam condensationPolynomialGamma
          (fieldDensityMeasure (StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField)) ∂μ) := by
  obtain ⟨c, T, hc, hT, hcontrol⟩ := condensationPolynomial_control lam hlam hcap
  refine ⟨T, hT, ?_⟩
  intro μ hiP hiD
  have hpos (q : Spatial.EuclideanSpace3) : 0 ≤ centeringDensityObservable lam condensationPolynomialGamma
      (fieldDensityMeasure (StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField)) := by
    rw [centeringDensityObservable_orbit]
    exact (mul_nonneg hc.le (le_min (sq_nonneg _) (by norm_num))).trans (hcontrol q).1
  refine ⟨integral_nonneg hpos, ?_⟩
  have hpoint (q : Spatial.EuclideanSpace3) : ‖StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField - StrongCoupling.Pekar.centeredField‖ ^ 2 ≤
      T * centeringDensityObservable lam condensationPolynomialGamma
        (fieldDensityMeasure (StrongCoupling.Analysis.Sobolev.lpTranslation 2 q StrongCoupling.Pekar.centeredField)) := by
    rw [centeringDensityObservable_orbit]
    exact (hcontrol q).2
  have h := integral_mono hiD (hiP.const_mul T) hpoint
  rw [integral_const_mul] at h
  exact h

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

/-- Scalar bookkeeping after the actual common-law comparisons are proved. -/
theorem condensationFirstMoment_scalar (m p o d a r E D T F : ℝ)
    (hP : p ≤ D * a) (hpoly : |p - o| ≤ E) (hshift : |m - d| ≤ E)
    (hd : d ≤ F * o) (hE : E ≤ T * r) (ha : a ≤ r)
    (hD : 0 ≤ D) (hF : 0 ≤ F) (hr : 0 ≤ r) :
    m ≤ (1 + F * (D + T) + T) * r := by
  have ho : o ≤ D * a + T * r := by linarith only [hP, hpoly, hE, neg_le_abs (p - o)]
  have hm : m ≤ d + T * r := by linarith only [hshift, hE, le_abs_self (m - d)]
  have hs := mul_le_mul_of_nonneg_left ho hF
  have hs' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha hD) hF
  nlinarith only [hm, hd, hs, hs', hr]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- Source first displaced-number moment from the original energy and P4
expectation, for the concentration-admissible coupling range. The global
bounded-coupling extension uses only the independent cutoff bound. -/
theorem centeredCondensation_firstMoment_large {J : Type*} (B₀ : HilbertBasis J ℂ OneBoson)
    (C₀ D lam : ℝ) (hC₀ : 0 < C₀) (hD : 0 < D) (hlam : 0 < lam)
    (hcap : lam ≤ condensationPolynomialLambdaThreshold) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (α : ℝ) (ha : 1 ≤ α), D ≤ α → ∀ Ψ : FreeFormDomain,
      ‖Ψ.val‖ = 1 → (cutoff Sector ⌊C₀ * α ^ 2⌋₊).compLp Ψ.val = Ψ.val →
      (fullSpacePhysicalForm α ha (show freeFormOperator.domain from Ψ)
        (show freeFormOperator.domain from Ψ)).re ≤ StrongCoupling.Pekar.massEnergy 1 + D * α⁻¹ ^ 2 →
      (∫ cfg : JointConfiguration, centeringDensityObservable lam condensationPolynomialGamma
          (scaledEmpiricalConfigurationMeasure α cfg.2) ∂jointConfigurationMeasure Ψ.val) ≤ D * α⁻¹ ^ 2 →
      α⁻¹ ^ 2 * ‖physicalNumberPower (1 / 2) (uniformRootInput (pekarDisplacedFormInput α Ψ))‖ ^ 2 ≤
        C₁ * densityObservableRate α := by
  obtain ⟨Tφ, hTφ, hcontrol⟩ := condensationLaw_integral_control lam hlam hcap
  obtain ⟨Ce, hCe, hconc⟩ := centeredPolynomialConcentration B₀ C₀ lam condensationPolynomialGamma hC₀.le
  let T := Ce * (Real.sqrt D + 1)
  have hT : 0 < T := by dsimp only [T]; positivity
  let C₁ := 1 + Tφ * (D + T) + T
  have hC₁ : 0 < C₁ := by dsimp only [C₁]; positivity
  refine ⟨C₁, hC₁, ?_⟩
  intro α ha hDα Ψ hunit hcut henergy hP4
  have hε := condensation_energyWindow_admissible D α hD.le ha hDα
  obtain ⟨μ, hprob, hiP, hiQ, herr, w, hw, hiDist, hshift⟩ := hconc α ha (D * α⁻¹ ^ 2) hε.1 hε.2
    ⌊C₀ * α ^ 2⌋₊ (Nat.floor_le (mul_nonneg hC₀.le (sq_nonneg α))) Ψ hunit hcut henergy
  let := hprob
  have hr : 0 ≤ densityObservableRate α := Real.rpow_nonneg (by linarith) _
  have hrate : Ce * max (Real.sqrt (D * α⁻¹ ^ 2)) (concentrationRate α) ≤ T * densityObservableRate α :=
    (mul_le_mul_of_nonneg_left (condensation_energyWindow_rate D α hD.le ha) hCe.le).trans_eq (by dsimp only [T]; ring)
  have hDist := (hcontrol μ hiQ hiDist).2
  rw [displacedNumberRoot_action α Ψ w hw]
  exact condensationFirstMoment_scalar _ _ _ _ _ _ _ D T Tφ
    hP4 herr hshift hDist hrate (inv_sq_le_densityObservableRate α ha) hD.le hTφ.le hr

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- Uniform crude first moment on the original cutoff, with no energy or
coarse-ground lower bound. N+1 belongs only to the conjugated output graph. -/
theorem displacedCutoffFirstMoment_bound (C₀ α : ℝ) (hC₀ : 0 < C₀) (ha : 1 ≤ α)
    (b : OneBoson) (Ψ : FreeFormDomain) (hunit : ‖Ψ.val‖ = 1)
    (hcut : (cutoff Sector ⌊C₀ * α ^ 2⌋₊).compLp Ψ.val = Ψ.val) :
    α⁻¹ ^ 2 * ‖physicalNumberPower (1 / 2)
      (uniformRootInput (constantWeylFormInput (-((α : ℂ) • b)) Ψ))‖ ^ 2 ≤
      displacedNumberMomentConstant C₀ b := by
  let f := -((α : ℂ) • b)
  let N := ⌊C₀ * α ^ 2⌋₊
  let w := constantWeylFormInput f Ψ
  let H := amplify volume (cutoffWeylNumberRoot f (N + 1)) Ψ.val
  have hg := (bochnerWeylCutoff_number_graphs volume f N Ψ.val hcut).2
  have hw : amplify volume (weylUnitary f).toContinuousLinearEquiv.toContinuousLinearMap Ψ.val = w.val :=
    constantWeyl_amplify f Ψ.val
  have hn : physicalNumberPower (1 / 2) (uniformRootInput w) = H :=
    (physicalNumberPower (1 / 2)).mem_graph_snd_inj
      ((physicalNumberPower (1 / 2)).mem_graph (uniformRootInput w)) hg hw.symm
  have hb : ‖H‖ ≤ (Real.sqrt (N + 1 : ℕ) + ‖f‖) * ‖Ψ.val‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [amplify_ae volume (cutoffWeylNumberRoot f (N + 1)) Ψ.val] with x hx
    rw [hx]
    exact cutoffWeylNumberRoot_bound f (N + 1) (Ψ.val x)
  rw [hunit, mul_one] at hb
  have hi : 0 ≤ α⁻¹ := inv_nonneg.mpr (by linarith)
  have hc := displacedNumberMomentConstant_bound C₀ α hC₀ ha b N
    (Nat.floor_le (mul_nonneg hC₀.le (sq_nonneg α)))
  change α⁻¹ ^ 2 * ‖physicalNumberPower (1 / 2) (uniformRootInput w)‖ ^ 2 ≤ _
  rw [hn]
  calc
    _ = (α⁻¹ * ‖H‖) ^ 2 := by ring
    _ ≤ (α⁻¹ * (Real.sqrt (N + 1 : ℕ) + ‖f‖)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hi (norm_nonneg H)) (mul_le_mul_of_nonneg_left hb hi) 2
    _ ≤ _ := hc

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- The original centered first-number moment, for every alpha>=1. All
constants/basis choices precede alpha/state. The bounded-alpha interval uses
only the same original input cutoff, not a ground-energy lower bound. -/
theorem centeredCondensation_firstMoment (C₀ D lam : ℝ) (hC₀ : 0 < C₀) (hD : 0 < D)
    (hlam : 0 < lam) (hcap : lam ≤ condensationPolynomialLambdaThreshold) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (α : ℝ) (ha : 1 ≤ α) (Ψ : FreeFormDomain),
      ‖Ψ.val‖ = 1 → (cutoff Sector ⌊C₀ * α ^ 2⌋₊).compLp Ψ.val = Ψ.val →
      (fullSpacePhysicalForm α ha (show freeFormOperator.domain from Ψ)
        (show freeFormOperator.domain from Ψ)).re ≤ StrongCoupling.Pekar.massEnergy 1 + D * α⁻¹ ^ 2 →
      (∫ cfg : JointConfiguration, centeringDensityObservable lam condensationPolynomialGamma
          (scaledEmpiricalConfigurationMeasure α cfg.2) ∂jointConfigurationMeasure Ψ.val) ≤ D * α⁻¹ ^ 2 →
      α⁻¹ ^ 2 * ‖physicalNumberPower (1 / 2) (uniformRootInput (pekarDisplacedFormInput α Ψ))‖ ^ 2 ≤
        C₁ * densityObservableRate α := by
  obtain ⟨ι, B, _⟩ := exists_hilbertBasis ℂ OneBoson
  obtain ⟨Cl, hCl, hlarge⟩ := centeredCondensation_firstMoment_large B C₀ D lam hC₀ hD hlam hcap
  let A := max 1 D
  let Cb := displacedNumberMomentConstant C₀ StrongCoupling.Pekar.centeredField
  have hCb : 0 ≤ Cb := by dsimp only [Cb, displacedNumberMomentConstant]; positivity
  let Cs := Cb * A ^ ((2 : ℝ) / 29)
  let C₁ := 1 + Cl + |Cs|
  have hC₁ : 0 < C₁ := by dsimp only [C₁]; positivity
  have hClC : Cl ≤ C₁ := by dsimp only [C₁]; linarith only [abs_nonneg Cs]
  have hCsC : Cs ≤ C₁ := by dsimp only [C₁]; linarith only [le_abs_self Cs, hCl]
  refine ⟨C₁, hC₁, ?_⟩
  intro α ha Ψ hunit hcut henergy hP4
  have hr : 0 ≤ densityObservableRate α := Real.rpow_nonneg (by linarith) _
  by_cases hDα : D ≤ α
  · exact (hlarge α ha hDα Ψ hunit hcut henergy hP4).trans
      (mul_le_mul_of_nonneg_right hClC hr)
  · have hαA : α ≤ A := (le_of_lt (lt_of_not_ge hDα)).trans (le_max_right _ _)
    have hc := displacedCutoffFirstMoment_bound C₀ α hC₀ ha StrongCoupling.Pekar.centeredField Ψ hunit hcut
    have hs := mul_le_mul_of_nonneg_left (condensation_bounded_alpha_rate A α ha hαA) hCb
    rw [mul_one] at hs
    have hs' : Cb ≤ Cs * densityObservableRate α := hs.trans_eq (by dsimp only [Cs]; ring)
    exact hc.trans (hs'.trans (mul_le_mul_of_nonneg_right hCsC hr))

end Spatial.Analysis

end
end
