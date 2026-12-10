import ExcitationLowerBound.Ground.Comparison.ElectronGroundProjectionNaturality
import ExcitationLowerBound.Ground.Comparison.FiberGroundLowerBound
import ExcitationLowerBound.Ground.Displacement.InverseFourthSpatialTail
import ExcitationLowerBound.Ground.Displacement.NumberProfileMultiplier
import ExcitationLowerBound.Ground.Displacement.PekarTranslationDensityMoment
import ExcitationLowerBound.Ground.Displacement.PhysicalNumberProfileGraphs
import ExcitationLowerBound.Ground.Preparation.ApproximateGroundStatePreparation
import ExcitationLowerBound.Ground.Preparation.PhysicalSingularInteractionDecay
import ExcitationLowerBound.Ground.Quadrature.RelativeBottomCutoffEnergy
import ExcitationLowerBound.Tube.Partition.ConfigurationFiberNumberInputs
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Analysis.Spectral.DiagonalTrace
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Hessian.SquareRoot
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Occupation.OccupationBasis

/-!
# Fluctuation Number Cutoff
-/

section

noncomputable section
open scoped NNReal
namespace Spatial.Analysis
open Spatial.Bosons

/-- The proved original coarse lower bound transports through the actual
constant Weyl unitary, on the whole original form domain. -/
theorem constantWeylPhysicalEnergy_coarse_lower_bound :
    ∃ Cb : ℝ, 0 < Cb ∧ ∀ (α : ℝ) (ha : 1 ≤ α) (v : FreeFormDomain),
      (StrongCoupling.Pekar.massEnergy 1-Cb*α⁻¹^2)*‖v.val‖^2 ≤
        constantWeylPhysicalEnergy α ha ((α:ℂ) • StrongCoupling.Pekar.centeredField) v := by
  obtain ⟨Cb,hCb,hground⟩ := fullSpacePhysicalForm_coarse_lower_bound
  refine ⟨Cb,hCb,?_⟩
  intro α ha v
  have h := hground α ha (constantWeylFormInput ((α:ℂ) • StrongCoupling.Pekar.centeredField) v)
  rw [constantWeylFormInput_norm] at h
  exact h

private lemma sharp_retained_error (g Ci C1 α θ ρ β q b : ℝ)
    (hg : 0 ≤ g) (hCi : 0 ≤ Ci) (hC1 : 0 ≤ C1) (hα : 0 < α) (hθ : 0 < θ) (hρ : 0 ≤ ρ)
    (hβ0 : 0 ≤ β) (hβhalf : β ≤ 1/2) (hβ : β ≤ C1*ρ/θ)
    (hq : q-b ≤ g*α⁻¹^2) :
    ((q-b)*β+Ci/(θ*α^2)^2)/(1-β) ≤
      2*(g*C1*(α⁻¹^2*ρ/θ)+Ci*(α⁻¹^4/θ^2)) := by
  have hfirst := (mul_le_mul_of_nonneg_right hq hβ0).trans
    (mul_le_mul_of_nonneg_left hβ (mul_nonneg hg (sq_nonneg α⁻¹)))
  have hscale : Ci/(θ*α^2)^2=Ci*(α⁻¹^4/θ^2) := by
    field_simp [hα.ne',hθ.ne']

  let T := g*C1*(α⁻¹^2*ρ/θ)+Ci*(α⁻¹^4/θ^2)
  have hnum : (q-b)*β+Ci/(θ*α^2)^2 ≤ T := by
    calc
      _ ≤ g*α⁻¹^2*(C1*ρ/θ)+Ci/(θ*α^2)^2 := add_le_add hfirst le_rfl
      _ = T := by dsimp only [T]; rw [hscale]; ring
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hd : 0 < 1-β := by linarith only [hβhalf]
  apply (div_le_iff₀ hd).mpr
  have hm := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ 1-β by linarith only [hβhalf])
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hT)
  exact hnum.trans (by nlinarith only [hm])

private lemma inverseSquare_mul_density_rate (α : ℝ) (hα : 0 < α) :
    α⁻¹^2*α^(-(2:ℝ)/29)=α^(-(2:ℝ)-2/29) := by
  have he : α⁻¹^2=α^(-(2:ℝ)) := by
    simp only [Real.rpow_neg_eq_inv_rpow,Real.rpow_two,inv_pow]
  rw [he,← Real.rpow_add hα]
  congr 1
  ring

/-- source SharpCutoffEnergy, AFTER the proved coarse lower bound. Its
original number/kinetic IMS hypotheses and actual beta bound imply the exact
two source error rates, with C fixed BEFORE alpha/theta/states. -/
theorem sharpCutoffEnergy
    (χ η : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1) (hη : ∀ t, |η t| ≤ 1)
    (hpart : ∀ t, χ t^2+η t^2=1) (Lχ Lη : ℝ≥0)
    (hLχ : LipschitzWith Lχ χ) (hLη : LipschitzWith Lη η)
    (hzero : ∀ t : ℝ, t ≤ 1/2 → η t=0)
    (B D0 C1 : ℝ) (hB : 0 < B) (hD0 : 0 ≤ D0) (hC1 : 0 ≤ C1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α θ : ℝ) (ha : 1 ≤ α), 1 ≤ θ*α^2 →
      ∀ w : FreeFormDomain, ‖w.val‖=1 →
      ‖freeMomentumModulus ⟨w.val,freeForm_momentum_mem
        (show freeFormOperator.domain from w)⟩‖+‖w.val‖ ≤ B →
      ‖freeFormNumberMap w‖ ≤ B*α →
      constantWeylPhysicalEnergy α ha ((α:ℂ) • StrongCoupling.Pekar.centeredField) w ≤ StrongCoupling.Pekar.massEnergy 1+D0*α⁻¹^2 →
      let X := numberProfileFormInput χ hχ (θ*α^2) w
      let Y := numberProfileFormInput η hη (θ*α^2) w
      let β := ‖Y.val‖^2
      β ≤ C1*α^(-(2:ℝ)/29)/θ → C1*α^(-(2:ℝ)/29)/θ ≤ 1/2 →
      constantWeylPhysicalEnergy α ha ((α:ℂ) • StrongCoupling.Pekar.centeredField) X/(1-β)-
        constantWeylPhysicalEnergy α ha ((α:ℂ) • StrongCoupling.Pekar.centeredField) w ≤
      C*(α^(-(2:ℝ)-2/29)/θ+α⁻¹^4/θ^2) := by
  obtain ⟨Cb,hCb,hground⟩ := constantWeylPhysicalEnergy_coarse_lower_bound
  obtain ⟨Ci,hCi,hrelative⟩ := relativeBottomCutoffEnergy χ η hχ hη hpart Lχ Lη hLχ hLη hzero B hB
  let g := D0+Cb
  have hg : 0 ≤ g := add_nonneg hD0 hCb.le
  let C := 2*(g*C1+Ci)+1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro α θ ha hM w hw hkin hnumber henergy
  dsimp only
  intro hβ hβhalf
  have hp : 0 < α := lt_of_lt_of_le zero_lt_one ha
  have hθ : 0 < θ := by
    by_contra! hnon
    have hm := mul_nonpos_of_nonpos_of_nonneg hnon (sq_nonneg α)
    linarith only [hM,hm]
  let β := ‖(numberProfileFormInput η hη (θ*α^2) w).val‖^2
  have hβle : β ≤ 1/2 := hβ.trans hβhalf
  have hβlt : β < 1 := by linarith only [hβle]
  let b := StrongCoupling.Pekar.massEnergy 1-Cb*α⁻¹^2
  have hbottom := hground α ha
  have hrel := hrelative α ha (θ*α^2) hM w hw hkin hnumber b hbottom hβlt
  have hcap : constantWeylPhysicalEnergy α ha ((α:ℂ) • StrongCoupling.Pekar.centeredField) w-b ≤ g*α⁻¹^2 := by
    dsimp only [b,g]
    nlinarith only [henergy]
  have herr := sharp_retained_error g Ci C1 α θ (α^(-(2:ℝ)/29)) β
    (constantWeylPhysicalEnergy α ha ((α:ℂ) • StrongCoupling.Pekar.centeredField) w) b
    hg hCi.le hC1 hp hθ (Real.rpow_nonneg hp.le _) (sq_nonneg _) hβle hβ hcap
  rw [inverseSquare_mul_density_rate α hp] at herr
  have hcoeff : 2*(g*C1*(α^(-(2:ℝ)-2/29)/θ)+Ci*(α⁻¹^4/θ^2)) ≤
      C*(α^(-(2:ℝ)-2/29)/θ+α⁻¹^4/θ^2) := by
    have hfirst : 0 ≤ α^(-(2:ℝ)-2/29)/θ := div_nonneg (Real.rpow_nonneg hp.le _) hθ.le
    have hsecond : 0 ≤ α⁻¹^4/θ^2 := by positivity
    have h1 : 0 ≤ (2*Ci+1)*(α^(-(2:ℝ)-2/29)/θ) := mul_nonneg (by positivity) hfirst
    have h2 : 0 ≤ (2*g*C1+1)*(α⁻¹^4/θ^2) := mul_nonneg (by positivity) hsecond
    dsimp only [C]
    nlinarith only [h1,h2]
  exact hrel.trans (herr.trans hcoeff)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- Original condensation hypotheses give all actual graph and excitation
inputs for the fluctuation cutoff, on arbitrary original states. The strong
number witness is CONSTRUCTED by the retained condensation theorem. -/
theorem centeredCondensation_cutoff_inputs (C0 D lam : ℝ) (hC0 : 0 < C0) (hD : 0 < D)
    (hlam : 0 < lam) (hcap : lam ≤ condensationPolynomialLambdaThreshold) :
    ∃ B : ℝ, 0 < B ∧ ∀ (α : ℝ) (ha : 1 ≤ α) (Ψ : FreeFormDomain),
      ‖Ψ.val‖=1 → (cutoff Sector ⌊C0*α^2⌋₊).compLp Ψ.val=Ψ.val →
      (fullSpacePhysicalForm α ha (show freeFormOperator.domain from Ψ)
        (show freeFormOperator.domain from Ψ)).re ≤ StrongCoupling.Pekar.massEnergy 1+D*α⁻¹^2 →
      (∫ c : JointConfiguration, centeringDensityObservable lam condensationPolynomialGamma
        (scaledEmpiricalConfigurationMeasure α c.2) ∂jointConfigurationMeasure Ψ.val) ≤ D*α⁻¹^2 →
      let w := pekarDisplacedFormInput α Ψ
      ∃ U : physicalNumberOperator.domain, U.val=w.val ∧ ‖w.val‖=1 ∧
        ‖freeMomentumModulus ⟨w.val,freeForm_momentum_mem
          (show freeFormOperator.domain from w)⟩‖+‖w.val‖ ≤ B ∧
        ‖freeFormNumberMap w‖ ≤ B*α ∧
        α⁻¹^2*‖physicalNumberPower (1/2) (uniformRootInput w)‖^2 ≤ B*densityObservableRate α ∧
        ‖physicalElectronExcitationProjection (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) w.val‖ ≤
          B*α^(-(1:ℝ)/58) := by
  obtain ⟨C,hC,hcond⟩ := centeredCondensation C0 D lam hC0 hD hlam hcap
  obtain ⟨K,hK,hbudget⟩ := fullSpacePhysical_energy_budget D
  let B := K+C+Real.sqrt (C+1)+Real.sqrt K+3
  have hB : 0 < B := by dsimp only [B]; positivity
  have hCB : C ≤ B := by dsimp only [B]; linarith [Real.sqrt_nonneg (C+1),Real.sqrt_nonneg K]
  have hRN : Real.sqrt (C+1) ≤ B := by dsimp only [B]; linarith [Real.sqrt_nonneg K]
  have hkinB : Real.sqrt K+1 ≤ B := by dsimp only [B]; linarith [Real.sqrt_nonneg (C+1)]
  refine ⟨B,hB,?_⟩
  intro α ha Ψ hΨ hcut henergy hP
  dsimp only
  have hp : 0 < α := lt_of_lt_of_le zero_lt_one ha
  have hquantum := (hcond (occupationFockHilbertBasis StrongCoupling.Pekar.hessianComplexBasis) α ha Ψ hΨ hcut henergy hP).1
  obtain ⟨G,hG,hgrad,hA,hQ,U0,hU0,hN0⟩ := hquantum.2.1
  obtain ⟨U,hU,hpair,hrel,hsecond,hscaled⟩ := hquantum.2.2
  let w := pekarDisplacedFormInput α Ψ
  have hUw : U.val=w.val := hU
  have hwnorm : ‖w.val‖=1 := (pekarDisplacedFormInput_norm α Ψ).trans hΨ
  have hUnorm : ‖U.val‖=1 := (congrArg norm hUw).trans hwnorm
  have hmeanU : α⁻¹^2*‖physicalNumberPower (1/2) (fiberPhysicalNumberRootInput U)‖^2 ≤
      C*densityObservableRate α := by
    rw [densityObservable_numberRoot_value w U hUw]
    exact hquantum.1
  have hRNbound := physicalStrongNumberHalfFamily_le_of_condensation C α hC.le ha U hUnorm hmeanU
  have hfree : ‖freeFormNumberMap w‖ ≤ B*α := by
    rw [← physicalStrongNumberHalfFamily_norm_eq_freeFormNumberMap w U hUw]
    exact hRNbound.trans (mul_le_mul_of_nonneg_right hRN hp.le)
  have hi2 : α⁻¹^2 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hp.le) (inv_le_one_of_one_le₀ ha)
  have hEcap : (fullSpacePhysicalForm α ha (show freeFormOperator.domain from Ψ)
      (show freeFormOperator.domain from Ψ)).re ≤ StrongCoupling.Pekar.massEnergy 1+D := by
    have hscale := mul_le_mul_of_nonneg_left hi2 hD.le
    nlinarith only [henergy,hscale]
  have hb := hbudget α ha Ψ hΨ hEcap
  have hmomentum : ‖freeMomentumModulus ⟨Ψ.val,freeForm_momentum_mem
      (show freeFormOperator.domain from Ψ)⟩‖ ≤ Real.sqrt K := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg K)).mp
    rw [Real.sq_sqrt hK.le]
    nlinarith only [hb,mul_nonneg (sq_nonneg α⁻¹)
      (sq_nonneg ‖physicalNumberPower (1/2) (uniformRootInput Ψ)‖)]
  have hkin : ‖freeMomentumModulus ⟨w.val,freeForm_momentum_mem
      (show freeFormOperator.domain from w)⟩‖+‖w.val‖ ≤ B := by
    have he := congrArg₂ (fun x y : ℝ => x+y)
      (pekarDisplacedFormInput_momentum_norm α Ψ) hwnorm
    exact he.le.trans ((add_le_add hmomentum le_rfl).trans hkinB)
  have hmean := hquantum.1.trans (mul_le_mul_of_nonneg_right hCB (Real.rpow_nonneg hp.le _))
  have hQbound := hQ.trans (mul_le_mul_of_nonneg_right hCB (Real.rpow_nonneg hp.le _))
  exact ⟨U,hUw,hwnorm,hkin,hfree,hmean,hQbound⟩

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- source actual mass loss of chi(alpha^-2 N/theta), for every admissible
theta. The original number mean gives exactly 2B alpha^-2/29/theta. -/
theorem fluctuationCutoff_mass (χ η : ℝ → ℝ)
    (hχ : ∀ t, |χ t| ≤ 1) (hη : ∀ t, |η t| ≤ 1)
    (hpart : ∀ t, χ t^2+η t^2=1) (hzero : ∀ t : ℝ, t ≤ 1/2 → η t=0)
    (B α θ : ℝ) (ha : 1 ≤ α) (hθlo : α⁻¹^2 ≤ θ)
    (w : FreeFormDomain) (hw : ‖w.val‖=1)
    (hmean : α⁻¹^2*‖physicalNumberPower (1/2) (uniformRootInput w)‖^2 ≤ B*densityObservableRate α) :
    0 ≤ 1-‖(numberProfileFormInput χ hχ (θ*α^2) w).val‖^2 ∧
    1-‖(numberProfileFormInput χ hχ (θ*α^2) w).val‖^2 ≤ 2*B*α^(-(2:ℝ)/29)/θ := by
  have hp : 0 < α := lt_of_lt_of_le zero_lt_one ha
  have hθ : 0 < θ := (sq_pos_of_pos (inv_pos.mpr hp)).trans_le hθlo
  have hM := mul_le_mul_of_nonneg_right hθlo (sq_nonneg α)
  have hi : α⁻¹^2*α^2=1 := by field_simp [hp.ne']
  rw [hi] at hM
  have hmass := numberProfile_retained_mass χ η hχ hη hpart (θ*α^2) hM hzero w hw
  let X := numberProfileFormInput χ hχ (θ*α^2) w
  let Y := numberProfileFormInput η hη (θ*α^2) w
  have hpart' : ‖Y.val‖^2=1-‖X.val‖^2 := hmass.1
  have hY : ‖Y.val‖^2 ≤ 2*B*α^(-(2:ℝ)/29)/θ := by
    calc
      _ ≤ (2/(θ*α^2))*‖physicalNumberPower (1/2) (uniformRootInput w)‖^2 := hmass.2
      _ = (2/θ)*(α⁻¹^2*‖physicalNumberPower (1/2) (uniformRootInput w)‖^2) := by
        field_simp [hp.ne',hθ.ne']
      _ ≤ (2/θ)*(B*densityObservableRate α) :=
        mul_le_mul_of_nonneg_left hmean (by positivity)
      _ = _ := by unfold densityObservableRate; ring
  refine ⟨?_,hpart'.symm.le.trans hY⟩
  rw [← hpart']
  exact sq_nonneg _

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- The original electron Q commutes with the actual number profile, whose
ambient contraction therefore preserves the source excitation-norm bound. -/
theorem numberProfileFormInput_excitation_norm_le (χ : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1)
    (M : ℝ) (w : FreeFormDomain) :
    ‖physicalElectronExcitationProjection (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
      (numberProfileFormInput χ hχ M w).val‖ ≤
    ‖physicalElectronExcitationProjection (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) w.val‖ := by
  let T := numberProfileMultiplier χ hχ M
  have he := physicalElectronExcitationProjection_naturality
    (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) T w.val
  have hnorm : ‖amplify (volume : Measure Spatial.EuclideanSpace3) T‖ ≤ 1 := (amplify_norm_le (volume : Measure Spatial.EuclideanSpace3) T).trans (numberProfileMultiplier_norm χ hχ M)
  have h := (amplify (volume : Measure Spatial.EuclideanSpace3) T).le_opNorm
    (physicalElectronExcitationProjection (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) w.val)
  have hc := h.trans ((mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)).trans_eq (one_mul _))
  exact (congrArg norm he).le.trans hc

/-- Source relative Q-mass after retaining at least half the original mass. -/
theorem numberProfileFormInput_excitation_relative (χ : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1)
    (M α C : ℝ) (ha : 1 ≤ α) (hC : 0 ≤ C) (w : FreeFormDomain)
    (hQ : ‖physicalElectronExcitationProjection (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) w.val‖ ≤
      C*α^(-(1:ℝ)/58))
    (hmass : (1/2:ℝ) ≤ ‖(numberProfileFormInput χ hχ M w).val‖^2) :
    ‖physicalElectronExcitationProjection (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
      (numberProfileFormInput χ hχ M w).val‖^2 ≤
      (2*C^2)*α^(-(1:ℝ)/29)*‖(numberProfileFormInput χ hχ M w).val‖^2 := by
  have hp : 0 < α := lt_of_lt_of_le zero_lt_one ha
  have hn := (numberProfileFormInput_excitation_norm_le χ hχ M w).trans hQ
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hr : (α^(-(1:ℝ)/58))^2=α^(-(1:ℝ)/29) := by
    rw [← Real.rpow_mul_natCast hp.le]
    congr 1
    norm_num
  rw [mul_pow,hr] at hsq
  have hm := mul_le_mul_of_nonneg_left hmass
    (show 0 ≤ (2*C^2)*α^(-(1:ℝ)/29) by positivity)
  nlinarith only [hsq,hm]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- The condensation hypotheses imply
mass, support, sharp normalized energy, and relative Q-mass for the same
actual smooth cutoff chi(alpha^-2 N/theta) W_alpha^*Psi. -/
theorem fluctuationNumberCutoff (C0 D lam : ℝ) (hC0 : 0 < C0) (hD : 0 < D)
    (hlam : 0 < lam) (hcap : lam ≤ condensationPolynomialLambdaThreshold) :
    ∃ C ε0 : ℝ, 0 < C ∧ 0 < ε0 ∧ ∀ (α θ : ℝ) (ha : 1 ≤ α) (Ψ : FreeFormDomain),
      ‖Ψ.val‖=1 → (cutoff Sector ⌊C0*α^2⌋₊).compLp Ψ.val=Ψ.val →
      (fullSpacePhysicalForm α ha (show freeFormOperator.domain from Ψ)
        (show freeFormOperator.domain from Ψ)).re ≤ StrongCoupling.Pekar.massEnergy 1+D*α⁻¹^2 →
      (∫ c : JointConfiguration, centeringDensityObservable lam condensationPolynomialGamma
        (scaledEmpiricalConfigurationMeasure α c.2) ∂jointConfigurationMeasure Ψ.val) ≤ D*α⁻¹^2 →
      α⁻¹^2 ≤ θ → θ ≤ 1 → α^(-(2:ℝ)/29)/θ ≤ ε0 →
      let w := pekarDisplacedFormInput α Ψ
      let X := numberProfileFormInput smoothNumberPartitionFirst smoothNumberPartitionFirst_abs_le (θ*α^2) w
      0 ≤ 1-‖X.val‖^2 ∧ 1-‖X.val‖^2 ≤ C*(α^(-(2:ℝ)/29)/θ) ∧
      C*(α^(-(2:ℝ)/29)/θ) < 1/2 ∧
      (cutoff Sector ⌊θ*α^2⌋₊).compLp X.val=X.val ∧
      constantWeylPhysicalEnergy α ha ((α:ℂ) • StrongCoupling.Pekar.centeredField) X/‖X.val‖^2 ≤
        (fullSpacePhysicalForm α ha (show freeFormOperator.domain from Ψ)
          (show freeFormOperator.domain from Ψ)).re+
        C*(α^(-(2:ℝ)-2/29)/θ+α⁻¹^4/θ^2) ∧
      ‖physicalElectronExcitationProjection (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) X.val‖^2 ≤
        C*α^(-(1:ℝ)/29)*‖X.val‖^2 := by
  obtain ⟨B,hB,hinputs⟩ := centeredCondensation_cutoff_inputs C0 D lam hC0 hD hlam hcap
  obtain ⟨Lχ,Lη,hLχ,hLη⟩ := exists_smoothNumberPartition_lipschitz
  let χ := smoothNumberPartitionFirst
  let η := smoothNumberPartitionSecond
  let hχ := smoothNumberPartitionFirst_abs_le
  let hη := smoothNumberPartitionSecond_abs_le
  have hηzero : ∀ t : ℝ, t ≤ 1/2 → η t=0 := fun t ht => (smoothNumberPartition_below t ht).2
  obtain ⟨Cs,hCs,hsharp⟩ := sharpCutoffEnergy χ η hχ hη smoothNumberPartition_identity
    Lχ Lη hLχ hLη hηzero B D (2*B) hB hD.le (by linarith only [hB])
  let C := 2*B+Cs+2*B^2+1
  have hC : 0 < C := by dsimp only [C]; positivity
  have hC1C : 2*B ≤ C := by dsimp only [C]; nlinarith only [hCs,sq_nonneg B]
  have hCsC : Cs ≤ C := by dsimp only [C]; nlinarith only [hB,sq_nonneg B]
  have hQC : 2*B^2 ≤ C := by dsimp only [C]; linarith only [hB,hCs]
  let ε0 := (4*C)⁻¹
  have hε : 0 < ε0 := by dsimp only [ε0]; positivity
  refine ⟨C,ε0,hC,hε,?_⟩
  intro α θ ha Ψ hΨ hcut henergy hP hθlo hθhi hsmall
  dsimp only
  have hp : 0 < α := lt_of_lt_of_le zero_lt_one ha
  have hθ : 0 < θ := (sq_pos_of_pos (inv_pos.mpr hp)).trans_le hθlo
  have hM := mul_le_mul_of_nonneg_right hθlo (sq_nonneg α)
  have hi : α⁻¹^2*α^2=1 := by field_simp [hp.ne']
  rw [hi] at hM
  have hMp : 0 < θ*α^2 := lt_of_lt_of_le zero_lt_one hM
  obtain ⟨U,hUw,hwnorm,hkin,hfree,hmean,hQ⟩ := hinputs α ha Ψ hΨ hcut henergy hP
  let w := pekarDisplacedFormInput α Ψ
  let X := numberProfileFormInput χ hχ (θ*α^2) w
  let Y := numberProfileFormInput η hη (θ*α^2) w
  have hratio : 0 ≤ α^(-(2:ℝ)/29)/θ := div_nonneg (Real.rpow_nonneg hp.le _) hθ.le
  have hsmallC : C*(α^(-(2:ℝ)/29)/θ) ≤ 1/4 := by
    have h := mul_le_mul_of_nonneg_left hsmall hC.le
    exact h.trans_eq (by dsimp only [ε0]; field_simp [hC.ne'])
  have hC1ratio : (2*B)*α^(-(2:ℝ)/29)/θ ≤ C*(α^(-(2:ℝ)/29)/θ) := by
    have h := mul_le_mul_of_nonneg_right hC1C hratio
    simpa only [mul_div_assoc] using h
  have hmass := fluctuationCutoff_mass χ η hχ hη smoothNumberPartition_identity hηzero
    B α θ ha hθlo w hwnorm hmean
  have hmassC : 1-‖X.val‖^2 ≤ C*(α^(-(2:ℝ)/29)/θ) := hmass.2.trans hC1ratio
  have hmassStrict : C*(α^(-(2:ℝ)/29)/θ) < 1/2 := by linarith only [hsmallC]
  have hretained : (1/2:ℝ) ≤ ‖X.val‖^2 := by linarith only [hmassC,hmassStrict]
  have hpart : ‖Y.val‖^2=1-‖X.val‖^2 :=
    (numberProfile_retained_mass χ η hχ hη smoothNumberPartition_identity (θ*α^2) hM hηzero w hwnorm).1
  have hβ : ‖Y.val‖^2 ≤ (2*B)*α^(-(2:ℝ)/29)/θ := hpart.le.trans hmass.2
  have hβbudget : (2*B)*α^(-(2:ℝ)/29)/θ ≤ 1/2 :=
    (hC1ratio.trans hsmallC).trans (by norm_num : (1/4:ℝ) ≤ 1/2)
  have hshift : constantWeylPhysicalEnergy α ha ((α:ℂ) • StrongCoupling.Pekar.centeredField) w=
      (fullSpacePhysicalForm α ha (show freeFormOperator.domain from Ψ)
        (show freeFormOperator.domain from Ψ)).re := by
    unfold constantWeylPhysicalEnergy
    rw [show constantWeylFormInput ((α:ℂ) • StrongCoupling.Pekar.centeredField) w=Ψ from pekarDisplacedFormInput_inverse α Ψ]
  have hcapW : constantWeylPhysicalEnergy α ha ((α:ℂ) • StrongCoupling.Pekar.centeredField) w ≤ StrongCoupling.Pekar.massEnergy 1+D*α⁻¹^2 :=
    hshift.le.trans henergy
  have hs := hsharp α θ ha hM w hwnorm hkin hfree hcapW hβ hβbudget
  have hden : 1-‖Y.val‖^2=‖X.val‖^2 := by linarith only [hpart]
  rw [hden,hshift] at hs
  have herr : 0 ≤ α^(-(2:ℝ)-2/29)/θ+α⁻¹^4/θ^2 := by positivity
  have hcost := mul_le_mul_of_nonneg_right hCsC herr
  have henergyX : constantWeylPhysicalEnergy α ha ((α:ℂ) • StrongCoupling.Pekar.centeredField) X/‖X.val‖^2 ≤
      (fullSpacePhysicalForm α ha (show freeFormOperator.domain from Ψ)
        (show freeFormOperator.domain from Ψ)).re+C*(α^(-(2:ℝ)-2/29)/θ+α⁻¹^4/θ^2) := by
    nlinarith only [hs,hcost]
  have hXvalue : X.val=(physicalNumberProfileInput χ hχ (θ*α^2) U).val :=
    congrArg (amplify volume (numberProfileMultiplier χ hχ (θ*α^2))) hUw.symm
  have hcutX : (cutoff Sector ⌊θ*α^2⌋₊).compLp X.val=X.val := by
    rw [hXvalue]
    exact physicalNumberProfileInput_cutoff χ hχ (θ*α^2) hMp smoothNumberPartition_above U
  have hQrelative := numberProfileFormInput_excitation_relative χ hχ (θ*α^2) α B ha hB.le w hQ hretained
  have hQscale := mul_le_mul_of_nonneg_right hQC
    (mul_nonneg (Real.rpow_nonneg hp.le (-(1:ℝ)/29)) (sq_nonneg ‖X.val‖))
  have hQfinal : ‖physicalElectronExcitationProjection (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) X.val‖^2 ≤
      C*α^(-(1:ℝ)/29)*‖X.val‖^2 := by nlinarith only [hQrelative,hQscale]
  exact ⟨hmass.1,hmassC,hmassStrict,hcutX,henergyX,hQfinal⟩

end Spatial.Analysis

end
end
