import ExcitationLowerBound.Comparison.TranslationModeConstraint
import ExcitationLowerBound.Fluctuation.SharpFluctuationCutoffRates
import ExcitationLowerBound.Ground.Comparison.PekarCoarsePreparedLowerBound
import ExcitationLowerBound.Ground.Comparison.PhysicalConstantFieldProducts
import ExcitationLowerBound.Ground.Displacement.UnshiftedCenteredSupport
import ExcitationLowerBound.Ground.Preparation.NumberHalfGraphNorm
import ExcitationLowerBound.Ground.Quadrature.CoarseCutoffRates
import ExcitationLowerBound.Projection.NormalizedGroundCoefficientBounds
import ExcitationLowerBound.Projection.ResidualElectronH1ReconstructionNorm
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Bogoliubov.QuadraticForm
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Hessian.Covariance
import StrongCoupling.Classical.Hessian.Eigenbasis
import StrongCoupling.Classical.Hessian.SquareRoot
import StrongCoupling.Classical.Minimizers.Centered

/-!
# Centered Comparison Transport
-/

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons

lemma pekarQuadraticEnergy_upper (u : PhononNumberFormGraph) :
    pekarQuadraticEnergy u ≤ ‖numberHalfMap u‖^2 := by
  have h := weightedFieldEnergy_nonneg StrongCoupling.Pekar.hessianComplexBasis StrongCoupling.Bogoliubov.quadraticFieldWeight
    StrongCoupling.Bogoliubov.quadraticFieldWeight_nonneg StrongCoupling.Bogoliubov.quadraticFieldWeight_summable u
  unfold pekarQuadraticEnergy numberQuadraticEnergy
  nlinarith only [h]

/-- source exact sign-safe number absorption. No positivity of b0[u] is
assumed; the original ambient mass term retains its exact trace coefficient. -/
theorem pekarQuadraticEnergy_number_absorption (u : PhononNumberFormGraph) :
    ‖u‖^2 ≤ (StrongCoupling.Pekar.internalHessianFrequency^2)⁻¹*pekarQuadraticEnergy u+
      (1+StrongCoupling.Bogoliubov.quadraticTrace/(2*StrongCoupling.Pekar.internalHessianFrequency^2))*
        ‖numberDomainEmbedding (1/2) (by norm_num) u‖^2 := by
  have ha : 0 < StrongCoupling.Pekar.internalHessianFrequency^2 := sq_pos_of_pos StrongCoupling.Pekar.internalHessianFrequency_pos
  have h := mul_le_mul_of_nonneg_left (pekarQuadraticEnergy_lower u) (inv_nonneg.mpr ha.le)
  have he : (StrongCoupling.Pekar.internalHessianFrequency^2)⁻¹*
      (StrongCoupling.Pekar.internalHessianFrequency^2*‖numberHalfMap u‖^2-
        (1/2:ℝ)*StrongCoupling.Bogoliubov.quadraticTrace*‖numberDomainEmbedding (1/2) (by norm_num) u‖^2)=
      ‖numberHalfMap u‖^2-StrongCoupling.Bogoliubov.quadraticTrace/(2*StrongCoupling.Pekar.internalHessianFrequency^2)*
        ‖numberDomainEmbedding (1/2) (by norm_num) u‖^2 := by
    field_simp [StrongCoupling.Pekar.internalHessianFrequency_pos.ne']

  rw [he] at h
  rw [numberHalfGraph_norm_sq]
  nlinarith only [h]

/-- source shifted form norm bounds, on the same original number graph;
native complete energy-space and exact-domain theorems supply closedness. -/
theorem pekarQuadraticEnergy_shifted_bounds (u : PhononNumberFormGraph) :
    StrongCoupling.Pekar.internalHessianFrequency^2*‖numberHalfMap u‖^2+
        ‖numberDomainEmbedding (1/2) (by norm_num) u‖^2 ≤
      pekarQuadraticEnergy u+(1+StrongCoupling.Bogoliubov.quadraticTrace/2)*
        ‖numberDomainEmbedding (1/2) (by norm_num) u‖^2 ∧
    pekarQuadraticEnergy u+(1+StrongCoupling.Bogoliubov.quadraticTrace/2)*
        ‖numberDomainEmbedding (1/2) (by norm_num) u‖^2 ≤
      ‖numberHalfMap u‖^2+(1+StrongCoupling.Bogoliubov.quadraticTrace/2)*
        ‖numberDomainEmbedding (1/2) (by norm_num) u‖^2 := by
  constructor
  · nlinarith only [pekarQuadraticEnergy_lower u]
  · exact add_le_add (pekarQuadraticEnergy_upper u) le_rfl

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- Number absorption gives separate constants for the coefficient of the
quadratic form and the additive error. Keeping them separate allows the
quadratic form to take either sign. -/
theorem pekarCoerciveComparison_two_constants (Ct : ℝ) (hCt : 0 ≤ Ct) :
    ∃ Cb Ce A : ℝ, 0 < Cb ∧ 0 < Ce ∧ 1 ≤ A ∧
      ∀ (α : ℝ) (ha : 1 ≤ α), A ≤ α → ∀ z : FreeFormDomain, ‖z.val‖=1 →
      (cutoff Sector ⌊sharpQuadratureCutoffFraction α*α^2⌋₊).compLp z.val=z.val →
      (1/4:ℝ)*pekarTranslationFieldForm (uniformRootInput z) ≤
        3/4+Ct*sharpQuadratureErrorRate α*‖freeFormNumberMap z‖^2 →
      (1-Cb*sharpQuadratureErrorRate α)*pekarQuadraticEnergy (pekarGroundNumberCoefficient z)-
        3/4-Ce*sharpQuadratureErrorRate α ≤
      α^2*(constantWeylPhysicalEnergy α ha ((α:ℂ) • StrongCoupling.Pekar.centeredField) z-StrongCoupling.Pekar.massEnergy 1) := by
  obtain ⟨Cs,θ0,hCs,hθ0,hcompare⟩ := pekarFullElectron_square_completion
  obtain ⟨θq,hθq,hθq1,hqsmall⟩ := exists_electronComparison_small_parameter Ct hCt
  obtain ⟨A,hA,hsmall⟩ := exists_coarseCutoff_threshold (min θ0 θq) (lt_min hθ0 hθq)
  let a := StrongCoupling.Pekar.internalHessianFrequency^2
  have ha : 0 < a := sq_pos_of_pos StrongCoupling.Pekar.internalHessianFrequency_pos
  have hT : 0 ≤ StrongCoupling.Bogoliubov.quadraticTrace := tsum_nonneg (fun n => (StrongCoupling.Pekar.internalResponseEigenvalue_pos n).le)
  let t := 1+StrongCoupling.Bogoliubov.quadraticTrace/(2*a)
  have ht : 0 < t := by dsimp only [t]; positivity
  let g := Cs+Ct
  have hg : 0 < g := add_pos_of_pos_of_nonneg hCs hCt
  refine ⟨g/a,g*t+Ct,A,div_pos hg ha,add_pos_of_pos_of_nonneg (mul_pos hg ht) hCt,hA,?_⟩
  intro α hα hlarge z hz hcut hquad
  have hp : 0 < α := lt_of_lt_of_le zero_lt_one hα
  have hδ : 0 ≤ sharpQuadratureErrorRate α := (sharpQuadratureErrorRate_bounds α hα).1.le
  have hθsmall := hsmall α hlarge
  have hθ0' := hθsmall.trans (min_le_left θ0 θq)
  have hθq' := hθsmall.trans (min_le_right θ0 θq)
  have hθnonneg := (sharpQuadratureCutoffFraction_bounds α hα).1.le
  have hq := (hqsmall (sharpQuadratureCutoffFraction α) hθnonneg hθq').1
  rw [sharpQuadratureCutoffFraction_sqrt α hα] at hq
  have hdrop := mul_nonneg (show 0 ≤ 1-Ct*sharpQuadratureErrorRate α by linarith only [hq])
    (sq_nonneg ‖physicalNumberPower (1/2) (uniformRootInput (pekarExcitedFormProjection z))‖)
  have hc := hcompare α (sharpQuadratureCutoffFraction α) hα z
    (coarseCutoff_number_scale_bounds α hα).1 hθ0' hcut
  rw [sharpQuadratureCutoffFraction_sqrt α hα,hz,one_pow,mul_one] at hc
  have hfield := pekarResponseFieldEnergy_translation_split (pekarGroundNumberCoefficient z)
  rw [hfield] at hc
  have hproj := (mul_le_mul_of_nonneg_left (pekarGroundNumberCoefficient_translation_le z)
    (by norm_num : (0:ℝ) ≤ 1/4)).trans hquad
  have hN := freeFormNumberMap_norm_sq z
  rw [hz,one_pow,pekarProjection_numberHalf_norm_sq z] at hN
  have hu := numberHalfGraph_norm_sq (pekarGroundNumberCoefficient z)
  have hgraph : ‖freeFormNumberMap z‖^2 ≤ ‖pekarGroundNumberCoefficient z‖^2+
      ‖physicalNumberPower (1/2) (uniformRootInput (pekarExcitedFormProjection z))‖^2+1 := by
    nlinarith only [hN,hu,sq_nonneg
      ‖numberDomainEmbedding (1/2) (by norm_num) (pekarGroundNumberCoefficient z)‖]
  have hproj' := hproj.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hgraph (mul_nonneg hCt hδ)))
  have hpre : pekarQuadraticEnergy (pekarGroundNumberCoefficient z)-3/4-
      g*sharpQuadratureErrorRate α*‖pekarGroundNumberCoefficient z‖^2+
      (1-Ct*sharpQuadratureErrorRate α)*
        ‖physicalNumberPower (1/2) (uniformRootInput (pekarExcitedFormProjection z))‖^2-
      Ct*sharpQuadratureErrorRate α ≤
      α^2*(constantWeylPhysicalEnergy α hα ((α:ℂ) • StrongCoupling.Pekar.centeredField) z-StrongCoupling.Pekar.massEnergy 1) := by
    dsimp only [g]
    unfold pekarQuadraticEnergy numberQuadraticEnergy constantWeylPhysicalEnergy
    nlinarith only [hc,hproj']
  have hnum : ‖pekarGroundNumberCoefficient z‖^2 ≤
      a⁻¹*pekarQuadraticEnergy (pekarGroundNumberCoefficient z)+
      t*‖numberDomainEmbedding (1/2) (by norm_num) (pekarGroundNumberCoefficient z)‖^2 :=
    pekarQuadraticEnergy_number_absorption _
  have hmass := pekarGroundNumberCoefficient_mass_sq_le_one z hz
  have hnumScale := mul_le_mul_of_nonneg_left hnum (mul_nonneg hg.le hδ)
  have hmassScale := mul_le_mul_of_nonneg_left hmass (mul_nonneg (mul_nonneg hg.le ht.le) hδ)
  have habs : g*sharpQuadratureErrorRate α*‖pekarGroundNumberCoefficient z‖^2 ≤
      (g/a)*sharpQuadratureErrorRate α*pekarQuadraticEnergy (pekarGroundNumberCoefficient z)+
      g*t*sharpQuadratureErrorRate α := by
    have he : (g/a)*sharpQuadratureErrorRate α=g*sharpQuadratureErrorRate α*a⁻¹ := by ring
    rw [he]
    nlinarith only [hnumScale,hmassScale]
  nlinarith only [hpre,hdrop,habs]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- The multiplier of the Pekar form and the additive error have distinct
positive constants. Combining them could reverse the estimate for negative form values. -/
theorem coerciveCenteredComparison (C0 D lam Cd : ℝ) (hC0 : 0 < C0) (hD : 0 < D)
    (hlam : 0 < lam) (hcap : lam ≤ condensationPolynomialLambdaThreshold) (hCd : 0 ≤ Cd) :
    ∃ A Cb Ce : ℝ, 1 ≤ A ∧ 0 < Cb ∧ 0 < Ce ∧
      ∀ (α : ℝ) (ha : 1 ≤ α), A ≤ α → ∀ Ψ : FreeFormDomain, ‖Ψ.val‖=1 →
      (cutoff Sector ⌊C0*α^2⌋₊).compLp Ψ.val=Ψ.val →
      (fullSpacePhysicalForm α ha (show freeFormOperator.domain from Ψ)
        (show freeFormOperator.domain from Ψ)).re ≤ StrongCoupling.Pekar.massEnergy 1+D*α⁻¹^2 →
      (∫ c : JointConfiguration, centeringDensityObservable lam condensationPolynomialGamma
        (scaledEmpiricalConfigurationMeasure α c.2) ∂jointConfigurationMeasure Ψ.val) ≤ D*α⁻¹^2 →
      (∫ c, jointConfigurationScoreSquared α c ∂jointConfigurationMeasure Ψ.val) ≤
        3/(4*StrongCoupling.Pekar.fieldTranslationGramConstant*α^2)+Cd*α^(-(2:ℝ)-1/29) →
      let w := pekarDisplacedFormInput α Ψ
      let z := normalizedNumberProfileFormInput smoothNumberPartitionFirst smoothNumberPartitionFirst_abs_le
        (sharpQuadratureNumberScale α) w
      (1-Cb*α^(-(1:ℝ)/58))*pekarQuadraticEnergy (pekarGroundNumberCoefficient z)-
        3/4-Ce*α^(-(1:ℝ)/58) ≤
      α^2*(constantWeylPhysicalEnergy α ha ((α:ℂ) • StrongCoupling.Pekar.centeredField) z-StrongCoupling.Pekar.massEnergy 1) := by
  obtain ⟨Aq,Cq,hAq,hCq,hquad⟩ := translationModeConstraint C0 D lam Cd hC0 hD hlam hcap hCd
  obtain ⟨Cb,Ce,Ac,hCb,hCe,hAc,hcompare⟩ := pekarCoerciveComparison_two_constants Cq hCq.le
  refine ⟨max Aq Ac,Cb,Ce,hAq.trans (le_max_left _ _),hCb,hCe,?_⟩
  intro α ha hlarge Ψ hnorm hcut henergy hpoly hscore
  obtain ⟨_,hznorm,hzcut,hzquad⟩ := hquad α ha ((le_max_left _ _).trans hlarge)
    Ψ hnorm hcut henergy hpoly hscore
  exact hcompare α ha ((le_max_right _ _).trans hlarge) _ hznorm hzcut hzquad

end Spatial.Analysis

end
end

section

/-! Coupling thresholds for the two losses in the projected trial map. -/
namespace Real

/-- One explicit large-coupling threshold enforces a power-law smallness condition. -/
theorem mul_neg_rpow_le_of_threshold {C r η α : ℝ}
    (hC : 0 ≤ C) (hr : 0 < r) (hη : 0 < η)
    (hα : max 1 ((C / η) ^ (1 / r)) ≤ α) : C * α ^ (-r) ≤ η := by
  have hαone : 1 ≤ α := (le_max_left _ _).trans hα
  have hαpos : 0 < α := lt_of_lt_of_le zero_lt_one hαone
  have hbase : 0 ≤ C / η := div_nonneg hC hη.le
  have hbound : C / η ≤ α ^ r := by
    calc
      C / η = ((C / η) ^ (1 / r)) ^ r := by
        rw [← rpow_mul hbase, one_div_mul_cancel hr.ne', rpow_one]
      _ ≤ α ^ r := rpow_le_rpow (rpow_nonneg hbase _)
        ((le_max_right _ _).trans hα) hr.le
  rw [rpow_neg hαpos.le, ← div_eq_mul_inv,
    div_le_iff₀ (rpow_pos_of_pos hαpos r)]
  have h := (div_le_iff₀ hη).mp hbound
  linarith

/-- Finitely many fixed smallness conditions can use one common threshold. -/
theorem exists_common_power_threshold {ι : Type*} [Finite ι]
    (C r η : ι → ℝ) (hC : ∀ i, 0 ≤ C i) (hr : ∀ i, 0 < r i)
    (hη : ∀ i, 0 < η i) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ α ≥ A, ∀ i, C i * α ^ (-r i) ≤ η i := by
  classical
  let := Fintype.ofFinite ι
  let f : Option ι → ℝ := fun i => match i with
    | none => 1
    | some j => max 1 ((C j / η j) ^ (1 / r j))
  let A := Finset.univ.sup' (Finset.univ_nonempty : (Finset.univ : Finset (Option ι)).Nonempty) f
  have hAone : 1 ≤ A := Finset.le_sup' f (by simp : (none : Option ι) ∈ Finset.univ)
  refine ⟨A, hAone, ?_⟩
  intro α hα i
  apply mul_neg_rpow_le_of_threshold (hC i) (hr i) (hη i)
  exact (Finset.le_sup' f (by simp : (some i : Option ι) ∈ Finset.univ)).trans hα

/-- The actual final trial-map losses are at most one quarter, hence strictly
below one, at a fixed explicit coupling threshold. -/
theorem trial_map_losses_le_quarter {C₁ C₂ α : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hα : max 1 (max ((4 * C₁) ^ (29 : ℝ))
      ((4 * C₂) ^ (29 : ℝ))) ≤ α) :
    (0 ≤ C₁ * α ^ (-(1 / 29 : ℝ)) ∧
      C₁ * α ^ (-(1 / 29 : ℝ)) ≤ 1 / 4) ∧
    (0 ≤ C₂ * α ^ (-(1 / 29 : ℝ)) ∧
      C₂ * α ^ (-(1 / 29 : ℝ)) ≤ 1 / 4) := by
  have hαone : 1 ≤ α := (le_max_left _ _).trans hα
  have hαpos : 0 < α := lt_of_lt_of_le zero_lt_one hαone
  have h₁ : max 1 ((C₁ / (1 / 4)) ^ (1 / (1 / 29 : ℝ))) ≤ α := by
    have he : C₁ / (1 / 4 : ℝ) = 4 * C₁ := by ring
    rw [he, show (1 / (1 / 29 : ℝ)) = 29 by norm_num]
    exact max_le hαone ((le_max_left _ _).trans ((le_max_right _ _).trans hα))
  have h₂ : max 1 ((C₂ / (1 / 4)) ^ (1 / (1 / 29 : ℝ))) ≤ α := by
    have he : C₂ / (1 / 4 : ℝ) = 4 * C₂ := by ring
    rw [he, show (1 / (1 / 29 : ℝ)) = 29 by norm_num]
    exact max_le hαone ((le_max_right _ _).trans ((le_max_right _ _).trans hα))
  exact ⟨⟨mul_nonneg hC₁ (rpow_nonneg hαpos.le _),
    mul_neg_rpow_le_of_threshold hC₁ (by norm_num) (by norm_num) h₁⟩,
    ⟨mul_nonneg hC₂ (rpow_nonneg hαpos.le _),
    mul_neg_rpow_le_of_threshold hC₂ (by norm_num) (by norm_num) h₂⟩⟩

/-- At the explicit final trial-map threshold both losses are strict, and
their product retains more than half the squared norm. -/
theorem trial_map_losses_strict {C₁ C₂ α : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hα : max 1 (max ((4 * C₁) ^ (29 : ℝ))
      ((4 * C₂) ^ (29 : ℝ))) ≤ α) :
    (0 ≤ C₁ * α ^ (-(1 / 29 : ℝ)) ∧ C₁ * α ^ (-(1 / 29 : ℝ)) < 1) ∧
    (0 ≤ C₂ * α ^ (-(1 / 29 : ℝ)) ∧ C₂ * α ^ (-(1 / 29 : ℝ)) < 1) ∧
    1 / 2 < (1 - C₁ * α ^ (-(1 / 29 : ℝ))) *
      (1 - C₂ * α ^ (-(1 / 29 : ℝ))) := by
  obtain ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩⟩ := trial_map_losses_le_quarter hC₁ hC₂ hα
  refine ⟨⟨ha, by linarith⟩, ⟨hb, by linarith⟩, ?_⟩
  nlinarith [mul_nonneg ha hb]

end Real

end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- The projected trial map retains half the squared norm and has a Rayleigh
error of order α^(-1/58), uniformly over the admissible inputs. The form
coefficient and the additive error keep their separate constants Cb and Ce. -/
theorem centeredComparisonTransport (C0 D lam Cd : ℝ) (hC0 : 0 < C0) (hD : 0 < D)
    (hlam : 0 < lam) (hcap : lam ≤ condensationPolynomialLambdaThreshold) (hCd : 0 ≤ Cd) :
    ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧ ∀ (α : ℝ) (ha : 1 ≤ α), A ≤ α →
      ∀ Ψ : FreeFormDomain, ‖Ψ.val‖=1 →
      (cutoff Sector ⌊C0*α^2⌋₊).compLp Ψ.val=Ψ.val →
      (fullSpacePhysicalForm α ha (show freeFormOperator.domain from Ψ)
        (show freeFormOperator.domain from Ψ)).re ≤ StrongCoupling.Pekar.massEnergy 1+D*α⁻¹^2 →
      (∫ c : JointConfiguration, centeringDensityObservable lam condensationPolynomialGamma
        (scaledEmpiricalConfigurationMeasure α c.2) ∂jointConfigurationMeasure Ψ.val) ≤ D*α⁻¹^2 →
      (∫ c, jointConfigurationScoreSquared α c ∂jointConfigurationMeasure Ψ.val) ≤
        3/(4*StrongCoupling.Pekar.fieldTranslationGramConstant*α^2)+Cd*α^(-(2:ℝ)-1/29) →
      let X := numberProfileFormInput smoothNumberPartitionFirst smoothNumberPartitionFirst_abs_le
        (sharpQuadratureNumberScale α) (pekarDisplacedFormInput α Ψ)
      1/2 ≤ ‖(pekarGroundNumberDomainCoefficient X).val‖^2 ∧
      SpatialVariational.energy pekarQuadraticForm (pekarGroundNumberDomainCoefficient X)/
        ‖(pekarGroundNumberDomainCoefficient X).val‖^2 ≤
      α^2*((fullSpacePhysicalForm α ha (show freeFormOperator.domain from Ψ)
        (show freeFormOperator.domain from Ψ)).re-StrongCoupling.Pekar.massEnergy 1)+3/4+C*sharpQuadratureErrorRate α := by
  obtain ⟨Cf,ε0,hCf,hε0,hcutoff⟩ := fluctuationNumberCutoff C0 D lam hC0 hD hlam hcap
  obtain ⟨Ac,Cb,Ce,hAc,hCb,hCe,hcompare⟩ := coerciveCenteredComparison C0 D lam Cd hC0 hD hlam hcap hCd
  let K := Cf+Cb+1
  have hK : 0 < K := by dsimp [K]; positivity
  have hCfK : Cf ≤ K := by dsimp [K]; linarith
  have hCbK : Cb ≤ K := by dsimp [K]; linarith
  have h1K : 1 ≤ K := by dsimp [K]; linarith
  obtain ⟨As,hAs,hsmall⟩ := Real.exists_common_power_threshold
    (fun _ : Unit => K) (fun _ => (1:ℝ)/58) (fun _ => min (1/4:ℝ) ε0)
    (fun _ => hK.le) (fun _ => by norm_num) (fun _ => lt_min (by norm_num) hε0)
  let L := 4*(max (D+2*Cf+3/4) 0*(Cb+Cf)+Ce)
  let C := L+2*Cf
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨max Ac As,C,hAc.trans (le_max_left _ _),by dsimp [C]; positivity,?_⟩
  intro α ha hlarge Ψ hunit hhard henergy hpoly hscore
  have hp : 0 < α := lt_of_lt_of_le zero_lt_one ha
  have hδ := (sharpQuadratureErrorRate_bounds α ha).1.le
  have hδ1 := (sharpQuadratureErrorRate_bounds α ha).2
  have hs : K*sharpQuadratureErrorRate α ≤ min (1/4:ℝ) ε0 := by
    simpa only [sharpQuadratureErrorRate,neg_div] using
      hsmall α ((le_max_right _ _).trans hlarge) ()
  have hCsmall : Cf*sharpQuadratureErrorRate α ≤ 1/4 :=
    (mul_le_mul_of_nonneg_right hCfK hδ).trans (hs.trans (min_le_left _ _))
  have hCbsmall : Cb*sharpQuadratureErrorRate α ≤ 1/4 :=
    (mul_le_mul_of_nonneg_right hCbK hδ).trans (hs.trans (min_le_left _ _))
  have hrat : α^(-(2:ℝ)/29)/sharpQuadratureCutoffFraction α ≤ ε0 := by
    rw [sharpFluctuationCutoff_mass_rate α ha]
    exact (sharpQuadrature_faster_rates α ha).1.trans
      ((by nlinarith only [mul_le_mul_of_nonneg_right h1K hδ] : sharpQuadratureErrorRate α ≤ K*sharpQuadratureErrorRate α).trans
        (hs.trans (min_le_right _ _)))
  obtain ⟨hm0,hm,hstrict,hXcut,hXe,hXQ⟩ := hcutoff α (sharpQuadratureCutoffFraction α) ha Ψ hunit hhard henergy hpoly
    (coarseCutoff_number_scale_bounds α ha).1 (sharpQuadratureCutoffFraction_bounds α ha).2 hrat
  let X := numberProfileFormInput smoothNumberPartitionFirst smoothNumberPartitionFirst_abs_le
    (sharpQuadratureNumberScale α) (pekarDisplacedFormInput α Ψ)
  let z := normalizedNumberProfileFormInput smoothNumberPartitionFirst smoothNumberPartitionFirst_abs_le
    (sharpQuadratureNumberScale α) (pekarDisplacedFormInput α Ψ)
  have hmrate : 1-‖X.val‖^2 ≤ Cf*sharpQuadratureErrorRate α :=
    hm.trans (mul_le_mul_of_nonneg_left
      ((sharpFluctuationCutoff_mass_rate α ha).trans_le (sharpQuadrature_faster_rates α ha).1) hCf.le)
  have hmret : 3/4 ≤ ‖X.val‖^2 := by linarith
  have hXne : X.val ≠ 0 := by intro hx; rw [hx,norm_zero] at hmret; norm_num at hmret
  have hznorm : ‖z.val‖=1 := freeFormDomain_normalized_val_norm X hXne
  have hzQ : ‖physicalElectronExcitationProjection
      (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) z.val‖^2 ≤ Cf*α^(-(1:ℝ)/29) :=
    normalizedFullForm_excitation_bound X hXne _ hXQ
  have hmass := pekarGroundNumberDomainCoefficient_mass_lower X hmret _
    ((mul_le_mul_of_nonneg_left (sharpQuadrature_faster_rates α ha).1 hCf.le).trans hCsmall) hXQ
  have hzenergy : constantWeylPhysicalEnergy α ha ((α:ℂ) • StrongCoupling.Pekar.centeredField) z ≤
      (fullSpacePhysicalForm α ha (show freeFormOperator.domain from Ψ)
        (show freeFormOperator.domain from Ψ)).re+
      Cf*(α^(-(2:ℝ)-2/29)/sharpQuadratureCutoffFraction α+α⁻¹^4/(sharpQuadratureCutoffFraction α)^2) := by
    rw [normalizedNumberProfileFormInput_energy]
    exact hXe
  have hscaled := mul_le_mul_of_nonneg_left hzenergy (sq_nonneg α)
  have hcost := mul_le_mul_of_nonneg_left (sharpFluctuationCutoff_scaled_energy_rate α ha) hCf.le
  have hescale : α^2*((fullSpacePhysicalForm α ha (show freeFormOperator.domain from Ψ)
      (show freeFormOperator.domain from Ψ)).re-StrongCoupling.Pekar.massEnergy 1) ≤ D := by
    have hh := mul_le_mul_of_nonneg_left henergy (sq_nonneg α)
    have he : α^2*α⁻¹^2=1 := by field_simp
    have he' : α^2*(StrongCoupling.Pekar.massEnergy 1+D*α⁻¹^2)=α^2*StrongCoupling.Pekar.massEnergy 1+D := by
      calc
        _ = α^2*StrongCoupling.Pekar.massEnergy 1+D*(α^2*α⁻¹^2) := by ring
        _ = _ := by rw [he,mul_one]
    rw [he'] at hh
    linarith only [hh]
  have ht : α^2*(constantWeylPhysicalEnergy α ha ((α:ℂ) • StrongCoupling.Pekar.centeredField) z-StrongCoupling.Pekar.massEnergy 1) ≤ D+2*Cf := by
    nlinarith only [hscaled,hcost,hescale,mul_le_mul_of_nonneg_left hδ1 (by positivity : 0 ≤ 2*Cf)]
  have hc := hcompare α ha ((le_max_left _ _).trans hlarge) Ψ hunit hhard henergy hpoly hscore
  have hr := pekarCoerciveRayleigh α ha z hznorm Cb Ce Cf (D+2*Cf) hCb.le hCe.le hCf.le
    (hCbsmall.trans (by norm_num)) (hCsmall.trans (by norm_num)) hzQ ht hc
  have hquot := pekarGroundNumberDomainCoefficient_rayleigh_smul ((‖X.val‖⁻¹:ℝ):ℂ)
    (by exact_mod_cast inv_ne_zero (norm_ne_zero_iff.mpr hXne)) X
  change SpatialVariational.energy pekarQuadraticForm (pekarGroundNumberDomainCoefficient z)/
    ‖(pekarGroundNumberDomainCoefficient z).val‖^2=_ at hquot
  rw [hquot] at hr
  refine ⟨hmass,?_⟩
  dsimp only at hr ⊢
  dsimp only [C,L]
  nlinarith only [hr,hscaled,hcost]

end Spatial.Analysis

end
end
