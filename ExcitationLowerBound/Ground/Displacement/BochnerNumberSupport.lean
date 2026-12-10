import ExcitationLowerBound.Center.Geometry.CenterScoreMap
import ExcitationLowerBound.Center.Geometry.CoordinateWordLocalCongruence
import ExcitationLowerBound.Center.Geometry.PekarScoreShiftDerivative
import ExcitationLowerBound.Center.Geometry.RieszKernelPositiveLower
import ExcitationLowerBound.Center.Measure.BochnerDiagonalGraphs
import ExcitationLowerBound.Electron.Cutoff.PhysicalProjectedEnergy
import ExcitationLowerBound.Ground.Displacement.InverseFourthSpatialTail
import ExcitationLowerBound.Ground.Displacement.PhysicalNumberProfileGraphs
import ExcitationLowerBound.Ground.Preparation.BochnerWeylCutoffNumberGraphs
import ExcitationLowerBound.Ground.Preparation.NumberCutoffFormLift
import StrongCoupling.Analysis.Sobolev.Derivatives
import StrongCoupling.Classical.Hessian.Covariance
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Fock.FiberWeyl

/-!
# Bochner Number Support
-/

section

noncomputable section
open MeasureTheory Set Filter
namespace Spatial.Analysis

theorem pekarReferenceMeasure_tail :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ R : ℝ, 1 ≤ R →
      (fieldDensityMeasure StrongCoupling.Pekar.centeredField).real {y | R < ‖y‖} ≤ T/R := by
  obtain ⟨C,hC,hupper⟩ := pekarFieldConvolutionRepresentative_word_decay []
  let T : ℝ := 4*Real.pi*C^2
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  refine ⟨T,hT,?_⟩
  intro R hR
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  let s : Set Spatial.EuclideanSpace3 := {y | R < ‖y‖}
  have hs : MeasurableSet s := measurableSet_lt measurable_const continuous_norm.measurable
  have hp (y : Spatial.EuclideanSpace3) (hy : y ∈ s) :
      (pekarFieldConvolutionRepresentative y)^2 ≤ C^2*(‖y‖^4)⁻¹ := by
    have hr : 0 < ‖y‖ := hRpos.trans hy
    have hu := hupper y
    change |pekarFieldConvolutionRepresentative y| ≤ C/(1+‖y‖)^2 at hu
    have hd : ‖y‖^2 ≤ (1+‖y‖)^2 := pow_le_pow_left₀ (norm_nonneg y) (by linarith) 2
    have hb := hu.trans (div_le_div_of_nonneg_left hC (pow_pos hr 2) hd)
    have hh := pow_le_pow_left₀ (abs_nonneg (pekarFieldConvolutionRepresentative y)) hb 2
    rw [sq_abs,div_pow,←pow_mul] at hh
    simpa only [div_eq_mul_inv] using hh
  have hm : (∫⁻ y in s, ENNReal.ofReal ((pekarFieldConvolutionRepresentative y)^2)) ≤
      ∫⁻ y in s, ENNReal.ofReal (C^2)*ENNReal.ofReal ((‖y‖^4)⁻¹) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hs] with y hy
    rw [←ENNReal.ofReal_mul (sq_nonneg C)]
    exact ENNReal.ofReal_le_ofReal (hp y hy)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_spatial_inverse_fourth_tail R hRpos] at hm
  have he : ENNReal.ofReal (C^2)*(ENNReal.ofReal (4*Real.pi)*ENNReal.ofReal (R⁻¹)) =
      ENNReal.ofReal (T/R) := by
    rw [←ENNReal.ofReal_mul (show 0 ≤ 4*Real.pi by positivity),←ENNReal.ofReal_mul (sq_nonneg C)]
    congr 1
    dsimp only [T]
    rw [div_eq_mul_inv]
    ring
  rw [he] at hm
  have hdensity : (fieldDensityMeasure StrongCoupling.Pekar.centeredField) s =
      ∫⁻ y in s, ENNReal.ofReal ((pekarFieldConvolutionRepresentative y)^2) := by
    rw [pekarReferenceMeasure_eq_withDensity,withDensity_apply _ hs]
  rw [←hdensity] at hm
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  rw [ENNReal.toReal_ofReal (div_nonneg hT hRpos.le)] at ht
  exact ht

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Spatial.Analysis

/-- Full original source score contract: literal quotient functions, actual
C_b² operator bounds, calibration against original unnormalized field density,
exact Euclidean squared-score expectation and uniform inverse-radius tail. -/
theorem calibratedTranslationScores :
    (∀ i : Fin 3, ∀ y : Spatial.EuclideanSpace3,
      pekarTranslationScore i y = -StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [i] pekarFieldConvolutionRepresentative y/
        (2*StrongCoupling.Pekar.fieldTranslationGramConstant*pekarFieldConvolutionRepresentative y)) ∧
    (∀ i : Fin 3, ContDiff ℝ ∞ (pekarTranslationScore i) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ y, |pekarTranslationScore i y| ≤ C) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖fderiv ℝ (pekarTranslationScore i) y‖ ≤ C) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖fderiv ℝ (fderiv ℝ (pekarTranslationScore i)) y‖ ≤ C)) ∧
    (∀ i : Fin 3, Integrable (pekarTranslationScore i) (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) ∧
    (∀ i : Fin 3, (∫ y, pekarTranslationScore i y ∂fieldDensityMeasure StrongCoupling.Pekar.centeredField)=0) ∧
    (∀ i j : Fin 3, Integrable (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] (pekarTranslationScore i))
      (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) ∧
    (∀ i j : Fin 3, (∫ y, StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] (pekarTranslationScore i) y
      ∂fieldDensityMeasure StrongCoupling.Pekar.centeredField) = if i=j then 1 else 0) ∧
    Integrable (fun y => ‖pekarTranslationScoreVector y‖^2) (fieldDensityMeasure StrongCoupling.Pekar.centeredField) ∧
    (∫ y, ‖pekarTranslationScoreVector y‖^2 ∂fieldDensityMeasure StrongCoupling.Pekar.centeredField) =
      3/(4*StrongCoupling.Pekar.fieldTranslationGramConstant) ∧
    (∃ T : ℝ, 0 ≤ T ∧ ∀ R : ℝ, 1 ≤ R →
      (fieldDensityMeasure StrongCoupling.Pekar.centeredField).real {y | R < ‖y‖} ≤ T/R) := by
  refine ⟨fun _ _ => rfl,?_,integrable_pekarTranslationScore_reference,
    integral_pekarTranslationScore_reference_zero,integrable_pekarTranslationScore_first_reference,
    integral_pekarTranslationScore_first_reference,integrable_pekarTranslationScoreVector_sq_reference,
    integral_pekarTranslationScoreVector_sq_reference,pekarReferenceMeasure_tail⟩
  intro i
  refine ⟨pekarTranslationScore_contDiff i,?_,pekarTranslationScore_fderiv_bounded i,
    pekarTranslationScore_second_fderiv_bounded i⟩
  convert pekarTranslationScore_word_bounded i [] (by simp) using 1; rfl

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- The original physical constant field, evaluated on its actual strong
number input through the retained half-number domain inclusion. -/
def physicalConstantFieldOnNumber (g : OneBoson) (U : physicalNumberOperator.domain) : ElectronPhononSpace :=
  generalizedField (constantPhysicalFieldKernel g) (fiberPhysicalNumberRootInput U)

/-- Real linearity in the original field parameter on the same physical graph. -/
theorem physicalConstantFieldOnNumber_real_smul (c : ℝ) (g : OneBoson)
    (U : physicalNumberOperator.domain) :
    physicalConstantFieldOnNumber ((c:ℂ) • g) U=(c:ℂ) • physicalConstantFieldOnNumber g U := by
  let R := fiberPhysicalNumberRootInput U
  let G := physicalStrongNumberHalfFamily U
  have hG := fiberRootRepresentative_original_ae R
  have hg := fiberGeneralizedField_ae (fun _ : Spatial.EuclideanSpace3 => g)
    stronglyMeasurable_const ‖g‖ (ae_of_all _ (fun _ => le_rfl)) R G hG
  have hcg := fiberGeneralizedField_ae (fun _ : Spatial.EuclideanSpace3 => (c:ℂ) • g)
    stronglyMeasurable_const ‖(c:ℂ) • g‖ (ae_of_all _ (fun _ => le_rfl)) R G hG
  have hp : ordinaryFieldHalfMap ((c:ℂ) • g)=c • ordinaryFieldHalfMap g := by
    have hscalar : (c:ℂ) • g=c • g := (RCLike.real_smul_eq_coe_smul (K := ℂ) c g).symm
    exact (congrArg ordinaryFieldHalfMap hscalar).trans (ordinaryFieldHalfMap_real_smul c g)
  apply Lp.ext
  filter_upwards [hg,hcg,Lp.coeFn_smul (c:ℂ) (physicalConstantFieldOnNumber g U)] with x hx hy hs
  change physicalConstantFieldOnNumber g U x=ordinaryFieldHalfMap g (G x) at hx
  change physicalConstantFieldOnNumber ((c:ℂ) • g) U x=ordinaryFieldHalfMap ((c:ℂ) • g) (G x) at hy
  rw [hy,hs,Pi.smul_apply,hx,hp,smul_apply]
  exact RCLike.real_smul_eq_coe_smul (K := ℂ) c _

/-- Complex state homogeneity for the original physical field. -/
theorem physicalConstantFieldOnNumber_state_smul (c : ℂ) (g : OneBoson)
    (U : physicalNumberOperator.domain) :
    physicalConstantFieldOnNumber g (c • U)=c • physicalConstantFieldOnNumber g U := by
  have hR : fiberPhysicalNumberRootInput (c • U)=c • fiberPhysicalNumberRootInput U := by
    apply Subtype.ext
    rw [fiberPhysicalNumberRootInput_value]
    change c • U.val=c • (fiberPhysicalNumberRootInput U).val
    rw [fiberPhysicalNumberRootInput_value]
  unfold physicalConstantFieldOnNumber
  rw [hR]
  exact (generalizedField (constantPhysicalFieldKernel g)).toFun.map_smul c _

/-- Complex state homogeneity for the original physical density multiplier. -/
theorem physicalBoundedDensityOnNumber_state_smul (c : ℂ)
    (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g) (C : ℝ)
    (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C) (U : physicalNumberOperator.domain) :
    physicalBoundedDensityOnNumber g hg C hC hb (c • U)=
      c • physicalBoundedDensityOnNumber g hg C hC hb U := by
  unfold physicalBoundedDensityOnNumber
  have hN : physicalNumberOperator (c • U)=c • physicalNumberOperator U :=
    physicalNumberOperator.toFun.map_smul c U
  exact (congrArg (amplify volume (boundedDensityMean g hg C hC hb)) hN).trans
    ((amplify volume (boundedDensityMean g hg C hC hb)).map_smul c _)

end Spatial.Analysis

end
end

section

/- The original reference pairing is already proved as
`Spatial.Analysis.boundedDensityTest_pairing_reference`. Reuse that source. -/

end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- Literal source F_j on the original strong physical number domain. -/
def physicalDensityQuadratureResidual (α G : ℝ) (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C)
    (ζ : OneBoson) (U : physicalNumberOperator.domain) : ElectronPhononSpace :=
  ((α⁻¹^2 : ℝ):ℂ) • physicalBoundedDensityOnNumber g hg C hC hb U+
    ((-(1/(2*α*Real.sqrt G)) : ℝ):ℂ) • physicalConstantFieldOnNumber ζ U

/-- Native strong Weyl vector identity from the source test calibration and
literal original reference density mean; no energy/normalization assumptions. -/
theorem physicalDensityQuadratureResidual_weyl (α G : ℝ) (hα : 0 < α) (hG : 0 < G)
    (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ y, |g y| ≤ C) (φ ζ : OneBoson)
    (hcal : boundedDensityTest g hg C hb φ= ((-(1/(2*Real.sqrt G)):ℝ):ℂ) • ζ)
    (hzero : (∫ y, g y ∂fieldDensityMeasure φ)=0) (U : physicalNumberOperator.domain) :
    physicalDensityQuadratureResidual α G g hg C hC hb ζ U=
      ((α⁻¹^2:ℝ):ℂ) •
        (fiberWeylUnitary (fun _ => (α:ℂ) • φ) stronglyMeasurable_const).symm
          (physicalBoundedDensityOnNumber g hg C hC hb (constantWeylNumberInput ((α:ℂ) • φ) U)) := by
  have hmean : inner ℂ φ (boundedDensityTest g hg C hb φ)=0 := by
    rw [boundedDensityTest_pairing_reference,hzero,Complex.ofReal_zero]
  have hmean' : inner ℂ ((α:ℂ) • φ) (boundedDensityTest g hg C hb ((α:ℂ) • φ))=0 := by
    rw [map_smul,inner_smul_left,inner_smul_right,hmean,mul_zero,mul_zero]
  have hp : boundedDensityTest g hg C hb ((α:ℂ) • φ)=
      (((α*(-(1/(2*Real.sqrt G)))):ℝ):ℂ) • ζ := by
    rw [map_smul,hcal,smul_smul,Complex.ofReal_mul]
  have hw := physicalBoundedDensityWeyl g hg C hC hb ((α:ℂ) • φ) U
  change _=physicalBoundedDensityOnNumber g hg C hC hb U+
    physicalConstantFieldOnNumber (boundedDensityTest g hg C hb ((α:ℂ) • φ)) U+
    inner ℂ ((α:ℂ) • φ) (boundedDensityTest g hg C hb ((α:ℂ) • φ)) • U.val at hw
  rw [hmean',zero_smul,add_zero,hp,physicalConstantFieldOnNumber_real_smul] at hw
  have hc : α⁻¹^2*(α*(-(1/(2*Real.sqrt G))))= -(1/(2*α*Real.sqrt G)) := by
    field_simp [ne_of_gt hα,ne_of_gt (Real.sqrt_pos.mpr hG)]

  have hc' : ((α⁻¹^2:ℝ):ℂ)*(((α*(-(1/(2*Real.sqrt G)))):ℝ):ℂ)=
      ((-(1/(2*α*Real.sqrt G)):ℝ):ℂ) := by exact_mod_cast hc
  unfold physicalDensityQuadratureResidual
  rw [hw,smul_add,smul_smul,hc']

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis
open Spatial.Bosons

/-- The literal source F_j cutoff commutator on the original physical
strong number graph. Density commutation and the actual field estimate
supply the exact L/(alpha sqrt(G) M) coefficient, with no energy premise. -/
theorem physicalDensityQuadratureResidual_commutator_bound
    (α G : ℝ) (hα : 0 < α) (hG : 0 < G)
    (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ y, |g y| ≤ C) (ζ : OneBoson) (hζ : ‖ζ‖=1)
    (χ : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1) (L : ℝ≥0) (hL : LipschitzWith L χ)
    (M : ℝ) (hM : 1 ≤ M) (U : physicalNumberOperator.domain) :
    ‖physicalDensityQuadratureResidual α G g hg C hC hb ζ (physicalNumberProfileInput χ hχ M U)-
      amplify volume (numberProfileMultiplier χ hχ M) (physicalDensityQuadratureResidual α G g hg C hC hb ζ U)‖ ≤
      ((L:ℝ)/(α*Real.sqrt G*M))*‖physicalStrongNumberHalfFamily U‖ := by
  let X := numberProfileMultiplier χ hχ M
  let V := physicalNumberProfileInput χ hχ M U
  let c : ℝ := -(1/(2*α*Real.sqrt G))
  have he : physicalDensityQuadratureResidual α G g hg C hC hb ζ V-
      amplify volume X (physicalDensityQuadratureResidual α G g hg C hC hb ζ U)=
      (c:ℂ) • (physicalConstantFieldOnNumber ζ V-amplify volume X (physicalConstantFieldOnNumber ζ U)) := by
    unfold physicalDensityQuadratureResidual
    rw [physicalNumberProfile_boundedDensity_commute]
    simp only [map_add,map_smul]
    dsimp only [c]
    module
  have hf := physicalNumberProfile_field_commutator_bound χ hχ L hL M hM ζ U
  rw [hζ] at hf
  have hcp : 0 < 1/(2*α*Real.sqrt G) := by positivity
  have habs : |c|=1/(2*α*Real.sqrt G) := by dsimp only [c]; rw [abs_neg,abs_of_pos hcp]
  change ‖physicalDensityQuadratureResidual α G g hg C hC hb ζ V-
    amplify volume X (physicalDensityQuadratureResidual α G g hg C hC hb ζ U)‖ ≤ _
  rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs,habs]
  have h := mul_le_mul_of_nonneg_left hf hcp.le
  exact h.trans_eq (by field_simp [ne_of_gt hα,ne_of_gt (Real.sqrt_pos.mpr hG)])

end Spatial.Analysis

end
end

section

noncomputable section
open scoped ENNReal
namespace Spatial.Bosons

/-- Literal hard number support of a smooth original number cutoff. -/
theorem numberProfileMultiplier_cutoff (χ : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1)
    (M : ℝ) (hM : 0 < M) (hzero : ∀ t : ℝ, 1 ≤ t → χ t=0)
    (u : BosonicFockSpace) :
    cutoff Sector ⌊M⌋₊ (numberProfileMultiplier χ hχ M u)=numberProfileMultiplier χ hχ M u := by
  apply lp.ext
  funext n
  rw [cutoff_apply]
  by_cases hn : n ≤ ⌊M⌋₊
  · rw [ite_eq_left hn]
  · rw [ite_eq_right hn,numberProfileMultiplier_sector]
    have hn' : M < (n:ℝ) := (Nat.floor_lt hM.le).mp (Nat.lt_of_not_ge hn)
    rw [hzero _ ((le_div_iff₀ hM).mpr (by linarith only [hn']))]
    simp only [Complex.ofReal_zero,zero_smul]

/-- Source N²<=MN on the original strong number domain with literal
original particle cutoff support; no additive (N+1) remainder. -/
theorem number_strong_half_bound_of_cutoff (M : ℝ) (hM : 0 ≤ M)
    (u : numberOperator.domain) (hcut : cutoff Sector ⌊M⌋₊ u.val=u.val) :
    ‖numberOperator u‖^2 ≤ M*‖numberPower Sector (1/2) (numberConjugationHalfInput u)‖^2 := by
  have hN : Summable (fun n : ℕ => (n:ℝ)^2*‖u.val n‖^2) :=
    (scalarDiagonal_domain_iff Sector (fun n => (n:ℝ)) u.val).mp u.property
  have hhalf : Summable (fun n : ℕ => (n:ℝ)*‖u.val n‖^2) :=
    (phononNumberHalf_domain_iff u.val).mp (numberConjugationHalfInput u).property
  have hnformula := numberPower_norm_sq Sector (1/2) (by norm_num) (numberConjugationHalfInput u)
  have he : ‖numberPower Sector (1/2) (numberConjugationHalfInput u)‖^2=
      ∑' n : ℕ, (n:ℝ)*‖u.val n‖^2 := by
    rw [hnformula]
    apply tsum_congr
    intro n
    rw [← Real.sqrt_eq_rpow,Real.sq_sqrt (Nat.cast_nonneg n)]
    rfl
  rw [he,← tsum_mul_left]
  have hnumformula : ‖numberOperator u‖^2=∑' n : ℕ, (n:ℝ)^2*‖u.val n‖^2 :=
    scalarDiagonal_norm_sq Sector (fun n => (n:ℝ)) u
  rw [hnumformula]
  apply Summable.tsum_le_tsum _ hN (hhalf.mul_left M)
  intro n
  by_cases hn : n ≤ ⌊M⌋₊
  · have hn' : (n:ℝ) ≤ M := (Nat.cast_le.mpr hn).trans (Nat.floor_le hM)
    have hh := mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg (α := ℝ) n)
    nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg ‖u.val n‖)]
  · have hz : u.val n=0 := by
      have h := congrArg (fun v : BosonicFockSpace => v n) hcut
      rw [cutoff_apply,ite_eq_right hn] at h
      exact h.symm
    rw [hz,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,mul_zero,mul_zero]

end Spatial.Bosons

end
end

section

noncomputable section
namespace Spatial.Bosons

/-- Original number support estimate with BOTH outputs specified as native
graph pairs; the proof uses only literal original sector graph equations. -/
theorem number_strong_half_bound_on_graphs (M : ℝ) (hM : 0 ≤ M)
    (u v w : BosonicFockSpace) (hN : (u,v) ∈ numberOperator.graph)
    (hH : (u,w) ∈ (numberPower Sector (1/2)).graph)
    (hcut : cutoff Sector ⌊M⌋₊ u=u) : ‖v‖^2 ≤ M*‖w‖^2 := by
  have hn : ∀ n : ℕ, v n=((n:ℝ):ℂ) • u n :=
    (scalarDiagonal_graph_iff Sector (fun n => (n:ℝ)) (u,v)).mp hN
  have hh : ∀ n : ℕ, w n=(numberPowerCoefficient (1/2) n:ℂ) • u n :=
    (scalarDiagonal_graph_iff Sector (numberPowerCoefficient (1/2)) (u,w)).mp hH
  have hhalf (n : ℕ) : w n=((Real.sqrt (n:ℝ):ℝ):ℂ) • u n := by
    have h := hh n
    simpa only [numberPowerCoefficient,ite_eq_right (by norm_num : (1/2:ℝ) ≠ 0),← Real.sqrt_eq_rpow] using h
  have hv : Summable (fun n : ℕ => ‖v n‖^2) := (Spatial.Analysis.memℓp_two_iff_sq _).mp v.property
  have hw : Summable (fun n : ℕ => ‖w n‖^2) := (Spatial.Analysis.memℓp_two_iff_sq _).mp w.property
  rw [Spatial.Analysis.lp_norm_sq v,Spatial.Analysis.lp_norm_sq w,← tsum_mul_left]
  apply Summable.tsum_le_tsum _ hv (hw.mul_left M)
  intro n
  rw [hn n,hhalf n]
  simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  by_cases hle : n ≤ ⌊M⌋₊
  · have hnr : (n:ℝ) ≤ M := (Nat.cast_le.mpr hle).trans (Nat.floor_le hM)
    have hnum : (n:ℝ)^2 ≤ M*(n:ℝ) := by
      have h := mul_le_mul_of_nonneg_right hnr (Nat.cast_nonneg (α := ℝ) n)
      nlinarith only [h]
    exact (mul_le_mul_of_nonneg_right hnum (sq_nonneg ‖u n‖)).trans_eq (by ring)
  · have hz : u n=0 := by
      have h := congrArg (fun a : BosonicFockSpace => a n) hcut
      rw [cutoff_apply,ite_eq_right hle] at h
      exact h.symm
    rw [hz,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,mul_zero,mul_zero]

end Spatial.Bosons

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Graph-only Bochner N²<=MN estimate. Both original number outputs are
explicit inputs, so this proof never unfolds a physical-domain inclusion. -/
theorem bochnerNumber_strong_half_bound_of_cutoff
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (M : ℝ) (hM : 0 ≤ M)
    (U : (bochnerDiagonal μ Sector (fun n => (n:ℝ))).domain)
    (V : (bochnerDiagonal μ Sector (numberPowerCoefficient (1/2))).domain)
    (hval : U.val=V.val) (hcut : amplify μ (cutoff Sector ⌊M⌋₊) U.val=U.val) :
    ‖bochnerDiagonal μ Sector (fun n => (n:ℝ)) U‖^2 ≤
      M*‖bochnerDiagonal μ Sector (numberPowerCoefficient (1/2)) V‖^2 := by
  let A := bochnerDiagonal μ Sector (fun n => (n:ℝ))
  let B := bochnerDiagonal μ Sector (numberPowerCoefficient (1/2))
  have hN := (bochnerDiagonal_graph_iff_ae μ Sector (fun n => (n:ℝ)) _ _).mp (A.mem_graph U)
  have hH := (bochnerDiagonal_graph_iff_ae μ Sector (numberPowerCoefficient (1/2)) _ _).mp (B.mem_graph V)
  have hb : ∀ᵐ x ∂μ, ‖A U x‖^2 ≤ M*‖B V x‖^2 := by
    filter_upwards [hN,hH,amplify_ae μ (cutoff Sector ⌊M⌋₊) U.val] with x hn hh hc
    rw [hcut] at hc
    rw [← hval] at hh
    exact number_strong_half_bound_on_graphs M hM (U.val x) (A U x) (B V x) hn hh hc.symm
  rw [l2_norm_sq (𝕜 := ℂ),l2_norm_sq (𝕜 := ℂ),← integral_const_mul]
  exact integral_mono_ae
    ((Lp.memLp (A U)).integrable_norm_pow (p := 2) (by norm_num))
    (((Lp.memLp (B V)).integrable_norm_pow (p := 2) (by norm_num)).const_mul M) hb

end Spatial.Analysis

end
end
