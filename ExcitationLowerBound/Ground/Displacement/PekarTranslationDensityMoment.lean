import ExcitationLowerBound.Center.Geometry.RieszKernelPositiveLower
import ExcitationLowerBound.Center.Partition.EmpiricalCenterWorkingIncrement
import ExcitationLowerBound.Ground.Displacement.BochnerNumberSupport
import ExcitationLowerBound.Ground.Displacement.LinfDensityCondensationVariance
import ExcitationLowerBound.Ground.Displacement.PhysicalNumberProfileGraphs
import StrongCoupling.Analysis.Sobolev.Derivatives
import StrongCoupling.Classical.Hessian.Columns
import StrongCoupling.Classical.Hessian.Covariance
import StrongCoupling.Classical.Hessian.Operator.RealFields
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Basic

/-!
# Pekar Translation Density Moment
-/

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- original physical hard-number support of the same smooth profile. -/
theorem physicalNumberProfileInput_cutoff (χ : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1)
    (M : ℝ) (hM : 0 < M) (hzero : ∀ t : ℝ, 1 ≤ t → χ t=0)
    (U : physicalNumberOperator.domain) :
    amplify volume (cutoff Sector ⌊M⌋₊) (physicalNumberProfileInput χ hχ M U).val=
      (physicalNumberProfileInput χ hχ M U).val := by
  apply Lp.ext
  filter_upwards [amplify_ae volume (cutoff Sector ⌊M⌋₊) (physicalNumberProfileInput χ hχ M U).val,
    amplify_ae volume (numberProfileMultiplier χ hχ M) U.val] with x hx hy
  change (physicalNumberProfileInput χ hχ M U).val x=
    numberProfileMultiplier χ hχ M (U.val x) at hy
  rw [hx,hy]
  exact numberProfileMultiplier_cutoff χ hχ M hM hzero (U.val x)

/-- Native strong physical N²<=M N estimate on the literal original cutoff,
valid for arbitrary electron/Fock correlations and with no additive term. -/
theorem physicalNumber_strong_half_bound_of_cutoff (M : ℝ) (hM : 0 ≤ M)
    (U : physicalNumberOperator.domain) (hcut : amplify volume (cutoff Sector ⌊M⌋₊) U.val=U.val) :
    ‖physicalNumberOperator U‖^2 ≤
      M*‖physicalNumberPower (1/2) (fiberPhysicalNumberRootInput U)‖^2 := by
  exact bochnerNumber_strong_half_bound_of_cutoff volume M hM U
    (fiberPhysicalNumberRootInput U) (fiberPhysicalNumberRootInput_value U).symm hcut

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons

/-- Source normalized retained vector in the original maximal strong
physical number domain, using its actual ambient norm. -/
def normalizedPhysicalNumberProfileInput (χ : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1)
    (M : ℝ) (U : physicalNumberOperator.domain) : physicalNumberOperator.domain :=
  (((‖(physicalNumberProfileInput χ hχ M U).val‖⁻¹:ℝ):ℂ)) • physicalNumberProfileInput χ hχ M U

theorem normalizedPhysicalNumberProfileInput_norm (χ : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1)
    (M : ℝ) (U : physicalNumberOperator.domain)
    (hne : (physicalNumberProfileInput χ hχ M U).val ≠ 0) :
    ‖(normalizedPhysicalNumberProfileInput χ hχ M U).val‖=1 := by
  change ‖(((‖(physicalNumberProfileInput χ hχ M U).val‖⁻¹:ℝ):ℂ)) •
    (physicalNumberProfileInput χ hχ M U).val‖=1
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]

theorem normalizedPhysicalNumberProfileInput_cutoff (χ : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1)
    (M : ℝ) (hM : 0 < M) (hzero : ∀ t : ℝ, 1 ≤ t → χ t=0)
    (U : physicalNumberOperator.domain) :
    amplify MeasureTheory.volume (cutoff Sector ⌊M⌋₊) (normalizedPhysicalNumberProfileInput χ hχ M U).val=
      (normalizedPhysicalNumberProfileInput χ hχ M U).val := by
  change amplify MeasureTheory.volume (cutoff Sector ⌊M⌋₊)
      ((((‖(physicalNumberProfileInput χ hχ M U).val‖⁻¹:ℝ):ℂ)) •
        (physicalNumberProfileInput χ hχ M U).val)=_
  rw [map_smul,physicalNumberProfileInput_cutoff χ hχ M hM hzero U]
  rfl

/-- F_j is complex-linear in its original strong-domain state, as required
for source normalization; all component operators remain native. -/
theorem physicalDensityQuadratureResidual_state_smul (c : ℂ) (α G : ℝ)
    (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ y, |g y| ≤ C) (ζ : OneBoson) (U : physicalNumberOperator.domain) :
    physicalDensityQuadratureResidual α G g hg C hC hb ζ (c • U)=
      c • physicalDensityQuadratureResidual α G g hg C hC hb ζ U := by
  unfold physicalDensityQuadratureResidual
  rw [physicalBoundedDensityOnNumber_state_smul,physicalConstantFieldOnNumber_state_smul]
  module

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Spatial.Analysis
open Spatial.Bosons

/-- original physical dGamma bound with the exact source essential norm,
for every bounded real Borel representative of the same L-infinity class. -/
theorem physicalBoundedDensityOnNumber_linf_bound
    (F : Lp ℝ ∞ (volume : Measure Spatial.EuclideanSpace3))
    (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ y, |g y| ≤ B) (hclass : g =ᵐ[volume] F) (U : physicalNumberOperator.domain) :
    ‖physicalBoundedDensityOnNumber g hg B hB hb U‖ ≤ ‖F‖*‖physicalNumberOperator U‖ := by
  let f := boundedRealLinfRepresentative volume F
  have hf : Measurable f := boundedRealLinfRepresentative_measurable volume F
  have hfb : ∀ y, |f y| ≤ ‖F‖ := by
    intro y
    simpa only [Real.norm_eq_abs] using boundedRealLinfRepresentative_norm_le volume F y
  have he : g =ᵐ[volume] f := hclass.trans (boundedRealLinfRepresentative_ae volume F).symm
  rw [physicalBoundedDensityOnNumber_representative_congr hg hf B ‖F‖ hB (norm_nonneg F) hb hfb he]
  exact physicalBoundedDensityOnNumber_bound f hf ‖F‖ (norm_nonneg F) hfb U

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

/-- Triangle inequality in the actual finite Hilbert direct sum. -/
theorem sqrt_sum_norm_sq_add_le {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    (u v : ι → H) :
    Real.sqrt (∑ i, ‖u i+v i‖^2) ≤
      Real.sqrt (∑ i, ‖u i‖^2)+Real.sqrt (∑ i, ‖v i‖^2) := by
  let U : PiLp 2 (fun _ : ι => H) := WithLp.toLp 2 u
  let V : PiLp 2 (fun _ : ι => H) := WithLp.toLp 2 v
  have h := norm_add_le U V
  rw [PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2] at h
  exact h

/-- Source weighted Young inequality for Hilbert-space vectors. -/
theorem norm_add_sq_le_weighted {H : Type*} [NormedAddCommGroup H]
    (u v : H) (s : ℝ) (hs : 0 < s) :
    ‖u+v‖^2 ≤ (1+s)*‖u‖^2+(1+s⁻¹)*‖v‖^2 := by
  have htriangle := (sq_le_sq₀ (norm_nonneg (u+v)) (add_nonneg (norm_nonneg u) (norm_nonneg v))).mpr
    (norm_add_le u v)
  have he : s*((1+s)*‖u‖^2+(1+s⁻¹)*‖v‖^2-(‖u‖+‖v‖)^2)=(s*‖u‖-‖v‖)^2 := by
    field_simp [ne_of_gt hs]
    ring
  have hpos : 0 ≤ (1+s)*‖u‖^2+(1+s⁻¹)*‖v‖^2-(‖u‖+‖v‖)^2 := by
    apply (mul_nonneg_iff_of_pos_left hs).mp
    rw [he]
    exact sq_nonneg _
  linarith only [htriangle,hpos]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators
namespace Spatial.Analysis
open Spatial.Bosons

/-- Literal source D_rho on the original physical W(alpha phi)U density
vectors, with native alpha^-2 empirical scaling and three source coordinates. -/
def physicalDensityQuadratureMoment (α G : ℝ) (g : Fin 3 → Spatial.EuclideanSpace3 → ℝ)
    (hg : ∀ j, Measurable (g j)) (C : Fin 3 → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hb : ∀ j y, |g j y| ≤ C j) (φ : OneBoson) (U : physicalNumberOperator.domain) : ℝ :=
  G*α^2*∑ j : Fin 3, ‖((α⁻¹^2:ℝ):ℂ) • physicalBoundedDensityOnNumber (g j) (hg j)
    (C j) (hC j) (hb j) (constantWeylNumberInput ((α:ℂ) • φ) U)‖^2

/-- Literal source quarter-sum of the three original physical field norms. -/
def physicalFieldQuadrature (ζ : Fin 3 → OneBoson) (U : physicalNumberOperator.domain) : ℝ :=
  (1/4:ℝ)*∑ j : Fin 3, ‖physicalConstantFieldOnNumber (ζ j) U‖^2

lemma physicalDensityQuadratureMoment_nonneg (α G : ℝ) (hG : 0 ≤ G)
    (g : Fin 3 → Spatial.EuclideanSpace3 → ℝ) (hg : ∀ j, Measurable (g j))
    (C : Fin 3 → ℝ) (hC : ∀ j, 0 ≤ C j) (hb : ∀ j y, |g j y| ≤ C j)
    (φ : OneBoson) (U : physicalNumberOperator.domain) :
    0 ≤ physicalDensityQuadratureMoment α G g hg C hC hb φ U := by
  unfold physicalDensityQuadratureMoment
  positivity

/-- exact norm identity in the original physical Hilbert space, derived
from the original strong Weyl vector identity, not assumed as a budget. -/
theorem physicalDensityQuadratureMoment_eq_residual (α G : ℝ) (hα : 0 < α) (hG : 0 < G)
    (g : Fin 3 → Spatial.EuclideanSpace3 → ℝ) (hg : ∀ j, Measurable (g j))
    (C : Fin 3 → ℝ) (hC : ∀ j, 0 ≤ C j) (hb : ∀ j y, |g j y| ≤ C j)
    (φ : OneBoson) (ζ : Fin 3 → OneBoson)
    (hcal : ∀ j, boundedDensityTest (g j) (hg j) (C j) (hb j) φ=
      ((-(1/(2*Real.sqrt G)):ℝ):ℂ) • ζ j)
    (hzero : ∀ j, (∫ y, g j y ∂fieldDensityMeasure φ)=0) (U : physicalNumberOperator.domain) :
    G*α^2*(∑ j : Fin 3, ‖physicalDensityQuadratureResidual α G (g j) (hg j) (C j) (hC j) (hb j) (ζ j) U‖^2)=
      physicalDensityQuadratureMoment α G g hg C hC hb φ U := by
  unfold physicalDensityQuadratureMoment
  apply congrArg (fun r : ℝ => G*α^2*r)
  apply Finset.sum_congr rfl
  intro j hj
  rw [physicalDensityQuadratureResidual_weyl α G hα hG (g j) (hg j) (C j) (hC j) (hb j)
    φ (ζ j) (hcal j) (hzero j) U,norm_smul,norm_smul,LinearIsometryEquiv.norm_map]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators
namespace Spatial.Analysis
open Spatial.Bosons

/-- The real Hessian translation mode included in
its original complex one-boson space, with its fixed derivative sign. -/
def pekarComplexTranslationMode (j : Fin 3) : OneBoson :=
  StrongCoupling.Pekar.hessianRealFieldInclusion (StrongCoupling.Pekar.fieldTranslationMode j)

lemma pekarComplexTranslationMode_orthonormal : Orthonormal ℂ pekarComplexTranslationMode :=
  StrongCoupling.Pekar.orthonormal_hessianRealFieldInclusion _ StrongCoupling.Pekar.fieldTranslationMode_orthonormal

lemma pekarComplexTranslationMode_norm (j : Fin 3) : ‖pekarComplexTranslationMode j‖=1 :=
  pekarComplexTranslationMode_orthonormal.norm_eq_one j

/-- Literal normalized ordinary derivative of the original chosen field. -/
theorem pekarComplexTranslationMode_ae_derivative (j : Fin 3) :
    pekarComplexTranslationMode j =ᵐ[volume]
      fun y => ((StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] pekarFieldConvolutionRepresentative y/
        Real.sqrt StrongCoupling.Pekar.fieldTranslationGramConstant : ℝ) : ℂ) := by
  have hmode : StrongCoupling.Pekar.fieldTranslationMode j=
      (Real.sqrt StrongCoupling.Pekar.fieldTranslationGramConstant)⁻¹ • pekarFieldOrdinaryWordL2 [j] := by
    rw [pekarFieldOrdinaryDerivative_eq_negative_generator]
    simp only [StrongCoupling.Pekar.fieldTranslationMode,smul_neg,neg_smul]
  have hreal : StrongCoupling.Pekar.fieldTranslationMode j =ᵐ[volume]
      fun y => StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] pekarFieldConvolutionRepresentative y/
        Real.sqrt StrongCoupling.Pekar.fieldTranslationGramConstant := by
    rw [hmode]
    filter_upwards [Lp.coeFn_smul ((Real.sqrt StrongCoupling.Pekar.fieldTranslationGramConstant)⁻¹ : ℝ)
      (pekarFieldOrdinaryWordL2 [j]),pekarFieldOrdinaryWordL2_ae [j]] with y hs hd
    rw [hs,Pi.smul_apply,hd]
    change (Real.sqrt StrongCoupling.Pekar.fieldTranslationGramConstant)⁻¹ * _=_
    ring
  filter_upwards [StrongCoupling.Pekar.hessianRealFieldInclusion_ae (StrongCoupling.Pekar.fieldTranslationMode j),hreal] with y hi hr
  exact hi.trans (congrArg Complex.ofReal hr)

lemma pekarComplexTranslationMode_real_ae (j : Fin 3) :
    ∀ᵐ y ∂volume, (pekarComplexTranslationMode j y).im=0 := by
  filter_upwards [pekarComplexTranslationMode_ae_derivative j] with y hy
  rw [hy]
  exact Complex.ofReal_im _

lemma pekarChosenField_real_ae : ∀ᵐ y ∂volume, (StrongCoupling.Pekar.centeredField y).im=0 := by
  filter_upwards [pekarChosenField_ae_convolution] with y hy
  rw [hy]
  exact Complex.ofReal_im _

/-- source Phi Pi Phi, literally the three original normalized derivative
fields. Its domain is the original full physical number-half domain. -/
def pekarTranslationFieldForm (U : (physicalNumberPower (1/2)).domain) : ℝ :=
  ∑ j : Fin 3, ‖generalizedField (constantPhysicalFieldKernel (pekarComplexTranslationMode j)) U‖^2

lemma physicalFieldQuadrature_pekarTranslation (U : physicalNumberOperator.domain) :
    physicalFieldQuadrature pekarComplexTranslationMode U=
      (1/4:ℝ)*pekarTranslationFieldForm (fiberPhysicalNumberRootInput U) := rfl

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Spatial.Analysis
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- The actual L-infinity class of a bounded measurable real function.
Its existence follows from the supplied pointwise bound, not a new premise. -/
def boundedRealFunctionLinfClass (g : X → ℝ) (hg : Measurable g)
    (C : ℝ) (hb : ∀ x, |g x| ≤ C) : Lp ℝ ∞ μ :=
  (memLp_top_of_bound hg.aestronglyMeasurable C
    (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hb x))).toLp g

theorem boundedRealFunctionLinfClass_ae (g : X → ℝ) (hg : Measurable g)
    (C : ℝ) (hb : ∀ x, |g x| ≤ C) :
    g =ᵐ[μ] boundedRealFunctionLinfClass μ g hg C hb :=
  (MemLp.coeFn_toLp (memLp_top_of_bound hg.aestronglyMeasurable C
    (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hb x)))).symm

/-- Exact source essential norm, independent of the bound witness. -/
theorem boundedRealFunctionLinfClass_norm (g : X → ℝ) (hg : Measurable g)
    (C : ℝ) (hb : ∀ x, |g x| ≤ C) :
    ‖boundedRealFunctionLinfClass μ g hg C hb‖=(eLpNorm g ∞ μ).toReal :=
  Lp.norm_toLp g (memLp_top_of_bound hg.aestronglyMeasurable C
    (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hb x)))

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators ENNReal
namespace Spatial.Analysis
open Spatial.Bosons

/-- A fixed bound for the original three Pekar scores. -/
def pekarTranslationScoreNormBound : ℝ := exists_pekarTranslationScoreVector_bound.choose

lemma pekarTranslationScoreNormBound_nonneg : 0 ≤ pekarTranslationScoreNormBound :=
  exists_pekarTranslationScoreVector_bound.choose_spec.1

lemma pekarTranslationScore_abs_le (j : Fin 3) (y : Spatial.EuclideanSpace3) :
    |pekarTranslationScore j y| ≤ pekarTranslationScoreNormBound := by
  have h := PiLp.norm_apply_le (pekarTranslationScoreVector y) j
  change ‖pekarTranslationScore j y‖ ≤ ‖pekarTranslationScoreVector y‖ at h
  rw [Real.norm_eq_abs] at h
  exact h.trans (exists_pekarTranslationScoreVector_bound.choose_spec.2 y)

lemma pekarTranslationScore_measurable (j : Fin 3) : Measurable (pekarTranslationScore j) :=
  (pekarTranslationScore_contDiff j).continuous.measurable

/-- Literal score calibration against the original chosen field, with the
source derivative sign and Gram normalization. -/
theorem boundedDensityTest_pekarTranslation (j : Fin 3) :
    boundedDensityTest (pekarTranslationScore j) (pekarTranslationScore_measurable j)
      pekarTranslationScoreNormBound (pekarTranslationScore_abs_le j) StrongCoupling.Pekar.centeredField =
      ((-(1/(2*Real.sqrt StrongCoupling.Pekar.fieldTranslationGramConstant)) : ℝ) : ℂ) •
        pekarComplexTranslationMode j := by
  apply Lp.ext
  filter_upwards [boundedDensityTest_ae (pekarTranslationScore j)
    (pekarTranslationScore_measurable j) pekarTranslationScoreNormBound
    (pekarTranslationScore_abs_le j) StrongCoupling.Pekar.centeredField,
    pekarChosenField_ae_convolution,pekarComplexTranslationMode_ae_derivative j,
    Lp.coeFn_smul (((-(1/(2*Real.sqrt StrongCoupling.Pekar.fieldTranslationGramConstant)) : ℝ) : ℂ))
      (pekarComplexTranslationMode j)] with y ht hp hz hs
  rw [ht,hp,hs,Pi.smul_apply,hz]
  have hG := StrongCoupling.Pekar.fieldTranslationGramConstant_pos
  have hr := Real.sqrt_pos.2 hG
  have hp := pekarFieldConvolutionRepresentative_pos y
  have hsq := Real.sq_sqrt hG.le
  have hreal : pekarTranslationScore j y*pekarFieldConvolutionRepresentative y =
      -(1/(2*Real.sqrt StrongCoupling.Pekar.fieldTranslationGramConstant))*
        (StrongCoupling.Analysis.Sobolev.coordinateWordDerivative [j] pekarFieldConvolutionRepresentative y/
          Real.sqrt StrongCoupling.Pekar.fieldTranslationGramConstant) := by
    unfold pekarTranslationScore
    field_simp
    rw [hsq]
  simpa only [smul_eq_mul,←Complex.ofReal_mul] using congrArg Complex.ofReal hreal

/-- The actual essential-norm classes of the source scores. -/
def pekarTranslationScoreLinf (j : Fin 3) : Lp ℝ ∞ (volume : Measure Spatial.EuclideanSpace3) :=
  boundedRealFunctionLinfClass volume (pekarTranslationScore j)
    (pekarTranslationScore_measurable j) pekarTranslationScoreNormBound
    (pekarTranslationScore_abs_le j)

lemma pekarTranslationScoreLinf_ae (j : Fin 3) :
    pekarTranslationScore j =ᵐ[volume] pekarTranslationScoreLinf j :=
  boundedRealFunctionLinfClass_ae _ _ _ _ _

/-- Exact source C_f; the bound witness does not replace the essential norm. -/
def pekarTranslationScoreLinfConstant : ℝ := ∑ j : Fin 3, ‖pekarTranslationScoreLinf j‖^2

lemma pekarTranslationScoreLinfConstant_nonneg : 0 ≤ pekarTranslationScoreLinfConstant :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons

/-- Source D_rho on the original Weyl-translated strong number state. The
underlying definition uses the original dGamma(f_j) and actual constant Weyl. -/
def pekarTranslationDensityMoment (α : ℝ) (U : physicalNumberOperator.domain) : ℝ :=
  physicalDensityQuadratureMoment α StrongCoupling.Pekar.fieldTranslationGramConstant
    pekarTranslationScore pekarTranslationScore_measurable (fun _ => pekarTranslationScoreNormBound)
    (fun _ => pekarTranslationScoreNormBound_nonneg) pekarTranslationScore_abs_le StrongCoupling.Pekar.centeredField U

end Spatial.Analysis

end
end
