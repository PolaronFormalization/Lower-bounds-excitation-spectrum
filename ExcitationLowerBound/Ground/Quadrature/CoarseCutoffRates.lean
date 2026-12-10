import ExcitationLowerBound.Ground.Displacement.InverseFourthSpatialTail
import ExcitationLowerBound.Ground.Displacement.PekarTranslationDensityMoment
import ExcitationLowerBound.Ground.Quadrature.DensityQuadratureDensityBound
import StrongCoupling.Classical.Hessian.Covariance
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Basic

/-!
# Coarse Cutoff Rates
-/

section

noncomputable section
open MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace Spatial.Analysis
open Spatial.Bosons

/-- Density-quadrature master estimate on the original physical
strong number domain. D_rho, R_N, the normalized retained vector and C_f are
all literal original quantities; no energy or ground-bottom premise occurs. -/
theorem quadratureFromDensityMoment
    (α G : ℝ) (hα : 0 < α) (hG : 0 < G)
    (g : Fin 3 → Spatial.EuclideanSpace3 → ℝ) (hg : ∀ j, Measurable (g j))
    (C : Fin 3 → ℝ) (hC : ∀ j, 0 ≤ C j) (hb : ∀ j y, |g j y| ≤ C j)
    (F : Fin 3 → Lp ℝ ∞ (volume : Measure Spatial.EuclideanSpace3))
    (hclass : ∀ j, g j =ᵐ[volume] F j)
    (φ : OneBoson) (hφreal : ∀ᵐ y ∂volume, (φ y).im=0)
    (ζ : Fin 3 → OneBoson) (hζ : Orthonormal ℂ ζ)
    (hζreal : ∀ j, ∀ᵐ y ∂volume, (ζ j y).im=0)
    (hcal : ∀ j, boundedDensityTest (g j) (hg j) (C j) (hb j) φ=
      ((-(1/(2*Real.sqrt G)):ℝ):ℂ) • ζ j)
    (hzero : ∀ j, (∫ y, g j y ∂fieldDensityMeasure φ)=0)
    (χ : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1) (hχnonneg : ∀ t, 0 ≤ χ t)
    (L : ℝ≥0) (hL : LipschitzWith L χ)
    (hone : ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 → χ t=1)
    (hcutoff : ∀ t : ℝ, 1 ≤ t → χ t=0)
    (M : ℝ) (hM : 1 ≤ M) (U : physicalNumberOperator.domain) (hU : ‖U.val‖=1) :
    let V := physicalNumberProfileInput χ hχ M U
    let β := 1-‖V.val‖^2
    let Z := normalizedPhysicalNumberProfileInput χ hχ M U
    0 ≤ β ∧ β ≤ (2/M)*‖physicalNumberPower (1/2) (fiberPhysicalNumberRootInput U)‖^2 ∧
    (β < 1 → ‖Z.val‖=1 ∧ amplify volume (cutoff Sector ⌊M⌋₊) Z.val=Z.val ∧
      ∀ s : ℝ, 0 < s →
      physicalFieldQuadrature ζ Z ≤
        (1+s)/(1-β)*(Real.sqrt (physicalDensityQuadratureMoment α G g hg C hC hb φ U)+
          Real.sqrt 3*(L:ℝ)*‖physicalStrongNumberHalfFamily U‖/M)^2+
        (1+s⁻¹)*G*(∑ j : Fin 3, ‖F j‖^2)*(M/α^2)*
          ‖physicalNumberPower (1/2) (fiberPhysicalNumberRootInput Z)‖^2) := by
  let V := physicalNumberProfileInput χ hχ M U
  let β := 1-‖V.val‖^2
  let Z := normalizedPhysicalNumberProfileInput χ hχ M U
  have hMp : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hm := physicalNumberProfile_retained_norm_bound χ hχ M hMp hone U hU
  dsimp only
  refine ⟨hm.1,hm.2,?_⟩
  intro hβ
  change β < 1 at hβ
  have hnorm : 0 < ‖V.val‖ := by
    dsimp only [β] at hβ
    nlinarith only [hβ,norm_nonneg V.val]
  have hne : V.val ≠ 0 := norm_pos_iff.mp hnorm
  have hunit := normalizedPhysicalNumberProfileInput_norm χ hχ M U hne
  have hsupport := normalizedPhysicalNumberProfileInput_cutoff χ hχ M hMp hcutoff U
  refine ⟨hunit,hsupport,?_⟩
  intro s hs
  have hζnorm (j : Fin 3) : ‖ζ j‖=1 := hζ.norm_eq_one j
  have hres := physicalDensityQuadratureResidual_normalized_bound α G hα hG g hg C hC hb
    φ ζ hζnorm hcal hzero χ hχ L hL M hM U hβ
  have hden : 0 < 1-β := sub_pos.mpr hβ
  have hD := physicalDensity_three_norm_sq_support_bound g hg C hC hb F hclass M hMp.le Z hsupport
  have hraw := physicalFieldQuadrature_residual_bound α G hα hG g hg C hC hb ζ Z s hs
  let A := G*α^2*(∑ j : Fin 3, ‖physicalDensityQuadratureResidual α G (g j) (hg j) (C j) (hC j) (hb j) (ζ j) Z‖^2)
  let B := ∑ j : Fin 3, ‖physicalBoundedDensityOnNumber (g j) (hg j) (C j) (hC j) (hb j) Z‖^2
  let Q := (Real.sqrt (physicalDensityQuadratureMoment α G g hg C hC hb φ U)+
    Real.sqrt 3*(L:ℝ)*‖physicalStrongNumberHalfFamily U‖/M)^2
  let CF := ∑ j : Fin 3, ‖F j‖^2
  let N := ‖physicalNumberPower (1/2) (fiberPhysicalNumberRootInput Z)‖^2
  have hfirst : (1+s)*A ≤ (1+s)*(Q/(1-β)) :=
    mul_le_mul_of_nonneg_left hres (by linarith only [hs])
  have hsecond : (1+s⁻¹)*G*α⁻¹^2*B ≤ (1+s⁻¹)*G*α⁻¹^2*(CF*M*N) :=
    mul_le_mul_of_nonneg_left hD (by positivity)
  have hraw' : physicalFieldQuadrature ζ Z ≤ (1+s)*A+(1+s⁻¹)*G*α⁻¹^2*B :=
    hraw.trans_eq (by dsimp only [A,B]; ring)
  change physicalFieldQuadrature ζ Z ≤ (1+s)/(1-β)*Q+(1+s⁻¹)*G*CF*(M/α^2)*N
  exact hraw'.trans ((add_le_add hfirst hsecond).trans_eq (by
    field_simp [ne_of_gt hα,ne_of_gt hden]
   ))

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace Spatial.Analysis
open Spatial.Bosons

/-- source master statement for bounded Borel functions themselves: their
actual L-infinity classes and exact essential norms are constructed, so no
additional class-existence or representative assumption is required. -/
theorem quadratureFromDensityMoment_boundedFunctions
    (α G : ℝ) (hα : 0 < α) (hG : 0 < G)
    (g : Fin 3 → Spatial.EuclideanSpace3 → ℝ) (hg : ∀ j, Measurable (g j))
    (C : Fin 3 → ℝ) (hC : ∀ j, 0 ≤ C j) (hb : ∀ j y, |g j y| ≤ C j)
    (φ : OneBoson) (hφreal : ∀ᵐ y ∂volume, (φ y).im=0)
    (ζ : Fin 3 → OneBoson) (hζ : Orthonormal ℂ ζ)
    (hζreal : ∀ j, ∀ᵐ y ∂volume, (ζ j y).im=0)
    (hcal : ∀ j, boundedDensityTest (g j) (hg j) (C j) (hb j) φ=
      ((-(1/(2*Real.sqrt G)):ℝ):ℂ) • ζ j)
    (hzero : ∀ j, (∫ y, g j y ∂fieldDensityMeasure φ)=0)
    (χ : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1) (hχnonneg : ∀ t, 0 ≤ χ t)
    (L : ℝ≥0) (hL : LipschitzWith L χ)
    (hone : ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 → χ t=1)
    (hcutoff : ∀ t : ℝ, 1 ≤ t → χ t=0)
    (M : ℝ) (hM : 1 ≤ M) (U : physicalNumberOperator.domain) (hU : ‖U.val‖=1) :
    let V := physicalNumberProfileInput χ hχ M U
    let β := 1-‖V.val‖^2
    let Z := normalizedPhysicalNumberProfileInput χ hχ M U
    0 ≤ β ∧ β ≤ (2/M)*‖physicalNumberPower (1/2) (fiberPhysicalNumberRootInput U)‖^2 ∧
    (β < 1 → ‖Z.val‖=1 ∧ amplify volume (cutoff Sector ⌊M⌋₊) Z.val=Z.val ∧
      ∀ s : ℝ, 0 < s →
      physicalFieldQuadrature ζ Z ≤
        (1+s)/(1-β)*(Real.sqrt (physicalDensityQuadratureMoment α G g hg C hC hb φ U)+
          Real.sqrt 3*(L:ℝ)*‖physicalStrongNumberHalfFamily U‖/M)^2+
        (1+s⁻¹)*G*(∑ j : Fin 3, ‖boundedRealFunctionLinfClass volume (g j) (hg j) (C j) (hb j)‖^2)*(M/α^2)*
          ‖physicalNumberPower (1/2) (fiberPhysicalNumberRootInput Z)‖^2) := by
  let F := fun j : Fin 3 => boundedRealFunctionLinfClass volume (g j) (hg j) (C j) (hb j)
  have hclass (j : Fin 3) : g j =ᵐ[volume] F j :=
    boundedRealFunctionLinfClass_ae volume (g j) (hg j) (C j) (hb j)
  exact quadratureFromDensityMoment α G hα hG g hg C hC hb F hclass φ hφreal ζ hζ hζreal
    hcal hzero χ hχ hχnonneg L hL hone hcutoff M hM U hU

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

/-- source coarse budget calculation, keeping its exact C_star and number
coefficient. The physical master inequality is supplied by the native adapter. -/
theorem coarseDensityQuadrature_scalar
    (α θ M D Dstar RN B β G CF L N Q : ℝ)
    (hα : 0 < α) (hθ : 0 < θ) (hθone : θ ≤ 1)
    (hM : M=θ*α^2) (hMone : 1 ≤ M) (hθα : 1 ≤ θ*α)
    (hD : 0 ≤ D) (hDstar : D ≤ Dstar) (hRN : 0 ≤ RN) (hB : 0 ≤ B)
    (hRNB : RN ≤ B*α) (hβ : 0 ≤ β) (hβhalf : β ≤ 1/2)
    (hG : 0 ≤ G) (hCF : 0 ≤ CF) (hL : 0 ≤ L) (hN : 0 ≤ N)
    (hmaster : Q ≤ (1+Real.sqrt θ)/(1-β)*(Real.sqrt D+Real.sqrt 3*L*RN/M)^2+
      (1+(Real.sqrt θ)⁻¹)*G*CF*(M/α^2)*N) :
    Q ≤ 4*(Real.sqrt Dstar+Real.sqrt 3*L*B)^2+2*G*CF*Real.sqrt θ*N := by
  have hMp : 0 < M := lt_of_lt_of_le zero_lt_one hMone
  have hden : 0 < 1-β := by linarith only [hβhalf]
  have hs : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ
  have hsq := Real.sq_sqrt hθ.le
  have hsone : Real.sqrt θ ≤ 1 := by nlinarith only [hsq,hθone,Real.sqrt_nonneg θ]
  have hθsqrt : θ ≤ Real.sqrt θ := by nlinarith only [hsq,hsone,Real.sqrt_nonneg θ]
  have haM : α ≤ M := by
    have h := mul_le_mul_of_nonneg_left hθα hα.le
    rw [hM]
    nlinarith only [h]
  have hratio : RN/M ≤ B := (div_le_iff₀ hMp).mpr
    (hRNB.trans (mul_le_mul_of_nonneg_left haM hB))
  have hsum : Real.sqrt D+Real.sqrt 3*L*RN/M ≤ Real.sqrt Dstar+Real.sqrt 3*L*B := by
    have hinc := mul_le_mul_of_nonneg_left hratio (mul_nonneg (Real.sqrt_nonneg 3) hL)
    have he : Real.sqrt 3*L*RN/M=(Real.sqrt 3*L)*(RN/M) := by ring
    rw [he]
    exact add_le_add (Real.sqrt_le_sqrt hDstar) hinc
  have hsumpos : 0 ≤ Real.sqrt D+Real.sqrt 3*L*RN/M := by positivity
  have hstarpos : 0 ≤ Real.sqrt Dstar+Real.sqrt 3*L*B := by positivity
  have hsqsum := (sq_le_sq₀ hsumpos hstarpos).mpr hsum
  have hpref : (1+Real.sqrt θ)/(1-β) ≤ 4 := by
    apply (div_le_iff₀ hden).mpr
    nlinarith only [hsone,hβhalf]
  have hfirst := mul_le_mul hpref hsqsum
    (sq_nonneg (Real.sqrt D+Real.sqrt 3*L*RN/M)) (by norm_num : (0:ℝ) ≤ 4)
  have hMR : M/α^2=θ := by rw [hM]; field_simp [ne_of_gt hα]
  have hcoeff : (1+(Real.sqrt θ)⁻¹)*(M/α^2) ≤ 2*Real.sqrt θ := by
    rw [hMR]
    have he : (1+(Real.sqrt θ)⁻¹)*θ=θ+Real.sqrt θ := by
      field_simp [ne_of_gt hs]
      nlinarith only [hsq]
    rw [he]
    linarith only [hθsqrt]
  have hnumber : (1+(Real.sqrt θ)⁻¹)*G*CF*(M/α^2)*N ≤ 2*G*CF*Real.sqrt θ*N := by
    have h := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (mul_nonneg hG hCF) hN)
    convert h using 1 <;> ring
  exact hmaster.trans (add_le_add hfirst hnumber)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace Spatial.Analysis
open Spatial.Bosons

/-- source coarse density quadrature with exact C_star and number coefficient,
on the actual original normalized physical cutoff, without an energy premise. -/
theorem coarseDensityQuadrature
    (α G : ℝ) (hα : 0 < α) (hG : 0 < G)
    (g : Fin 3 → Spatial.EuclideanSpace3 → ℝ) (hg : ∀ j, Measurable (g j))
    (C : Fin 3 → ℝ) (hC : ∀ j, 0 ≤ C j) (hb : ∀ j y, |g j y| ≤ C j)
    (φ : OneBoson) (hφreal : ∀ᵐ y ∂volume, (φ y).im=0)
    (ζ : Fin 3 → OneBoson) (hζ : Orthonormal ℂ ζ)
    (hζreal : ∀ j, ∀ᵐ y ∂volume, (ζ j y).im=0)
    (hcal : ∀ j, boundedDensityTest (g j) (hg j) (C j) (hb j) φ=
      ((-(1/(2*Real.sqrt G)):ℝ):ℂ) • ζ j)
    (hzero : ∀ j, (∫ y, g j y ∂fieldDensityMeasure φ)=0)
    (χ : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1) (hχnonneg : ∀ t, 0 ≤ χ t)
    (L : ℝ≥0) (hL : LipschitzWith L χ)
    (hone : ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 → χ t=1)
    (hcutoff : ∀ t : ℝ, 1 ≤ t → χ t=0)
    (M : ℝ) (hM : 1 ≤ M) (U : physicalNumberOperator.domain) (hU : ‖U.val‖=1)
    (θ Dstar B : ℝ) (hθ : 0 < θ) (hθone : θ ≤ 1) (hMθ : M=θ*α^2) (hθα : 1 ≤ θ*α)
    (hDstar : physicalDensityQuadratureMoment α G g hg C hC hb φ U ≤ Dstar)
    (hRNbound : ‖physicalStrongNumberHalfFamily U‖ ≤ B*α)
    (hβhalf : 1-‖(physicalNumberProfileInput χ hχ M U).val‖^2 ≤ 1/2) :
    let Z := normalizedPhysicalNumberProfileInput χ hχ M U
    physicalFieldQuadrature ζ Z ≤
      4*(Real.sqrt Dstar+Real.sqrt 3*(L:ℝ)*B)^2+
        2*G*(∑ j : Fin 3, ‖boundedRealFunctionLinfClass volume (g j) (hg j) (C j) (hb j)‖^2)*
          Real.sqrt θ*‖physicalNumberPower (1/2) (fiberPhysicalNumberRootInput Z)‖^2 := by
  let Z := normalizedPhysicalNumberProfileInput χ hχ M U
  let β := 1-‖(physicalNumberProfileInput χ hχ M U).val‖^2
  have hm := quadratureFromDensityMoment_boundedFunctions α G hα hG g hg C hC hb φ hφreal
    ζ hζ hζreal hcal hzero χ hχ hχnonneg L hL hone hcutoff M hM U hU
  have hβ : β < 1 := lt_of_le_of_lt hβhalf (by norm_num)
  have hmaster := (hm.2.2 hβ).2.2 (Real.sqrt θ) (Real.sqrt_pos.mpr hθ)
  have hB : 0 ≤ B := (mul_nonneg_iff_of_pos_right hα).mp
    ((norm_nonneg (physicalStrongNumberHalfFamily U)).trans hRNbound)
  exact coarseDensityQuadrature_scalar α θ M
    (physicalDensityQuadratureMoment α G g hg C hC hb φ U) Dstar
    ‖physicalStrongNumberHalfFamily U‖ B β G
    (∑ j : Fin 3, ‖boundedRealFunctionLinfClass volume (g j) (hg j) (C j) (hb j)‖^2)
    (L:ℝ) (‖physicalNumberPower (1/2) (fiberPhysicalNumberRootInput Z)‖^2)
    (physicalFieldQuadrature ζ Z) hα hθ hθone hMθ hM hθα
    (physicalDensityQuadratureMoment_nonneg α G hG.le g hg C hC hb φ U) hDstar
    (norm_nonneg _) hB hRNbound hm.1 hβhalf hG.le
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) L.coe_nonneg (sq_nonneg _) hmaster

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators NNReal
namespace Spatial.Analysis
open Spatial.Bosons

/-- source coarse alternative on the same original translation projection,
with the actual number mean supplying retained mass and no energy premise. -/
theorem coarseTranslationQuadrature
    (χ : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1) (hχnonneg : ∀ t, 0 ≤ χ t)
    (L : ℝ≥0) (hL : LipschitzWith L χ)
    (hone : ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 → χ t=1)
    (hcutoff : ∀ t : ℝ, 1 ≤ t → χ t=0)
    (B Dstar : ℝ) :
    ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧ ∀ α : ℝ, A ≤ α →
      ∀ U : physicalNumberOperator.domain, ‖U.val‖=1 →
      ‖physicalStrongNumberHalfFamily U‖ ≤ B*α →
      α⁻¹^2*‖physicalNumberPower (1/2) (fiberPhysicalNumberRootInput U)‖^2 ≤
        B*α^(-(2:ℝ)/29) →
      pekarTranslationDensityMoment α U ≤ Dstar →
      let Z := normalizedPhysicalNumberProfileInput χ hχ (sharpQuadratureNumberScale α) U
      ‖Z.val‖=1 ∧ (1/4:ℝ)*pekarTranslationFieldForm (fiberPhysicalNumberRootInput Z) ≤
        C+C*Real.sqrt (sharpQuadratureCutoffFraction α)*
          ‖physicalNumberPower (1/2) (fiberPhysicalNumberRootInput Z)‖^2 := by
  obtain ⟨A,hA,hmass⟩ := exists_sharpQuadrature_mass_threshold (2*B)
  let Cstar := 4*(Real.sqrt Dstar+Real.sqrt 3*(L:ℝ)*B)^2
  let K := 2*StrongCoupling.Pekar.fieldTranslationGramConstant*pekarTranslationScoreLinfConstant
  let C := 1+Cstar+K
  have hCs : 0 ≤ Cstar := by dsimp [Cstar]; positivity
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (by norm_num) StrongCoupling.Pekar.fieldTranslationGramConstant_pos.le) pekarTranslationScoreLinfConstant_nonneg
  refine ⟨A,C,hA,by dsimp [C]; linarith,?_⟩
  intro α hα U hU hRN hN hD
  have ha := hA.trans hα
  have hp : 0 < α := lt_of_lt_of_le zero_lt_one ha
  have hθ := sharpQuadratureCutoffFraction_bounds α ha
  have hβ := translationQuadrature_retained_mass χ hχ hone B α ha U hU hN
  have hβhalf := hβ.2.trans (hmass α hα)
  let Z := normalizedPhysicalNumberProfileInput χ hχ (sharpQuadratureNumberScale α) U
  have hne : (physicalNumberProfileInput χ hχ (sharpQuadratureNumberScale α) U).val ≠ 0 := by
    intro hz
    rw [hz,norm_zero,zero_pow (by norm_num : 2 ≠ 0)] at hβhalf
    norm_num at hβhalf
  have hZ : ‖Z.val‖=1 := normalizedPhysicalNumberProfileInput_norm χ hχ _ U hne
  have hq := coarseDensityQuadrature α StrongCoupling.Pekar.fieldTranslationGramConstant hp
    StrongCoupling.Pekar.fieldTranslationGramConstant_pos pekarTranslationScore pekarTranslationScore_measurable
    (fun _ => pekarTranslationScoreNormBound) (fun _ => pekarTranslationScoreNormBound_nonneg)
    pekarTranslationScore_abs_le StrongCoupling.Pekar.centeredField pekarChosenField_real_ae
    pekarComplexTranslationMode pekarComplexTranslationMode_orthonormal
    pekarComplexTranslationMode_real_ae boundedDensityTest_pekarTranslation
    integral_pekarTranslationScore_reference_zero χ hχ hχnonneg L hL hone hcutoff
    (sharpQuadratureNumberScale α) (sharpQuadratureNumberScale_one α ha) U hU
    (sharpQuadratureCutoffFraction α) Dstar B hθ.1 hθ.2 rfl
    (sharpQuadratureCutoffFraction_mul_alpha α ha) hD hRN hβhalf
  have hq' : physicalFieldQuadrature pekarComplexTranslationMode Z ≤
      Cstar+K*Real.sqrt (sharpQuadratureCutoffFraction α)*
        ‖physicalNumberPower (1/2) (fiberPhysicalNumberRootInput Z)‖^2 := hq
  refine ⟨hZ,?_⟩
  rw [←physicalFieldQuadrature_pekarTranslation]
  have hh : 0 ≤ Real.sqrt (sharpQuadratureCutoffFraction α)*
      ‖physicalNumberPower (1/2) (fiberPhysicalNumberRootInput Z)‖^2 := by positivity
  have hc : K ≤ C := by dsimp [C]; linarith
  have hs : Cstar ≤ C := by dsimp [C]; linarith
  have he := mul_le_mul_of_nonneg_right hc hh
  nlinarith only [hq',hs,he]

end Spatial.Analysis

end
end

section

noncomputable section
open Filter
open scoped Topology
namespace Spatial.Analysis

/-- The revised cutoff is admissible for electron comparison, and its IMS
error scale is no larger than alpha^-2. -/
lemma coarseCutoff_number_scale_bounds (α : ℝ) (ha : 1 ≤ α) :
    α⁻¹^2 ≤ sharpQuadratureCutoffFraction α ∧
    (sharpQuadratureNumberScale α)⁻¹^2 ≤ α⁻¹^2 := by
  have hp : 0 < α := lt_of_lt_of_le zero_lt_one ha
  have hi0 : 0 ≤ α⁻¹ := inv_nonneg.mpr hp.le
  have hi1 : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
  have hiθ : α⁻¹ ≤ sharpQuadratureCutoffFraction α :=
    (inv_le_iff_one_le_mul₀ hp).mpr (sharpQuadratureCutoffFraction_mul_alpha α ha)
  have hαM : α ≤ sharpQuadratureNumberScale α := by
    rw [sharpQuadratureNumberScale_eq_rpow α ha]
    have h := Real.rpow_le_rpow_of_exponent_le ha (by norm_num : (1:ℝ) ≤ (57:ℝ)/29)
    simpa only [Real.rpow_one] using h
  have hMp : 0 < sharpQuadratureNumberScale α := hp.trans_le hαM
  have hInv : (sharpQuadratureNumberScale α)⁻¹ ≤ α⁻¹ := (inv_le_inv₀ hMp hp).mpr hαM
  refine ⟨?_,pow_le_pow_left₀ (inv_nonneg.mpr hMp.le) hInv 2⟩
  nlinarith only [hi0,hi1,hiθ,mul_nonneg hi0 (sub_nonneg.mpr hi1)]

/-- A uniform coupling threshold for any prescribed positive electron cutoff. -/
theorem exists_coarseCutoff_threshold (θ0 : ℝ) (hθ0 : 0 < θ0) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ α : ℝ, A ≤ α → sharpQuadratureCutoffFraction α ≤ θ0 := by
  have hlim : Tendsto sharpQuadratureCutoffFraction atTop (𝓝 0) := by
    change Tendsto (fun α : ℝ => α^(-(1:ℝ)/29)) atTop (𝓝 0)
    simpa only [neg_div] using
      tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < (1:ℝ)/29)
  obtain ⟨a,ha⟩ := eventually_atTop.1 ((tendsto_order.mp hlim).2 θ0 hθ0)
  refine ⟨max 1 a,le_max_left _ _,?_⟩
  intro α hα
  exact (ha α ((le_max_right _ _).trans hα)).le

end Spatial.Analysis

end
end
