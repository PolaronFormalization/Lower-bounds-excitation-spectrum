import ExcitationLowerBound.Comparison.FluctuationNumberCutoff
import ExcitationLowerBound.Ground.Displacement.CoarseShiftedPreparation
import ExcitationLowerBound.Ground.Displacement.PekarTranslationDensityMoment
import ExcitationLowerBound.Ground.Quadrature.CoarseCutoffRates
import ExcitationLowerBound.Ground.Quadrature.DensityQuadratureDensityBound
import ExcitationLowerBound.Ground.Quadrature.RelativeBottomCutoffEnergy
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Hessian.Covariance
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Basic

/-!
# Translation Mode Constraint
-/

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Source original density-moment hypothesis, transported through the same
original Born law and actual strong Weyl image, with exact Gram/alpha factors. -/
theorem pekarTranslationDensityMoment_sharp_of_original_score (α Cd : ℝ) (ha : 1 ≤ α)
    (N : ℕ) (Ψ : ElectronPhononSpace) (U : physicalNumberOperator.domain)
    (hImage : (constantWeylNumberInput ((α:ℂ) • StrongCoupling.Pekar.centeredField) U).val=Ψ)
    (hcut : (cutoff Sector N).compLp Ψ=Ψ)
    (hscore : (∫ c, jointConfigurationScoreSquared α c ∂jointConfigurationMeasure Ψ) ≤
      3/(4*StrongCoupling.Pekar.fieldTranslationGramConstant*α^2)+Cd*α^(-(2:ℝ)-1/29)) :
    pekarTranslationDensityMoment α U ≤ 3/4+
      (StrongCoupling.Pekar.fieldTranslationGramConstant*Cd)*α^(-(1:ℝ)/29) := by
  have hp : 0 < α := lt_of_lt_of_le zero_lt_one ha
  have hcutU : (cutoff Sector N).compLp
      (constantWeylNumberInput ((α:ℂ) • StrongCoupling.Pekar.centeredField) U).val=
      (constantWeylNumberInput ((α:ℂ) • StrongCoupling.Pekar.centeredField) U).val := by rw [hImage]; exact hcut
  rw [pekarTranslationDensityMoment_born α N U hcutU,hImage]
  have h := mul_le_mul_of_nonneg_left hscore
    (mul_nonneg StrongCoupling.Pekar.fieldTranslationGramConstant_pos.le (sq_nonneg α))
  have hpower : α^2*α^(-(2:ℝ)-1/29)=α^(-(1:ℝ)/29) := by
    calc
      _ = α^((2:ℝ)+(-(2:ℝ)-1/29)) := by rw [Real.rpow_add hp,Real.rpow_two]
      _ = _ := by congr 1; ring
  have hconstant : StrongCoupling.Pekar.fieldTranslationGramConstant*α^2*
      (3/(4*StrongCoupling.Pekar.fieldTranslationGramConstant*α^2))=3/4 := by
    field_simp [hp.ne',StrongCoupling.Pekar.fieldTranslationGramConstant_pos.ne']
  have he : StrongCoupling.Pekar.fieldTranslationGramConstant*α^2*
      (3/(4*StrongCoupling.Pekar.fieldTranslationGramConstant*α^2)+Cd*α^(-(2:ℝ)-1/29))=
      3/4+(StrongCoupling.Pekar.fieldTranslationGramConstant*Cd)*α^(-(1:ℝ)/29) := by
    rw [mul_add,hconstant]
    have hf : StrongCoupling.Pekar.fieldTranslationGramConstant*α^2*(Cd*α^(-(2:ℝ)-1/29))=
        (StrongCoupling.Pekar.fieldTranslationGramConstant*Cd)*(α^2*α^(-(2:ℝ)-1/29)) := by ring
    rw [hf,hpower]
  exact h.trans_eq he

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

/-- Scalar bound for the density term, uniform over the observable and cutoff losses. -/
theorem sharpDensityQuadrature_budget (Cr Cb K : ℝ) (hCr : 0 ≤ Cr) (hCb : 0 ≤ Cb) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x D e β : ℝ), 0 ≤ x → x ≤ 1 → 0 ≤ D →
      D ≤ 3/4+Cr*x → 0 ≤ e → e ≤ K*x → 0 ≤ β → β ≤ 1/2 → β ≤ Cb*x →
      (1+x)/(1-β)*(Real.sqrt D+e)^2 ≤ 3/4+C*x := by
  let V := Cr+2*Real.sqrt (3/4+Cr)*K+K^2
  let P := 1+4*Cb
  let C := V+P*(3/4+V)+1
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro x D e β hx hxone hD hDupper he heupper hβ hβhalf hβupper
  have hden : 0 < 1-β := by linarith only [hβhalf]
  have hx2 : x^2 ≤ x := by nlinarith only [hx,hxone]
  have hDbound : D ≤ 3/4+Cr := hDupper.trans (by nlinarith only [mul_le_mul_of_nonneg_left hxone hCr])
  have hroot : Real.sqrt D ≤ Real.sqrt (3/4+Cr) := Real.sqrt_le_sqrt hDbound
  have he2 : e^2 ≤ K^2*x := by
    have hh := (sq_le_sq₀ he (mul_nonneg hK hx)).mpr heupper
    have hs := mul_le_mul_of_nonneg_left hx2 (sq_nonneg K)
    nlinarith only [hh,hs]
  have hcross : 2*Real.sqrt D*e ≤ 2*Real.sqrt (3/4+Cr)*K*x := by
    have hh := mul_le_mul hroot heupper he (Real.sqrt_nonneg (3/4+Cr))
    nlinarith only [hh]
  have hsquare : (Real.sqrt D+e)^2 ≤ 3/4+V*x := by
    have hrootSq := Real.sq_sqrt hD
    dsimp only [V]
    nlinarith only [hDupper,hrootSq,he2,hcross]
  have hinv : 1/(1-β) ≤ 1+2*β := by
    apply (div_le_iff₀ hden).mpr
    have hh := mul_le_mul_of_nonneg_left hβhalf hβ
    nlinarith only [hh]
  have hpre : (1+x)/(1-β) ≤ 1+P*x := by
    have hh := mul_le_mul_of_nonneg_left hinv (by linarith only [hx] : 0 ≤ 1+x)
    have hprod := mul_le_mul_of_nonneg_right hxone hβ
    have heq : (1+x)/(1-β)=(1+x)*(1/(1-β)) := by ring
    rw [heq]
    dsimp only [P]
    nlinarith only [hh,hprod,hβupper]
  have hproduct := mul_le_mul hpre hsquare (sq_nonneg (Real.sqrt D+e)) (by positivity : 0 ≤ 1+P*x)
  have herr := mul_le_mul_of_nonneg_left hx2 (mul_nonneg hP hV)
  have hfinal : (1+P*x)*(3/4+V*x) ≤ 3/4+C*x := by
    dsimp only [C]
    nlinarith only [herr,hx]
  exact hproduct.trans hfinal

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

/-- The threshold and constants in the quadrature estimate are uniform
over the moment, number, lost mass and quadrature values. -/
theorem sharpDensityQuadrature_scalar (Cr Cb B L : ℝ)
    (hCr : 0 ≤ Cr) (hCb : 0 ≤ Cb) (hB : 0 ≤ B) (hL : 0 ≤ L) :
    ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧ ∀ α : ℝ, A ≤ α →
      ∀ (D RN β G CF N Q : ℝ), 0 ≤ D → D ≤ 3/4+Cr*α^(-(1:ℝ)/29) →
      0 ≤ RN → RN ≤ B*α → 0 ≤ β → β ≤ Cb*α^(-(1:ℝ)/29) →
      0 ≤ G → 0 ≤ CF → 0 ≤ N →
      Q ≤ (1+sharpQuadratureErrorRate α)/(1-β)*
        (Real.sqrt D+Real.sqrt 3*L*RN/sharpQuadratureNumberScale α)^2+
        (1+(sharpQuadratureErrorRate α)⁻¹)*G*CF*(sharpQuadratureNumberScale α/α^2)*N →
      Q ≤ 3/4+C*sharpQuadratureErrorRate α+2*G*CF*sharpQuadratureErrorRate α*N := by
  let K := Real.sqrt 3*L*B
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  obtain ⟨C,hC,hbudget⟩ := sharpDensityQuadrature_budget Cr Cb K hCr hCb hK
  obtain ⟨A,hA,hmass⟩ := exists_sharpQuadrature_mass_threshold Cb
  refine ⟨A,C,hA,hC,?_⟩
  intro α hα D RN β G CF N Q hD hDupper hRN hRNB hβ hβupper hG hCF hN hmaster
  have ha : 1 ≤ α := hA.trans hα
  have hp : 0 < α := lt_of_lt_of_le zero_lt_one ha
  let x := sharpQuadratureErrorRate α
  let M := sharpQuadratureNumberScale α
  let e := Real.sqrt 3*L*RN/M
  have hx := sharpQuadratureErrorRate_bounds α ha
  have hxp : 0 < x := hx.1
  have hxone : x ≤ 1 := hx.2
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (sharpQuadratureNumberScale_one α ha)
  have hrates := sharpQuadrature_faster_rates α ha
  have hDx : D ≤ 3/4+Cr*x :=
    hDupper.trans (by have h := mul_le_mul_of_nonneg_left hrates.1 hCr; linarith only [h])
  have hβx : β ≤ Cb*x := hβupper.trans (mul_le_mul_of_nonneg_left hrates.1 hCb)
  have hβhalf : β ≤ 1/2 := hβupper.trans (hmass α hα)
  have hratio : RN/M ≤ B*α^(-(28:ℝ)/29) := by
    have h := div_le_div_of_nonneg_right hRNB hMpos.le
    have heq : (B*α)/M=B*(α/M) := by ring
    rw [heq,sharpQuadratureNumberScale_ratio α ha] at h
    exact h
  have he : 0 ≤ e := by dsimp only [e]; positivity
  have heK : e ≤ K*x := by
    have h₁ := mul_le_mul_of_nonneg_left hratio (mul_nonneg (Real.sqrt_nonneg 3) hL)
    have h₂ := mul_le_mul_of_nonneg_left hrates.2 hK
    have heq : e=(Real.sqrt 3*L)*(RN/M) := by dsimp only [e]; ring
    rw [heq]
    exact h₁.trans (by dsimp only [K] at h₂; nlinarith only [h₂])
  have hfirst := hbudget x D e β hx.1.le hx.2 hD hDx he heK hβ hβhalf hβx
  have hMratio : M/α^2=x^2 := by
    have hs := Real.sq_sqrt (sharpQuadratureCutoffFraction_bounds α ha).1.le
    rw [sharpQuadratureCutoffFraction_sqrt α ha] at hs
    calc
      _ = sharpQuadratureCutoffFraction α := by
        dsimp only [M,sharpQuadratureNumberScale]
        field_simp [ne_of_gt hp]
      _ = _ := hs.symm
  have hcoeff : (1+x⁻¹)*(M/α^2) ≤ 2*x := by
    rw [hMratio]
    have heq : (1+x⁻¹)*x^2=x^2+x := by field_simp [ne_of_gt hxp]
    rw [heq]
    nlinarith only [hxp,hxone]
  have hnumber : (1+x⁻¹)*G*CF*(M/α^2)*N ≤ 2*G*CF*x*N := by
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

/-- The normalized physical cutoff satisfies the density quadrature bound
with θ = α^(-1/29) and error α^(-1/58), without an energy premise. -/
theorem sharpDensityQuadrature (G : ℝ) (hG : 0 < G)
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
    (Cr Cb B : ℝ) (hCr : 0 ≤ Cr) (hCb : 0 ≤ Cb) (hB : 0 ≤ B) :
    ∃ A E : ℝ, 1 ≤ A ∧ 0 < E ∧ ∀ α : ℝ, A ≤ α →
      ∀ U : physicalNumberOperator.domain, ‖U.val‖=1 →
      physicalDensityQuadratureMoment α G g hg C hC hb φ U ≤ 3/4+Cr*α^(-(1:ℝ)/29) →
      ‖physicalStrongNumberHalfFamily U‖ ≤ B*α →
      1-‖(physicalNumberProfileInput χ hχ (sharpQuadratureNumberScale α) U).val‖^2 ≤
        Cb*α^(-(1:ℝ)/29) →
      let Z := normalizedPhysicalNumberProfileInput χ hχ (sharpQuadratureNumberScale α) U
      physicalFieldQuadrature ζ Z ≤ 3/4+E*α^(-(1:ℝ)/58)+
        2*G*(∑ j : Fin 3, ‖boundedRealFunctionLinfClass volume (g j) (hg j) (C j) (hb j)‖^2)*
          α^(-(1:ℝ)/58)*‖physicalNumberPower (1/2) (fiberPhysicalNumberRootInput Z)‖^2 := by
  obtain ⟨A,E,hA,hE,hscalar⟩ := sharpDensityQuadrature_scalar Cr Cb B (L:ℝ) hCr hCb hB L.coe_nonneg
  obtain ⟨Ab,hAb,hmass⟩ := exists_sharpQuadrature_mass_threshold Cb
  refine ⟨max A Ab,E,hA.trans (le_max_left _ _),hE,?_⟩
  intro α hα U hU hD hRN hβupper
  have ha : 1 ≤ α := hA.trans ((le_max_left _ _).trans hα)
  have hp : 0 < α := lt_of_lt_of_le zero_lt_one ha
  let M := sharpQuadratureNumberScale α
  let β := 1-‖(physicalNumberProfileInput χ hχ M U).val‖^2
  let Z := normalizedPhysicalNumberProfileInput χ hχ M U
  have hM : 1 ≤ M := sharpQuadratureNumberScale_one α ha
  have hm := quadratureFromDensityMoment_boundedFunctions α G hp hG g hg C hC hb φ hφreal
    ζ hζ hζreal hcal hzero χ hχ hχnonneg L hL hone hcutoff M hM U hU
  have hβhalf : β ≤ 1/2 := hβupper.trans (hmass α ((le_max_right _ _).trans hα))
  have hβ : β < 1 := lt_of_le_of_lt hβhalf (by norm_num)
  have hmaster := (hm.2.2 hβ).2.2 (sharpQuadratureErrorRate α) (sharpQuadratureErrorRate_bounds α ha).1
  exact hscalar α ((le_max_left _ _).trans hα)
    (physicalDensityQuadratureMoment α G g hg C hC hb φ U) ‖physicalStrongNumberHalfFamily U‖ β G
    (∑ j : Fin 3, ‖boundedRealFunctionLinfClass volume (g j) (hg j) (C j) (hb j)‖^2)
    (‖physicalNumberPower (1/2) (fiberPhysicalNumberRootInput Z)‖^2) (physicalFieldQuadrature ζ Z)
    (physicalDensityQuadratureMoment_nonneg α G hG.le g hg C hC hb φ U) hD
    (norm_nonneg _) hRN hm.1 hβupper hG.le (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _) hmaster

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators NNReal
namespace Spatial.Analysis
open Spatial.Bosons

/-- The translation projection is controlled by the quadrature estimate
for the normalized derivatives of the Pekar field, uniformly in the input state. -/
theorem sharpTranslationQuadrature
    (χ : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1) (hχnonneg : ∀ t, 0 ≤ χ t)
    (L : ℝ≥0) (hL : LipschitzWith L χ)
    (hone : ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 → χ t=1)
    (hcutoff : ∀ t : ℝ, 1 ≤ t → χ t=0)
    (B Cd : ℝ) (hB : 0 ≤ B) (hCd : 0 ≤ Cd) :
    ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧ ∀ α : ℝ, A ≤ α →
      ∀ U : physicalNumberOperator.domain, ‖U.val‖=1 →
      ‖physicalStrongNumberHalfFamily U‖ ≤ B*α →
      α⁻¹^2*‖physicalNumberPower (1/2) (fiberPhysicalNumberRootInput U)‖^2 ≤
        B*α^(-(2:ℝ)/29) →
      pekarTranslationDensityMoment α U ≤ 3/4+Cd*α^(-(1:ℝ)/29) →
      let Z := normalizedPhysicalNumberProfileInput χ hχ (sharpQuadratureNumberScale α) U
      ‖Z.val‖=1 ∧ (1/4:ℝ)*pekarTranslationFieldForm (fiberPhysicalNumberRootInput Z) ≤
        3/4+C*α^(-(1:ℝ)/58)*‖physicalStrongNumberHalfFamily Z‖^2 := by
  obtain ⟨A,E,hA,hE,hsharp⟩ := sharpDensityQuadrature
    StrongCoupling.Pekar.fieldTranslationGramConstant StrongCoupling.Pekar.fieldTranslationGramConstant_pos
    pekarTranslationScore pekarTranslationScore_measurable (fun _ => pekarTranslationScoreNormBound)
    (fun _ => pekarTranslationScoreNormBound_nonneg) pekarTranslationScore_abs_le
    StrongCoupling.Pekar.centeredField pekarChosenField_real_ae pekarComplexTranslationMode
    pekarComplexTranslationMode_orthonormal pekarComplexTranslationMode_real_ae
    boundedDensityTest_pekarTranslation integral_pekarTranslationScore_reference_zero
    χ hχ hχnonneg L hL hone hcutoff Cd (2*B) B hCd (by positivity) hB
  obtain ⟨Ab,hAb,hmass⟩ := exists_sharpQuadrature_mass_threshold (2*B)
  let K := 2*StrongCoupling.Pekar.fieldTranslationGramConstant*pekarTranslationScoreLinfConstant
  let C := E+K
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (by norm_num) StrongCoupling.Pekar.fieldTranslationGramConstant_pos.le) pekarTranslationScoreLinfConstant_nonneg
  refine ⟨max A Ab,C,hA.trans (le_max_left _ _),by dsimp [C]; linarith,?_⟩
  intro α hα U hU hRN hN hD
  have ha : 1 ≤ α := hA.trans ((le_max_left _ _).trans hα)
  have hβ := translationQuadrature_retained_mass χ hχ hone B α ha U hU hN
  have hβhalf := hβ.2.trans (hmass α ((le_max_right _ _).trans hα))
  let Z := normalizedPhysicalNumberProfileInput χ hχ (sharpQuadratureNumberScale α) U
  have hne : (physicalNumberProfileInput χ hχ (sharpQuadratureNumberScale α) U).val ≠ 0 := by
    intro hz
    rw [hz,norm_zero,zero_pow (by norm_num : 2 ≠ 0)] at hβhalf
    norm_num at hβhalf
  have hZ : ‖Z.val‖=1 := normalizedPhysicalNumberProfileInput_norm χ hχ _ U hne
  have hq := hsharp α ((le_max_left _ _).trans hα) U hU hD hRN hβ.2
  have hnorm := physicalStrongNumberHalfFamily_norm_sq Z
  rw [hZ,one_pow] at hnorm
  have hx := (sharpQuadratureErrorRate_bounds α ha).1
  change 0 < α^(-(1:ℝ)/58) at hx
  have hq' : physicalFieldQuadrature pekarComplexTranslationMode Z ≤
      3/4+E*α^(-(1:ℝ)/58)+K*α^(-(1:ℝ)/58)*
        ‖physicalNumberPower (1/2) (fiberPhysicalNumberRootInput Z)‖^2 := hq
  refine ⟨hZ,?_⟩
  rw [←physicalFieldQuadrature_pekarTranslation]
  calc
    _ ≤ _ := hq'
    _ ≤ 3/4+C*α^(-(1:ℝ)/58)*‖physicalStrongNumberHalfFamily Z‖^2 := by
      rw [hnorm]
      dsimp [C]
      have he := mul_nonneg (mul_nonneg hE.le hx.le)
        (sq_nonneg ‖physicalNumberPower (1/2) (fiberPhysicalNumberRootInput Z)‖)
      have hk := mul_nonneg hK hx.le
      nlinarith only [he,hk]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- The Born score estimate controls the translation modes after the Weyl
shift and normalized cutoff. Both number domains use the same physical vector. -/
theorem translationModeConstraint (C0 D lam Cd : ℝ) (hC0 : 0 < C0) (hD : 0 < D)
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
      let w := pekarDisplacedFormInput α Ψ
      let X := numberProfileFormInput smoothNumberPartitionFirst smoothNumberPartitionFirst_abs_le
        (sharpQuadratureNumberScale α) w
      let z := normalizedNumberProfileFormInput smoothNumberPartitionFirst smoothNumberPartitionFirst_abs_le
        (sharpQuadratureNumberScale α) w
      X.val ≠ 0 ∧ ‖z.val‖=1 ∧
      (cutoff Sector ⌊sharpQuadratureCutoffFraction α*α^2⌋₊).compLp z.val=z.val ∧
      (1/4:ℝ)*pekarTranslationFieldForm (uniformRootInput z) ≤
        3/4+C*α^(-(1:ℝ)/58)*‖freeFormNumberMap z‖^2 := by
  obtain ⟨B,hB,hinputs⟩ := centeredCondensation_cutoff_inputs C0 D lam hC0 hD hlam hcap
  obtain ⟨Lχ,Lη,hLχ,hLη⟩ := exists_smoothNumberPartition_lipschitz
  let χ := smoothNumberPartitionFirst
  let hχ := smoothNumberPartitionFirst_abs_le
  have hone : ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 → χ t=1 := fun t _ ht => (smoothNumberPartition_below t ht).1
  obtain ⟨A,C,hA,hC,hquad⟩ := sharpTranslationQuadrature χ hχ smoothNumberPartitionFirst_nonneg
    Lχ hLχ hone smoothNumberPartition_above B (StrongCoupling.Pekar.fieldTranslationGramConstant*Cd)
    hB.le (mul_nonneg StrongCoupling.Pekar.fieldTranslationGramConstant_pos.le hCd)
  refine ⟨A,C,hA,hC,?_⟩
  intro α ha hlarge Ψ hΨ hcut henergy hP hscore
  dsimp only
  have hp : 0 < α := lt_of_lt_of_le zero_lt_one ha
  obtain ⟨U,hUw,hwnorm,hkin,hfree,hmean,hQ⟩ := hinputs α ha Ψ hΨ hcut henergy hP
  let w := pekarDisplacedFormInput α Ψ
  let M := sharpQuadratureNumberScale α
  let X := numberProfileFormInput χ hχ M w
  let z := normalizedNumberProfileFormInput χ hχ M w
  let Z := normalizedPhysicalNumberProfileInput χ hχ M U
  have hUnorm : ‖U.val‖=1 := (congrArg norm hUw).trans hwnorm
  have hRN : ‖physicalStrongNumberHalfFamily U‖ ≤ B*α := by
    rw [physicalStrongNumberHalfFamily_norm_eq_freeFormNumberMap w U hUw]
    exact hfree
  have hmeanU : α⁻¹^2*‖physicalNumberPower (1/2) (fiberPhysicalNumberRootInput U)‖^2 ≤ B*α^(-(2:ℝ)/29) := by
    rw [densityObservable_numberRoot_value w U hUw]
    exact hmean
  have hImage : (constantWeylNumberInput ((α:ℂ) • StrongCoupling.Pekar.centeredField) U).val=Ψ.val := by
    change fiberWeylUnitary (fun _ => (α:ℂ) • StrongCoupling.Pekar.centeredField) stronglyMeasurable_const U.val=Ψ.val
    rw [hUw]
    change (constantWeylFormInput ((α:ℂ) • StrongCoupling.Pekar.centeredField) (pekarDisplacedFormInput α Ψ)).val=Ψ.val
    rw [pekarDisplacedFormInput_inverse]
  have hDensity := pekarTranslationDensityMoment_sharp_of_original_score α Cd ha
    ⌊C0*α^2⌋₊ Ψ.val U hImage hcut hscore
  obtain ⟨hZnorm,hZquad⟩ := hquad α hlarge U hUnorm hRN hmeanU hDensity
  have hne : (physicalNumberProfileInput χ hχ M U).val ≠ 0 := by
    intro hx
    have hz : Z.val=0 := by
      change ((‖(physicalNumberProfileInput χ hχ M U).val‖⁻¹:ℝ):ℂ) •
        (physicalNumberProfileInput χ hχ M U).val=0
      rw [hx,smul_zero]
    rw [hz,norm_zero] at hZnorm
    norm_num at hZnorm
  have hXvalue : X.val=(physicalNumberProfileInput χ hχ M U).val :=
    congrArg (amplify volume (numberProfileMultiplier χ hχ M)) hUw.symm
  have hXne : X.val ≠ 0 := fun hx => hne (hXvalue.symm.trans hx)
  have hzvalue : z.val=Z.val := normalizedNumberProfileFormInput_value χ hχ M w U hUw.symm
  have hznorm : ‖z.val‖=1 := (congrArg norm hzvalue).trans hZnorm
  have hcutz : (cutoff Sector ⌊sharpQuadratureCutoffFraction α*α^2⌋₊).compLp z.val=z.val := by
    change (cutoff Sector ⌊M⌋₊).compLp z.val=z.val
    rw [hzvalue]
    exact normalizedPhysicalNumberProfileInput_cutoff χ hχ M
      (lt_of_lt_of_le zero_lt_one (sharpQuadratureNumberScale_one α ha)) smoothNumberPartition_above U
  have hroot : fiberPhysicalNumberRootInput Z=uniformRootInput z := by
    apply Subtype.ext
    rw [fiberPhysicalNumberRootInput_value,uniformRootInput_val,freeFormDomainInclusion_apply]
    exact hzvalue.symm
  have hgraph := physicalStrongNumberHalfFamily_norm_eq_freeFormNumberMap z Z hzvalue.symm
  have hquadrature : (1/4:ℝ)*pekarTranslationFieldForm (uniformRootInput z) ≤
      3/4+C*α^(-(1:ℝ)/58)*‖freeFormNumberMap z‖^2 := by
    rw [← hroot,← hgraph]
    exact hZquad
  exact ⟨hXne,hznorm,hcutz,hquadrature⟩

end Spatial.Analysis

end
end
