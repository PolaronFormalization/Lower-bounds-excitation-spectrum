import ExcitationLowerBound.Ground.Displacement.InverseFourthSpatialTail
import ExcitationLowerBound.Ground.Displacement.PekarTranslationDensityMoment
import StrongCoupling.Spatial.Basic

/-!
# Density Quadrature Density Bound
-/

section

noncomputable section
open Filter
open scoped Topology
namespace Spatial.Analysis

/-- Fraction of the unscaled number budget retained by the sharp cutoff. -/
def sharpQuadratureCutoffFraction (α : ℝ) : ℝ := α^(-(1:ℝ)/29)
/-- Unscaled number cutoff M = θ α². -/
def sharpQuadratureNumberScale (α : ℝ) : ℝ := sharpQuadratureCutoffFraction α*α^2
/-- Square root of the cutoff fraction in the sharp comparison. -/
def sharpQuadratureErrorRate (α : ℝ) : ℝ := α^(-(1:ℝ)/58)

lemma sharpQuadratureCutoffFraction_bounds (α : ℝ) (ha : 1 ≤ α) :
    0 < sharpQuadratureCutoffFraction α ∧ sharpQuadratureCutoffFraction α ≤ 1 := by
  exact ⟨Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one ha) _,
    Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num)⟩

lemma sharpQuadratureErrorRate_bounds (α : ℝ) (ha : 1 ≤ α) :
    0 < sharpQuadratureErrorRate α ∧ sharpQuadratureErrorRate α ≤ 1 := by
  exact ⟨Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one ha) _,
    Real.rpow_le_one_of_one_le_of_nonpos ha (by norm_num)⟩

lemma sharpQuadratureNumberScale_eq_rpow (α : ℝ) (ha : 1 ≤ α) :
    sharpQuadratureNumberScale α=α^((57:ℝ)/29) := by
  have hp : 0 < α := lt_of_lt_of_le zero_lt_one ha
  unfold sharpQuadratureNumberScale sharpQuadratureCutoffFraction
  rw [← Real.rpow_natCast,← Real.rpow_add hp]
  congr 1
  norm_num

lemma sharpQuadratureNumberScale_one (α : ℝ) (ha : 1 ≤ α) :
    1 ≤ sharpQuadratureNumberScale α := by
  rw [sharpQuadratureNumberScale_eq_rpow α ha]
  exact Real.one_le_rpow ha (by norm_num)

lemma sharpQuadratureCutoffFraction_sqrt (α : ℝ) (ha : 1 ≤ α) :
    Real.sqrt (sharpQuadratureCutoffFraction α)=sharpQuadratureErrorRate α := by
  unfold sharpQuadratureCutoffFraction sharpQuadratureErrorRate
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul (by linarith : 0 ≤ α)]
  congr 1
  norm_num

lemma sharpQuadratureNumberScale_ratio (α : ℝ) (ha : 1 ≤ α) :
    α/sharpQuadratureNumberScale α=α^(-(28:ℝ)/29) := by
  have hp : 0 < α := lt_of_lt_of_le zero_lt_one ha
  calc
    _ = α^(1:ℝ)/α^((57:ℝ)/29) := by rw [sharpQuadratureNumberScale_eq_rpow α ha,Real.rpow_one]
    _ = α^((1:ℝ)-(57:ℝ)/29) := (Real.rpow_sub hp _ _).symm
    _ = _ := by congr 1; norm_num

/-- Both the lost mass and the number-scale ratio are bounded by √θ. -/
lemma sharpQuadrature_faster_rates (α : ℝ) (ha : 1 ≤ α) :
    α^(-(1:ℝ)/29) ≤ sharpQuadratureErrorRate α ∧
    α^(-(28:ℝ)/29) ≤ sharpQuadratureErrorRate α := by
  exact ⟨Real.rpow_le_rpow_of_exponent_le ha (by norm_num),
    Real.rpow_le_rpow_of_exponent_le ha (by norm_num)⟩

/-- A uniform coupling threshold for the retained-mass estimate. -/
theorem exists_sharpQuadrature_mass_threshold (Cb : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ α : ℝ, A ≤ α → Cb*α^(-(1:ℝ)/29) ≤ 1/2 := by
  have ht : Tendsto (fun α : ℝ => Cb*α^(-(1:ℝ)/29)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < (1:ℝ)/29)).const_mul Cb
    simpa only [neg_div,mul_zero] using h
  obtain ⟨a,ha⟩ := eventually_atTop.1 ((tendsto_order.mp ht).2 (1/2:ℝ) (by norm_num))
  refine ⟨max 1 a,le_max_left _ _,?_⟩
  intro α hα
  exact (ha α ((le_max_right _ _).trans hα)).le

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons

/-- The number mean controls the lost mass with exponent 2/29 − 1/29 = 1/29. -/
theorem translationQuadrature_retained_mass (χ : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1)
    (hone : ∀ t : ℝ, 0 ≤ t → t ≤ 1/2 → χ t=1)
    (B α : ℝ) (ha : 1 ≤ α) (U : physicalNumberOperator.domain) (hU : ‖U.val‖=1)
    (hN : α⁻¹^2*‖physicalNumberPower (1/2) (fiberPhysicalNumberRootInput U)‖^2 ≤
      B*α^(-(2:ℝ)/29)) :
    0 ≤ 1-‖(physicalNumberProfileInput χ hχ (sharpQuadratureNumberScale α) U).val‖^2 ∧
    1-‖(physicalNumberProfileInput χ hχ (sharpQuadratureNumberScale α) U).val‖^2 ≤
      (2*B)*α^(-(1:ℝ)/29) := by
  have hp : 0 < α := lt_of_lt_of_le zero_lt_one ha
  have hM := sharpQuadratureNumberScale_one α ha
  have hMp : 0 < sharpQuadratureNumberScale α := lt_of_lt_of_le zero_lt_one hM
  have hmass := physicalNumberProfile_retained_norm_bound χ hχ _ hMp hone U hU
  have hN' : ‖physicalNumberPower (1/2) (fiberPhysicalNumberRootInput U)‖^2 ≤
      α^2*(B*α^(-(2:ℝ)/29)) := by
    have h := mul_le_mul_of_nonneg_left hN (sq_nonneg α)
    have hc : α^2*α⁻¹^2=1 := by field_simp
    rw [←mul_assoc,hc,one_mul] at h
    exact h
  refine ⟨hmass.1,hmass.2.trans ?_⟩
  calc
    _ ≤ (2/sharpQuadratureNumberScale α)*(α^2*(B*α^(-(2:ℝ)/29))) :=
      mul_le_mul_of_nonneg_left hN' (by positivity)
    _ = (2*B)*α^(-(1:ℝ)/29) := by
      rw [sharpQuadratureNumberScale_eq_rpow α ha]
      have hr : α^2*α^(-(2:ℝ)/29)/α^((57:ℝ)/29)=α^(-(1:ℝ)/29) := by
        rw [←Real.rpow_natCast,←Real.rpow_add hp,←Real.rpow_sub hp]
        congr 1
        norm_num
      calc
        _ = (2*B)*(α^2*α^(-(2:ℝ)/29)/α^((57:ℝ)/29)) := by ring
        _ = _ := by rw [hr]

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis

lemma sharpQuadratureCutoffFraction_mul_alpha (α : ℝ) (ha : 1 ≤ α) :
    1 ≤ sharpQuadratureCutoffFraction α*α := by
  have hp : 0 < α := lt_of_lt_of_le zero_lt_one ha
  have he : sharpQuadratureCutoffFraction α*α=α^((28:ℝ)/29) := by
    unfold sharpQuadratureCutoffFraction
    calc
      _ = α^(-(1:ℝ)/29)*α^(1:ℝ) := by rw [Real.rpow_one]
      _ = α^((-(1:ℝ)/29)+1) := (Real.rpow_add hp _ _).symm
      _ = _ := by congr 1; norm_num
  rw [he]
  exact Real.one_le_rpow ha (by norm_num)

end Spatial.Analysis

end
end

section

noncomputable section
open scoped BigOperators
namespace Spatial.Analysis

/-- Native finite Hilbert direct-sum norm under a common complex scalar. -/
theorem sqrt_sum_norm_sq_smul {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [NormedSpace ℂ H] (c : ℂ) (u : ι → H) :
    Real.sqrt (∑ i, ‖c • u i‖^2)=‖c‖*Real.sqrt (∑ i, ‖u i‖^2) := by
  let U : PiLp 2 (fun _ : ι => H) := WithLp.toLp 2 u
  have h := norm_smul c U
  rw [PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2] at h
  exact h

/-- Source direct-sum3 triangle estimate for an actual contraction and its
three explicit error vectors, preserving the exact sqrt(3) coefficient. -/
theorem threeCoordinate_contraction_error_bound {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (X : H →L[ℂ] H) (hX : ‖X‖ ≤ 1)
    (u e : Fin 3 → H) (E : ℝ) (hE : 0 ≤ E) (he : ∀ j, ‖e j‖ ≤ E) :
    Real.sqrt (∑ j : Fin 3, ‖X (u j)+e j‖^2) ≤
      Real.sqrt (∑ j : Fin 3, ‖u j‖^2)+Real.sqrt 3*E := by
  have htri := sqrt_sum_norm_sq_add_le (fun j => X (u j)) e
  have hcontract : Real.sqrt (∑ j : Fin 3, ‖X (u j)‖^2) ≤
      Real.sqrt (∑ j : Fin 3, ‖u j‖^2) := by
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro j hj
    have h := (X.le_opNorm (u j)).trans
      ((mul_le_mul_of_nonneg_right hX (norm_nonneg (u j))).trans_eq (one_mul _))
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
  have hsum : (∑ j : Fin 3, ‖e j‖^2) ≤ 3*E^2 := by
    calc
      _ ≤ ∑ _j : Fin 3, E^2 := Finset.sum_le_sum (fun j _ => (sq_le_sq₀ (norm_nonneg _) hE).mpr (he j))
      _ = _ := by norm_num
  have hright : Real.sqrt (3*E^2)=Real.sqrt 3*E := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_sq hE]
  have herror := (Real.sqrt_le_sqrt hsum).trans_eq hright
  exact htri.trans (add_le_add hcontract herror)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators
namespace Spatial.Analysis
open Spatial.Bosons

/-- Source direct-sum3 residual estimate BEFORE normalization. Every vector
and error is derived from the original physical density/field/cutoff maps. -/
theorem physicalDensityQuadratureResidual_cutoff_bound
    (α G : ℝ) (hα : 0 < α) (hG : 0 < G)
    (g : Fin 3 → Spatial.EuclideanSpace3 → ℝ) (hg : ∀ j, Measurable (g j))
    (C : Fin 3 → ℝ) (hC : ∀ j, 0 ≤ C j) (hb : ∀ j y, |g j y| ≤ C j)
    (φ : OneBoson) (ζ : Fin 3 → OneBoson) (hζ : ∀ j, ‖ζ j‖=1)
    (hcal : ∀ j, boundedDensityTest (g j) (hg j) (C j) (hb j) φ=
      ((-(1/(2*Real.sqrt G)):ℝ):ℂ) • ζ j)
    (hzero : ∀ j, (∫ y, g j y ∂fieldDensityMeasure φ)=0)
    (χ : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1) (L : ℝ≥0) (hL : LipschitzWith L χ)
    (M : ℝ) (hM : 1 ≤ M) (U : physicalNumberOperator.domain) :
    (α*Real.sqrt G)*Real.sqrt (∑ j : Fin 3,
      ‖physicalDensityQuadratureResidual α G (g j) (hg j) (C j) (hC j) (hb j) (ζ j)
        (physicalNumberProfileInput χ hχ M U)‖^2) ≤
      Real.sqrt (physicalDensityQuadratureMoment α G g hg C hC hb φ U)+
        Real.sqrt 3*(L:ℝ)*‖physicalStrongNumberHalfFamily U‖/M := by
  let X : ElectronPhononSpace →L[ℂ] ElectronPhononSpace := amplify volume (numberProfileMultiplier χ hχ M)
  let V := physicalNumberProfileInput χ hχ M U
  let a := fun j : Fin 3 => physicalDensityQuadratureResidual α G (g j) (hg j) (C j) (hC j) (hb j) (ζ j) U
  let b := fun j : Fin 3 => physicalDensityQuadratureResidual α G (g j) (hg j) (C j) (hC j) (hb j) (ζ j) V
  let e := fun j => b j-X (a j)
  let E := ((L:ℝ)/(α*Real.sqrt G*M))*‖physicalStrongNumberHalfFamily U‖
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hX : ‖X‖ ≤ 1 := (amplify_norm_le volume _).trans (numberProfileMultiplier_norm χ hχ M)
  have he (j : Fin 3) : ‖e j‖ ≤ E :=
    physicalDensityQuadratureResidual_commutator_bound α G hα hG (g j) (hg j) (C j)
      (hC j) (hb j) (ζ j) (hζ j) χ hχ L hL M hM U
  have htri := threeCoordinate_contraction_error_bound X hX a e E hE he
  have hpoint (j : Fin 3) : X (a j)+e j=b j := by dsimp only [e]; abel
  simp only [hpoint] at htri
  have hm := physicalDensityQuadratureMoment_eq_residual α G hα hG g hg C hC hb φ ζ hcal hzero U
  have hroot : Real.sqrt (physicalDensityQuadratureMoment α G g hg C hC hb φ U)=
      (α*Real.sqrt G)*Real.sqrt (∑ j : Fin 3, ‖a j‖^2) := by
    rw [← hm,Real.sqrt_mul (mul_nonneg hG.le (sq_nonneg α)),Real.sqrt_mul hG.le,
      Real.sqrt_sq hα.le]
    ring
  have hcorr : (α*Real.sqrt G)*(Real.sqrt 3*E)=
      Real.sqrt 3*(L:ℝ)*‖physicalStrongNumberHalfFamily U‖/M := by
    dsimp only [E]
    field_simp [ne_of_gt hα,ne_of_gt (Real.sqrt_pos.mpr hG)]

  have hscaled := mul_le_mul_of_nonneg_left htri (mul_nonneg hα.le (Real.sqrt_nonneg G))
  exact hscaled.trans_eq (by rw [mul_add,← hroot,hcorr])

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators
namespace Spatial.Analysis
open Spatial.Bosons

/-- Exact source retained-norm residual estimate, with original D_rho and
R_N and original native normalized strong-number cutoff. -/
theorem physicalDensityQuadratureResidual_normalized_bound
    (α G : ℝ) (hα : 0 < α) (hG : 0 < G)
    (g : Fin 3 → Spatial.EuclideanSpace3 → ℝ) (hg : ∀ j, Measurable (g j))
    (C : Fin 3 → ℝ) (hC : ∀ j, 0 ≤ C j) (hb : ∀ j y, |g j y| ≤ C j)
    (φ : OneBoson) (ζ : Fin 3 → OneBoson) (hζ : ∀ j, ‖ζ j‖=1)
    (hcal : ∀ j, boundedDensityTest (g j) (hg j) (C j) (hb j) φ=
      ((-(1/(2*Real.sqrt G)):ℝ):ℂ) • ζ j)
    (hzero : ∀ j, (∫ y, g j y ∂fieldDensityMeasure φ)=0)
    (χ : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1) (L : ℝ≥0) (hL : LipschitzWith L χ)
    (M : ℝ) (hM : 1 ≤ M) (U : physicalNumberOperator.domain) :
    let V := physicalNumberProfileInput χ hχ M U
    let β := 1-‖V.val‖^2
    let Z := normalizedPhysicalNumberProfileInput χ hχ M U
    β < 1 →
    G*α^2*(∑ j : Fin 3, ‖physicalDensityQuadratureResidual α G (g j) (hg j) (C j) (hC j) (hb j) (ζ j) Z‖^2) ≤
      (Real.sqrt (physicalDensityQuadratureMoment α G g hg C hC hb φ U)+
        Real.sqrt 3*(L:ℝ)*‖physicalStrongNumberHalfFamily U‖/M)^2/(1-β) := by
  dsimp only
  intro hβ
  let V := physicalNumberProfileInput χ hχ M U
  let Z := normalizedPhysicalNumberProfileInput χ hχ M U
  let n := ‖V.val‖
  let d := Real.sqrt (physicalDensityQuadratureMoment α G g hg C hC hb φ U)+
    Real.sqrt 3*(L:ℝ)*‖physicalStrongNumberHalfFamily U‖/M
  let a := fun j : Fin 3 => physicalDensityQuadratureResidual α G (g j) (hg j) (C j) (hC j) (hb j) (ζ j) V
  let b := fun j : Fin 3 => physicalDensityQuadratureResidual α G (g j) (hg j) (C j) (hC j) (hb j) (ζ j) Z
  have hn : 0 < n := by change 1-‖V.val‖^2 < 1 at hβ; dsimp only [n]; nlinarith only [hβ,norm_nonneg V.val]
  have hstate (j : Fin 3) : b j=(((n⁻¹:ℝ):ℂ)) • a j :=
    physicalDensityQuadratureResidual_state_smul (((n⁻¹:ℝ):ℂ)) α G (g j) (hg j)
      (C j) (hC j) (hb j) (ζ j) V
  have hs : Real.sqrt (∑ j : Fin 3, ‖b j‖^2)=n⁻¹*Real.sqrt (∑ j : Fin 3, ‖a j‖^2) := by
    simp only [hstate]
    rw [sqrt_sum_norm_sq_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hn.le)]
  have hcut := physicalDensityQuadratureResidual_cutoff_bound α G hα hG g hg C hC hb φ ζ hζ
    hcal hzero χ hχ L hL M hM U
  have hbound : (α*Real.sqrt G)*Real.sqrt (∑ j : Fin 3, ‖b j‖^2) ≤ d/n := by
    calc
      _ = n⁻¹*((α*Real.sqrt G)*Real.sqrt (∑ j : Fin 3, ‖a j‖^2)) := by rw [hs]; ring
      _ ≤ n⁻¹*d := mul_le_mul_of_nonneg_left hcut (inv_nonneg.mpr hn.le)
      _ = _ := by ring
  have hMp : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hd : 0 ≤ d := by dsimp only [d]; positivity
  have hsq := (sq_le_sq₀
    (mul_nonneg (mul_nonneg hα.le (Real.sqrt_nonneg G)) (Real.sqrt_nonneg _))
    (div_nonneg hd hn.le)).mpr hbound
  rw [mul_pow,mul_pow,Real.sq_sqrt hG.le,Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),div_pow] at hsq
  change G*α^2*(∑ j : Fin 3, ‖b j‖^2) ≤ d^2/(1-(1-n^2))
  rw [show 1-(1-n^2)=n^2 by ring]
  convert hsq using 1; ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- The source weighted Young step for one original physical field. The
residual is its literal density-minus-field expression on strong D(N). -/
theorem physicalField_residual_weighted_bound
    (α G : ℝ) (hα : 0 < α) (hG : 0 < G)
    (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g) (C : ℝ)
    (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C) (ζ : OneBoson)
    (U : physicalNumberOperator.domain) (s : ℝ) (hs : 0 < s) :
    (1/4:ℝ)*‖physicalConstantFieldOnNumber ζ U‖^2 ≤
      (1+s)*G*α^2*‖physicalDensityQuadratureResidual α G g hg C hC hb ζ U‖^2+
      (1+s⁻¹)*G*α⁻¹^2*‖physicalBoundedDensityOnNumber g hg C hC hb U‖^2 := by
  let D := physicalBoundedDensityOnNumber g hg C hC hb U
  let F := physicalDensityQuadratureResidual α G g hg C hC hb ζ U
  let P := physicalConstantFieldOnNumber ζ U
  let k := α*Real.sqrt G
  have hc : k*(-(1/(2*α*Real.sqrt G)))= -(1/2:ℝ) := by
    dsimp only [k]
    field_simp [ne_of_gt hα,ne_of_gt (Real.sqrt_pos.mpr hG)]

  have hc' : (k:ℂ)*((-(1/(2*α*Real.sqrt G)):ℝ):ℂ)= -((1/2:ℝ):ℂ) := by exact_mod_cast hc
  have hF : (k:ℂ) • F=(k:ℂ) • (((α⁻¹^2:ℝ):ℂ) • D)-((1/2:ℝ):ℂ) • P := by
    change (k:ℂ) • ((((α⁻¹^2:ℝ):ℂ) • D)+
      ((-(1/(2*α*Real.sqrt G)):ℝ):ℂ) • P)=_
    simp only [smul_add,smul_smul,hc']
    module
  have he : ((1/2:ℝ):ℂ) • P=(k:ℂ) • (-F+(((α⁻¹^2:ℝ):ℂ) • D)) := by
    rw [smul_add,smul_neg,hF]
    module
  have heN := congrArg (fun v : ElectronPhononSpace => ‖v‖^2) he
  dsimp only [k] at heN
  simp only [norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
    Real.sq_sqrt hG.le] at heN
  have hy := norm_add_sq_le_weighted (-F) (((α⁻¹^2:ℝ):ℂ) • D) s hs
  change (1/4:ℝ)*‖P‖^2 ≤ (1+s)*G*α^2*‖F‖^2+(1+s⁻¹)*G*α⁻¹^2*‖D‖^2
  calc
    _ = (α^2*G)*‖-F+(((α⁻¹^2:ℝ):ℂ) • D)‖^2 := by nlinarith only [heN]
    _ ≤ (α^2*G)*((1+s)*‖-F‖^2+(1+s⁻¹)*‖(((α⁻¹^2:ℝ):ℂ) • D)‖^2) :=
      mul_le_mul_of_nonneg_left hy (mul_nonneg (sq_nonneg α) hG.le)
    _ = _ := by
      simp only [norm_neg,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
      field_simp [ne_of_gt hα]


end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators
namespace Spatial.Analysis
open Spatial.Bosons

/-- Exact source C_f=sum||f_j||_infinity² bound for the original physical
density vectors, independently of bounded Borel representatives. -/
theorem physicalDensity_three_norm_sq_linf_bound
    (g : Fin 3 → Spatial.EuclideanSpace3 → ℝ) (hg : ∀ j, Measurable (g j))
    (C : Fin 3 → ℝ) (hC : ∀ j, 0 ≤ C j) (hb : ∀ j y, |g j y| ≤ C j)
    (F : Fin 3 → Lp ℝ ∞ (volume : Measure Spatial.EuclideanSpace3))
    (hclass : ∀ j, g j =ᵐ[volume] F j) (U : physicalNumberOperator.domain) :
    (∑ j : Fin 3, ‖physicalBoundedDensityOnNumber (g j) (hg j) (C j) (hC j) (hb j) U‖^2) ≤
      (∑ j : Fin 3, ‖F j‖^2)*‖physicalNumberOperator U‖^2 := by
  have hpoint (j : Fin 3) :
      ‖physicalBoundedDensityOnNumber (g j) (hg j) (C j) (hC j) (hb j) U‖^2 ≤
        ‖F j‖^2*‖physicalNumberOperator U‖^2 := by
    have h := physicalBoundedDensityOnNumber_linf_bound (F j) (g j) (hg j) (C j) (hC j) (hb j) (hclass j) U
    exact ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr h).trans_eq
      (by rw [mul_pow])
  exact (Finset.sum_le_sum (fun j _ => hpoint j)).trans_eq (by rw [Finset.sum_mul])

/-- On the same native hard number support, the exact source C_f M Nhalf²
bound has no extra ambient or shifted-number term. -/
theorem physicalDensity_three_norm_sq_support_bound
    (g : Fin 3 → Spatial.EuclideanSpace3 → ℝ) (hg : ∀ j, Measurable (g j))
    (C : Fin 3 → ℝ) (hC : ∀ j, 0 ≤ C j) (hb : ∀ j y, |g j y| ≤ C j)
    (F : Fin 3 → Lp ℝ ∞ (volume : Measure Spatial.EuclideanSpace3))
    (hclass : ∀ j, g j =ᵐ[volume] F j) (M : ℝ) (hM : 0 ≤ M)
    (U : physicalNumberOperator.domain) (hcut : amplify volume (cutoff Sector ⌊M⌋₊) U.val=U.val) :
    (∑ j : Fin 3, ‖physicalBoundedDensityOnNumber (g j) (hg j) (C j) (hC j) (hb j) U‖^2) ≤
      (∑ j : Fin 3, ‖F j‖^2)*M*‖physicalNumberPower (1/2) (fiberPhysicalNumberRootInput U)‖^2 := by
  have hbase := physicalDensity_three_norm_sq_linf_bound g hg C hC hb F hclass U
  have hN := physicalNumber_strong_half_bound_of_cutoff M hM U hcut
  have hCF : 0 ≤ ∑ j : Fin 3, ‖F j‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  exact hbase.trans ((mul_le_mul_of_nonneg_left hN hCF).trans_eq (by ring))

/-- Summed source weighted Young step, before applying the proved moment
and hard-number-support bounds. -/
theorem physicalFieldQuadrature_residual_bound (α G : ℝ) (hα : 0 < α) (hG : 0 < G)
    (g : Fin 3 → Spatial.EuclideanSpace3 → ℝ) (hg : ∀ j, Measurable (g j))
    (C : Fin 3 → ℝ) (hC : ∀ j, 0 ≤ C j) (hb : ∀ j y, |g j y| ≤ C j)
    (ζ : Fin 3 → OneBoson) (U : physicalNumberOperator.domain) (s : ℝ) (hs : 0 < s) :
    physicalFieldQuadrature ζ U ≤
      (1+s)*G*α^2*(∑ j : Fin 3, ‖physicalDensityQuadratureResidual α G (g j) (hg j) (C j) (hC j) (hb j) (ζ j) U‖^2)+
      (1+s⁻¹)*G*α⁻¹^2*(∑ j : Fin 3, ‖physicalBoundedDensityOnNumber (g j) (hg j) (C j) (hC j) (hb j) U‖^2) := by
  have h := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) =>
    physicalField_residual_weighted_bound α G hα hG (g j) (hg j) (C j) (hC j) (hb j) (ζ j) U s hs)
  simpa only [physicalFieldQuadrature,Finset.mul_sum,Finset.sum_add_distrib] using h

end Spatial.Analysis

end
end
