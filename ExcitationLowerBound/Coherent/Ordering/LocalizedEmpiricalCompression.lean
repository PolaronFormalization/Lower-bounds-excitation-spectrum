import ExcitationLowerBound.Coherent.Measure.CoherentFieldEnergyStability
import ExcitationLowerBound.Coherent.Measure.CoherentJointLaw
import ExcitationLowerBound.Coherent.Measure.CoherentLawExpectations
import ExcitationLowerBound.Coherent.Ordering.CoherentDisplacedNumberComparison
import ExcitationLowerBound.Coherent.Ordering.ElectronEmpiricalCompression
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Basic

/-!
# Localized Empirical Compression
-/

section

/-! Exact displacement/localization and the original coherent field law. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d : ℕ}

/-- Constant Weyl changes commute with the actual scalar electron localization. -/
theorem localizedElectronNumberGraph_weyl (L : ℝ) (f : OneBoson)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (y : Spatial.EuclideanSpace3) :
    localizedElectronNumberGraph L
      ((weylWeightedMap (1/2) (by norm_num) (by norm_num) f).compLpL 2 volume U) y =
    (weylWeightedMap (1/2) (by norm_num) (by norm_num) f).compLpL 2 volume
      (localizedElectronNumberGraph L U y) := by
  apply Lp.ext
  filter_upwards [localizedElectronNumberGraph_ae L
      ((weylWeightedMap (1/2) (by norm_num) (by norm_num) f).compLpL 2 volume U) y,
    (weylWeightedMap (1/2) (by norm_num) (by norm_num) f).coeFn_compLpL U,
    (weylWeightedMap (1/2) (by norm_num) (by norm_num) f).coeFn_compLpL
      (localizedElectronNumberGraph L U y),localizedElectronNumberGraph_ae L U y] with x hl hu hw hv
  rw [hl,hu,hw,hv,map_smul]

/-- Weyl changes in the inverse moving frame are the original localized change. -/
theorem inverseFrameLocalizedElectronNumberGraph_weyl
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L : ℝ) (f : OneBoson)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (y : Spatial.EuclideanSpace3) :
    (weylWeightedMap (1/2) (by norm_num) (by norm_num) ((oneBosonModulation y).symm f)).compLpL 2 volume
      (inverseFrameLocalizedElectronNumberGraph b L U y) =
    inverseFrameLocalizedElectronNumberGraph b L
      ((weylWeightedMap (1/2) (by norm_num) (by norm_num) f).compLpL 2 volume U) y := by
  let A := (secondQuantizationNumberGraph b (oneBosonModulation y)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let W := weylWeightedMap (1/2) (by norm_num) (by norm_num) f
  let V := localizedElectronNumberGraph L U y
  simp only [inverseFrameLocalizedElectronNumberGraph,localizedElectronNumberGraph_weyl]
  apply Lp.ext
  filter_upwards [
    (weylWeightedMap (1/2) (by norm_num) (by norm_num) ((oneBosonModulation y).symm f)).coeFn_compLpL
      (A.compLpL 2 volume V), A.coeFn_compLpL V,
    A.coeFn_compLpL (W.compLpL 2 volume V),W.coeFn_compLpL V] with x hw ha hr hv
  rw [hw,ha,hr,hv]
  exact inverse_secondQuantizationNumberGraph_weyl b (oneBosonModulation y) f (V x)

/-- Exact displaced number energy in each original localized moving frame. -/
theorem inverseFrameLocalizedElectronNumberGraph_weyl_energy
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L : ℝ) (f : OneBoson)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (y : Spatial.EuclideanSpace3) :
    ‖numberHalfMap.compLpL 2 volume
      ((weylWeightedMap (1/2) (by norm_num) (by norm_num) ((oneBosonModulation y).symm f)).compLpL 2 volume
        (inverseFrameLocalizedElectronNumberGraph b L U y))‖^2 =
    ‖numberHalfMap.compLpL 2 volume (localizedElectronNumberGraph L
      ((weylWeightedMap (1/2) (by norm_num) (by norm_num) f).compLpL 2 volume U) y)‖^2 := by
  rw [inverseFrameLocalizedElectronNumberGraph_weyl]
  exact inverseFrameLocalizedElectronNumberGraph_number_energy b L _ y

/-- The averaged displaced expectation is exactly that of the original state. -/
theorem inverseFrameLocalizedElectronNumberGraph_weyl_resolution
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L : ℝ) (hL : 0 < L) (f : OneBoson)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Integrable (fun y : Spatial.EuclideanSpace3 => ‖numberHalfMap.compLpL 2 volume
      ((weylWeightedMap (1/2) (by norm_num) (by norm_num) ((oneBosonModulation y).symm f)).compLpL 2 volume
        (inverseFrameLocalizedElectronNumberGraph b L U y))‖^2) ∧
    (∫ y : Spatial.EuclideanSpace3, ‖numberHalfMap.compLpL 2 volume
      ((weylWeightedMap (1/2) (by norm_num) (by norm_num) ((oneBosonModulation y).symm f)).compLpL 2 volume
        (inverseFrameLocalizedElectronNumberGraph b L U y))‖^2) =
      ‖numberHalfMap.compLpL 2 volume
        ((weylWeightedMap (1/2) (by norm_num) (by norm_num) f).compLpL 2 volume U)‖^2 := by
  have hm := electronLocalization_mass_resolution L hL (numberHalfMap.compLpL 2 volume
    ((weylWeightedMap (1/2) (by norm_num) (by norm_num) f).compLpL 2 volume U))
  simpa only [inverseFrameLocalizedElectronNumberGraph_weyl_energy,
    localizedElectronNumberGraph_numberHalf] using hm

/-- Cauchy--Schwarz for the actual localization mass and retained complement. -/
theorem localizedComplementNumberEnergy_cauchy
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (hL : 0 < L) (N : ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hU : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U)
    (hunit : ‖(numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U‖^2 = 1) :
    let Y := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U
    Integrable (fun y : Spatial.EuclideanSpace3 => ‖electronLocalization L y Y‖ *
      Real.sqrt ((α^2)⁻¹ * localizedComplementNumberEnergy b L U y)) ∧
    (∫ y : Spatial.EuclideanSpace3, ‖electronLocalization L y Y‖ *
      Real.sqrt ((α^2)⁻¹ * localizedComplementNumberEnergy b L U y)) ≤
      Real.sqrt ((α^2)⁻¹ * ∫ y : Spatial.EuclideanSpace3, localizedComplementNumberEnergy b L U y) := by
  let Y := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U
  let W (y : Spatial.EuclideanSpace3) := ‖electronLocalization L y Y‖
  let R (y : Spatial.EuclideanSpace3) := Real.sqrt ((α^2)⁻¹ * localizedComplementNumberEnergy b L U y)
  have hQi := localizedComplementNumberEnergy_integrable b L hL N U hU
  have hQt : Integrable (fun y => (α^2)⁻¹*localizedComplementNumberEnergy b L U y) := hQi.const_mul _
  have hQ0 (y : Spatial.EuclideanSpace3) : 0 ≤ (α^2)⁻¹*localizedComplementNumberEnergy b L U y :=
    mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (localizedComplementNumberEnergy_nonneg b L N U hU y)
  have hRm : AEStronglyMeasurable R :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hQt.aestronglyMeasurable
  have hr (y : Spatial.EuclideanSpace3) : ‖R y‖^2 = (α^2)⁻¹*localizedComplementNumberEnergy b L U y := by
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt (hQ0 y)]
  have hR : MemLp R 2 := (memLp_two_iff_integrable_sq_norm hRm).mpr
    (hQt.congr (Eventually.of_forall (fun y => (hr y).symm)))
  have hWm : AEStronglyMeasurable W := by
    have hc := ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume).continuous.comp
      (continuous_localizedElectronNumberGraph L U)
    simpa only [Function.comp_def,localizedElectronNumberGraph_embedding] using hc.norm.aestronglyMeasurable
  have hm := electronLocalization_mass_resolution L hL Y
  have hW : MemLp W 2 := (memLp_two_iff_integrable_sq_norm hWm).mpr
    (hm.1.congr (Eventually.of_forall (fun y => by
      simp only [W,Real.norm_of_nonneg (norm_nonneg _)])))
  have hWint : (∫ y : Spatial.EuclideanSpace3, (W y)^2) = 1 := hm.2.trans hunit
  have hRint : (∫ y : Spatial.EuclideanSpace3, (R y)^2) =
      (α^2)⁻¹ * ∫ y : Spatial.EuclideanSpace3, localizedComplementNumberEnergy b L U y := by
    calc
      _ = ∫ y : Spatial.EuclideanSpace3, (α^2)⁻¹*localizedComplementNumberEnergy b L U y := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun y => Real.sq_sqrt (hQ0 y))
      _ = _ := integral_const_mul _ _
  have hc : (2:ℝ).HolderConjugate 2 := by norm_num [Real.holderConjugate_iff]
  have hW' : MemLp W (ENNReal.ofReal (2:ℝ)) := by simpa using hW
  have hR' : MemLp R (ENNReal.ofReal (2:ℝ)) := by simpa using hR
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hc
    (Eventually.of_forall (fun y => norm_nonneg (electronLocalization L y Y)))
    (Eventually.of_forall (fun y => Real.sqrt_nonneg ((α^2)⁻¹*localizedComplementNumberEnergy b L U y))) hW' hR'
  have hh' : (∫ y : Spatial.EuclideanSpace3, W y*R y) ≤
      Real.sqrt (∫ y : Spatial.EuclideanSpace3, (W y)^2) *
      Real.sqrt (∫ y : Spatial.EuclideanSpace3, (R y)^2) := by
    simpa only [W,R,Real.rpow_two,Real.sqrt_eq_rpow] using hh
  rw [hWint,hRint,Real.sqrt_one,one_mul] at hh'
  exact ⟨hW.integrable_mul hR,hh'⟩

/-- The original joint coherent density has every fixed shifted quadratic moment. -/
theorem unshiftedLocalizedCoherentSection_joint_shifted_field_integrable
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (hL : 0 < L) (hα : 0 < α) (N : ℕ)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (h : OneBoson) :
    Integrable (fun p : Spatial.EuclideanSpace3 × (Fin d → ℂ) =>
      ‖coherentClassicalField b p-h‖^2 *
        ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p.1 p.2‖^2)
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) := by
  have hf := (unshiftedLocalizedCoherentSection_joint_field_moment b L α hL hα N G hG).1
  have hm := (unshiftedLocalizedCoherentSection_joint_mass_resolution b L α hL hα N G hG).1
  have hdom := (hf.const_mul 2).add (hm.const_mul (2*‖h‖^2))
  have hc : Continuous (fun p : Spatial.EuclideanSpace3 × (Fin d → ℂ) =>
      ‖coherentClassicalField b p-h‖^2 *
        ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p.1 p.2‖^2) :=
    (((continuous_coherentClassicalField b).sub continuous_const).norm.pow 2).mul
      ((continuous_unshiftedLocalizedCoherentSection_on_cutoff b L α N G hG).norm.pow 2)
  apply hdom.mono' hc.aestronglyMeasurable
  exact Eventually.of_forall (fun p => by
    have hn : ‖coherentClassicalField b p-h‖^2 ≤
        2*‖coherentClassicalField b p‖^2+2*‖h‖^2 := by
      have hs := pow_le_pow_left₀ (norm_nonneg (coherentClassicalField b p-h))
        (norm_sub_le (coherentClassicalField b p) h) 2
      nlinarith [sq_nonneg (‖coherentClassicalField b p‖-‖h‖)]
    change ‖‖coherentClassicalField b p-h‖^2 *
      ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p.1 p.2‖^2‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    calc
      _ ≤ (2*‖coherentClassicalField b p‖^2+2*‖h‖^2)*
          ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p.1 p.2‖^2 :=
        mul_le_mul_of_nonneg_right hn (sq_nonneg _)
      _ = _ := by simp only [Pi.add_apply]; ring)

private local instance : MeasurableSpace Spatial.OnePhonon := borel _
private local instance : BorelSpace Spatial.OnePhonon := ⟨rfl⟩

/-- The shifted observable uses the same original pushforward law. -/
theorem localizedCoherentFieldLaw_shifted_norm_integral
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (hL : 0 < L) (hα : 0 < α) (N : ℕ)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (h : OneBoson) :
    Integrable (fun f : OneBoson => ‖f-h‖^2)
      (localizedCoherentFieldLaw b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) ∧
    Integrable (fun y : Spatial.EuclideanSpace3 => (α^2/Real.pi)^d *
      (∫ z : Fin d → ℂ, ‖coherentClassicalField b (y,z)-h‖^2 *
        ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) y z‖^2)) ∧
    (∫ f : OneBoson, ‖f-h‖^2
      ∂localizedCoherentFieldLaw b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) =
    ∫ y : Spatial.EuclideanSpace3, (α^2/Real.pi)^d *
      (∫ z : Fin d → ℂ, ‖coherentClassicalField b (y,z)-h‖^2 *
        ‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) y z‖^2) := by
  have hj := unshiftedLocalizedCoherentSection_joint_shifted_field_integrable b L α hL hα N G hG h
  have hF : Measurable (fun f : OneBoson => ‖f-h‖^2) :=
    ((continuous_id.sub continuous_const).norm.pow 2).measurable
  refine ⟨(localizedCoherentFieldLaw_integrable_iff b L α hα N G hG _ hF).mpr hj,
    hj.integral_prod_left.const_mul _,?_⟩
  rw [localizedCoherentFieldLaw_integral b L α N G hG _ hF,
    integral_prod _ hj,integral_const_mul]

/-- Pointwise displaced comparison for the same original localized section. -/
theorem unshiftedLocalizedCoherentSection_displaced_number_bound
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (hα : 0 < α) (N : ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hU : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U)
    (y : Spatial.EuclideanSpace3) (h : OneBoson) :
    let u := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U
    |(α^2)⁻¹ * ‖numberHalfMap.compLpL 2 volume
        ((weylWeightedMap (1/2) (by norm_num) (by norm_num)
          ((oneBosonModulation y).symm ((-α:ℂ) • physicalFourierUnitary (H := ℂ) h))).compLpL 2 volume
            (inverseFrameLocalizedElectronNumberGraph b L U y))‖^2 -
      (α^2/Real.pi)^d * (∫ z : Fin d → ℂ, ‖coherentClassicalField b (y,z)-h‖^2 *
        ‖unshiftedLocalizedCoherentSection b L α u y z‖^2)| ≤
    (α^2)⁻¹*localizedComplementNumberEnergy b L U y +
      2*‖h‖*‖electronLocalization L y u‖*
        Real.sqrt ((α^2)⁻¹*localizedComplementNumberEnergy b L U y) +
      (d:ℝ)*(α^2)⁻¹*‖electronLocalization L y u‖^2 := by
  let u := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U
  let V := inverseFrameLocalizedElectronNumberGraph b L U y
  let H := (oneBosonModulation y).symm (physicalFourierUnitary (H := ℂ) h)
  have he := inverseFrameLocalizedElectronNumberGraph_embedding b L U y
  have hcut : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume V) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume V := by
    rw [he]
    exact inverseFrameLocalizedElectronState_cutoff b L N u hU y
  have hb := finiteModeCoherentEvaluation_displaced_number_bound b α hα N V hcut H
  have hn : ‖inverseFrameLocalizedElectronState b L u y‖ = ‖electronLocalization L y u‖ :=
    electron_compLp_unitary_norm (secondQuantization b (oneBosonModulation y)).symm _
  have hH : ‖H‖ = ‖h‖ := by rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
  dsimp only at hb ⊢
  rw [he,hn,hH] at hb
  simpa only [coherentClassicalField_shifted_norm_eq,unshiftedLocalizedCoherentSection,
    localizedComplementNumberEnergy,map_smul,H,V,u,he] using hb

end Spatial.Analysis

end
end

section

/-! Compression of actual localized empirical expectations, with the source
Cauchy--Schwarz bound in the retained complementary number energy. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace ENNReal Classical
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d : ℕ}

/-- The literal difference of original empirical and retained-extraction
quadratic expectations in the actual localized moving frame. -/
def localizedEmpiricalCompressionError
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α A : ℝ) (k N : ℕ)
    (F : Coordinates (k+1) → ℝ) (hF : Measurable F) (hA : 0 ≤ A)
    (hbound : ∀ z, |F z| ≤ A)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (y : Spatial.EuclideanSpace3) : ℝ :=
  let Φ := inverseFrameLocalizedElectronState b L
    ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) y
  let p := (finiteCutoffRetainedExtraction b α (k+1) N).compLpL 2 volume Φ
  (⟪Φ,(distinctEmpiricalCutoffAction α A (k+1) N F hF hA hbound).compLpL 2 volume Φ⟫_ℂ).re -
    (⟪p,(finiteExtractionKernelMultiplier F hF A hbound N).compLpL 2 volume p⟫_ℂ).re

private theorem inverseFrameLocalizedElectronState_norm
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L : ℝ)
    (Φ : ElectronPhononSpace) (y : Spatial.EuclideanSpace3) :
    ‖inverseFrameLocalizedElectronState b L Φ y‖ = ‖electronLocalization L y Φ‖ := by
  let A := (secondQuantization b (oneBosonModulation y)).symm
  let V := electronLocalization L y Φ
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [l2_norm_sq (𝕜 := ℂ),l2_norm_sq (𝕜 := ℂ)]
  apply integral_congr_ae
  filter_upwards [A.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL V] with x hx
  change ‖(A.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume V) x‖^2 = ‖V x‖^2
  rw [hx]
  change ‖A (V x)‖^2 = ‖V x‖^2
  rw [A.norm_map]

/-- The exact pointwise source compression error, including its half-power
cutoff constant, for each localized original electron/Fock state. -/
theorem localizedEmpiricalCompressionError_bound
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α C A : ℝ) (k N : ℕ)
    (hα : 0 < α) (hC : 0 ≤ C) (hN : (N:ℝ) ≤ C*α^2)
    (F : Coordinates (k+1) → ℝ) (hF : Measurable F) (hA : 0 ≤ A)
    (hbound : ∀ z, |F z| ≤ A)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hU : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U)
    (y : Spatial.EuclideanSpace3) :
    |localizedEmpiricalCompressionError b L α A k N F hF hA hbound U y| ≤
      2*Real.sqrt ((k+1:ℕ):ℝ)*C^(((k+1:ℕ):ℝ)-1/2)*A *
        ‖electronLocalization L y ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U)‖ *
          Real.sqrt ((α^2)⁻¹*localizedComplementNumberEnergy b L U y) := by
  have hc : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume
        (inverseFrameLocalizedElectronNumberGraph b L U y)) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume
        (inverseFrameLocalizedElectronNumberGraph b L U y) := by
    rw [inverseFrameLocalizedElectronNumberGraph_embedding]
    exact inverseFrameLocalizedElectronState_cutoff b L N _ hU y
  have h := distinctEmpiricalCutoffAction_electron_compression_error b α C A k N hα hC hN
    F hF hA hbound (inverseFrameLocalizedElectronNumberGraph b L U y) hc
  dsimp only at h
  rw [inverseFrameLocalizedElectronNumberGraph_embedding,inverseFrameLocalizedElectronState_norm] at h
  exact h

theorem continuous_localizedEmpiricalCompressionError
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α A : ℝ) (k N : ℕ)
    (F : Coordinates (k+1) → ℝ) (hF : Measurable F) (hA : 0 ≤ A)
    (hbound : ∀ z, |F z| ≤ A)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Continuous (localizedEmpiricalCompressionError b L α A k N F hF hA hbound U) := by
  have hV : Continuous (fun y => inverseFrameLocalizedElectronState b L
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) y) := by
    have h := ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume).continuous.comp
      (continuous_inverseFrameLocalizedElectronNumberGraph b L U)
    simpa only [Function.comp_def,inverseFrameLocalizedElectronNumberGraph_embedding] using h
  have hp := ((finiteCutoffRetainedExtraction b α (k+1) N).compLpL 2 volume).continuous.comp hV
  have hg : Continuous (fun y => (⟪inverseFrameLocalizedElectronState b L
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) y,
      (distinctEmpiricalCutoffAction α A (k+1) N F hF hA hbound).compLpL 2 volume
        (inverseFrameLocalizedElectronState b L
          ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) y)⟫_ℂ)) :=
    hV.inner (((distinctEmpiricalCutoffAction α A (k+1) N F hF hA hbound).compLpL 2 volume).continuous.comp hV)
  have hm := hp.inner (𝕜 := ℂ) (((finiteExtractionKernelMultiplier F hF A hbound N).compLpL 2 volume).continuous.comp hp)
  exact (Complex.continuous_re.comp hg).sub (Complex.continuous_re.comp hm)

/-- The averaged source error C_{k,C0} A sqrt(t_Q), for the same original
localized states and the original retained complementary number form. -/
theorem localizedEmpiricalCompressionError_integral_bound
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α C A : ℝ) (k N : ℕ)
    (hL : 0 < L) (hα : 0 < α) (hC : 0 ≤ C) (hN : (N:ℝ) ≤ C*α^2)
    (F : Coordinates (k+1) → ℝ) (hF : Measurable F) (hA : 0 ≤ A)
    (hbound : ∀ z, |F z| ≤ A)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hU : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U)
    (hunit : ‖(numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U‖^2 = 1) :
    Integrable (fun y => |localizedEmpiricalCompressionError b L α A k N F hF hA hbound U y|) ∧
    (∫ y, |localizedEmpiricalCompressionError b L α A k N F hF hA hbound U y|) ≤
      2*Real.sqrt ((k+1:ℕ):ℝ)*C^(((k+1:ℕ):ℝ)-1/2)*A *
        Real.sqrt ((α^2)⁻¹ * ∫ y, localizedComplementNumberEnergy b L U y) := by
  let K := 2*Real.sqrt ((k+1:ℕ):ℝ)*C^(((k+1:ℕ):ℝ)-1/2)*A
  let Φ := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U
  let w (y : Spatial.EuclideanSpace3) := ‖electronLocalization L y Φ‖ *
    Real.sqrt ((α^2)⁻¹*localizedComplementNumberEnergy b L U y)
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    (Real.rpow_nonneg hC _)) hA
  have hc := localizedComplementNumberEnergy_cauchy b L α hL N U hU hunit
  have hb (y : Spatial.EuclideanSpace3) : |localizedEmpiricalCompressionError b L α A k N F hF hA hbound U y| ≤ K*w y := by
    simpa only [K,w,Φ,mul_assoc] using localizedEmpiricalCompressionError_bound b L α C A k N hα hC hN F hF hA hbound U hU y
  have hi : Integrable (fun y => |localizedEmpiricalCompressionError b L α A k N F hF hA hbound U y|) :=
    (hc.1.const_mul K).mono'
      (continuous_abs.comp (continuous_localizedEmpiricalCompressionError b L α A k N F hF hA hbound U)).aestronglyMeasurable
      (Eventually.of_forall (fun y => by simpa only [Real.norm_eq_abs,abs_abs] using hb y))
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ y, K*w y := integral_mono_ae hi (hc.1.const_mul K) (Eventually.of_forall hb)
    _ = K * ∫ y, w y := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hc.2 hK

end Spatial.Analysis

end
end
