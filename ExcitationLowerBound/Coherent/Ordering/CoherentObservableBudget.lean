import ExcitationLowerBound.Coherent.Measure.CoherentJointLaw
import ExcitationLowerBound.Coherent.Ordering.ElectronUnitaryNumberGraph
import ExcitationLowerBound.Coherent.Ordering.LocalizedEmpiricalCompression
import ExcitationLowerBound.Coherent.Ordering.PhysicalObservableMatrixContinuity
import ExcitationLowerBound.Coherent.Ordering.PhysicalObservableOrdering
import ExcitationLowerBound.Electron.Localization.FullSpaceFourierDomains
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Spatial.Basic

/-!
# Coherent Observable Budget
-/

section

/-! Physical-coordinate empirical compression using the original localized
number graph, exact frame/energy transport, and existing compression/Cauchy bounds. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d : ℕ}

/-- Physical distinct empirical expectation minus the actual retained quantum
pairing, in the same original state/kernel coordinates as coherent ordering. -/
def physicalLocalizedEmpiricalCompressionError
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α A : ℝ) (k N : ℕ)
    (F : Coordinates (k+1) → ℝ) (hF : Measurable F) (hA : 0 ≤ A) (hbound : ∀ z, |F z| ≤ A)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (y : Spatial.EuclideanSpace3) : ℝ :=
  let Y := inverseFrameLocalizedElectronState b L
    ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) y
  let V := physicalFrameElectronState b y Y
  (⟪V,(distinctEmpiricalCutoffAction α A (k+1) N F hF hA hbound).compLpL 2 volume V⟫_ℂ).re -
    (retainedExtractionElectronPairing b α N (physicalFrameKernelOperator b y F hF hbound) Y).re

/-- The transformed physical graph gives the compression
estimate with the original complementary energy and localization mass. -/
theorem physicalLocalizedEmpiricalCompressionError_bound
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α C A : ℝ) (k N : ℕ)
    (hα : 0 < α) (hC : 0 ≤ C) (hN : (N:ℝ) ≤ C*α^2)
    (F : Coordinates (k+1) → ℝ) (hF : Measurable F) (hA : 0 ≤ A) (hbound : ∀ z, |F z| ≤ A)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hU : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U)
    (y : Spatial.EuclideanSpace3) :
    |physicalLocalizedEmpiricalCompressionError b L α A k N F hF hA hbound U y| ≤
      2*Real.sqrt ((k+1:ℕ):ℝ)*C^(((k+1:ℕ):ℝ)-1/2)*A *
        ‖electronLocalization L y ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U)‖ *
          Real.sqrt ((α^2)⁻¹*localizedComplementNumberEnergy b L U y) := by
  let c := unitaryImageBasis b (physicalObservableFrame y)
  let W := inverseFrameLocalizedElectronNumberGraph b L U y
  let Wp := secondQuantizationElectronNumberGraph b (physicalObservableFrame y) W
  let Y := inverseFrameLocalizedElectronState b L
    ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) y
  let V := physicalFrameElectronState b y Y
  have he : (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume W = Y :=
    inverseFrameLocalizedElectronNumberGraph_embedding b L U y
  have hep : (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume Wp = V := by
    rw [secondQuantizationElectronNumberGraph_embedding,he]
    rfl
  have hY : (cutoff Sector N).compLpL 2 volume Y = Y :=
    inverseFrameLocalizedElectronState_cutoff b L N _ hU y
  have hWp : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume Wp) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume Wp := by
    rw [hep]
    exact secondQuantization_electron_cutoff b (physicalObservableFrame y) N Y hY
  have h := distinctEmpiricalCutoffAction_electron_compression_error c α C A k N hα hC hN
    F hF hA hbound Wp hWp
  dsimp only at h
  rw [hep] at h
  have henergy := secondQuantizationElectronNumberGraph_complement_form b (physicalObservableFrame y) W
  change ‖numberHalfMap.compLpL 2 volume Wp‖^2 -
    ∑ j : Fin d, ‖(ordinaryAnnihilationHalfMap (c (Sum.inl j))).compLpL 2 volume Wp‖^2 =
      localizedComplementNumberEnergy b L U y at henergy
  rw [henergy] at h
  have hn : ‖V‖ = ‖electronLocalization L y ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U)‖ := by
    change ‖(secondQuantization b (physicalObservableFrame y)).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume Y‖ = _
    rw [secondQuantization_electron_norm,inverseFrameLocalizedElectronState_norm_eq]
  have hq := retainedExtractionElectronPairing_physical_kernel b y α N F hF A hbound Y hY
  dsimp only at hq
  rw [←hq,hn] at h
  exact h

/-- The raw inverse-frame state is continuous on the EXISTING number graph. -/
theorem continuous_inverseFrameLocalizedElectronState_numberGraph
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L : ℝ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Continuous (fun y : Spatial.EuclideanSpace3 => inverseFrameLocalizedElectronState b L
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) y) := by
  have hc := ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume).continuous.comp
    (continuous_inverseFrameLocalizedElectronNumberGraph b L U)
  exact hc.congr (fun y => inverseFrameLocalizedElectronNumberGraph_embedding b L U y)

/-- The physical state is the fixed original Fourier inverse of localization. -/
theorem continuous_physicalFrameLocalizedElectronState_numberGraph
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L : ℝ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Continuous (fun y : Spatial.EuclideanSpace3 => physicalFrameElectronState b y
      (inverseFrameLocalizedElectronState b L ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) y)) := by
  have hc := ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume).continuous.comp
    (continuous_localizedElectronNumberGraph L U)
  have hl : Continuous (fun y : Spatial.EuclideanSpace3 => electronLocalization L y
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U)) :=
    hc.congr (fun y => localizedElectronNumberGraph_embedding L U y)
  have hp := ((secondQuantization b (physicalFourierUnitary (H := ℂ)).symm).toContinuousLinearEquiv.toContinuousLinearMap.compLpL
    2 volume).continuous.comp hl
  exact hp.congr (fun y => (physicalFrameElectronState_inverseFrame b L _ y).symm)

theorem continuous_physicalLocalizedEmpiricalCompressionError
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α A : ℝ) (k N : ℕ)
    (F : Coordinates (k+1) → ℝ) (hF : Measurable F) (hA : 0 ≤ A) (hbound : ∀ z, |F z| ≤ A)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Continuous (physicalLocalizedEmpiricalCompressionError b L α A k N F hF hA hbound U) := by
  have hv := continuous_physicalFrameLocalizedElectronState_numberGraph b L U
  have hq := continuous_retainedExtractionElectronPairing b α N
    (fun y => physicalFrameKernelOperator b y F hF hbound)
    (fun y => inverseFrameLocalizedElectronState b L ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) y)
    (continuous_physicalFrameKernel_matrix b F hF hbound)
    (continuous_inverseFrameLocalizedElectronState_numberGraph b L U)
  have hg := hv.inner (𝕜 := ℂ)
    (((distinctEmpiricalCutoffAction α A (k+1) N F hF hA hbound).compLpL 2 volume).continuous.comp hv)
  exact (Complex.continuous_re.comp hg).sub (Complex.continuous_re.comp hq)

/-- The actual physical compression error has the original sqrt(t_Q) average. -/
theorem physicalLocalizedEmpiricalCompressionError_integral_bound
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α C A : ℝ) (k N : ℕ)
    (hL : 0 < L) (hα : 0 < α) (hC : 0 ≤ C) (hN : (N:ℝ) ≤ C*α^2)
    (F : Coordinates (k+1) → ℝ) (hF : Measurable F) (hA : 0 ≤ A) (hbound : ∀ z, |F z| ≤ A)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hU : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U)
    (hunit : ‖(numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U‖^2 = 1) :
    Integrable (fun y : Spatial.EuclideanSpace3 => |physicalLocalizedEmpiricalCompressionError b L α A k N F hF hA hbound U y|) ∧
      (∫ y : Spatial.EuclideanSpace3, |physicalLocalizedEmpiricalCompressionError b L α A k N F hF hA hbound U y|) ≤
      2*Real.sqrt ((k+1:ℕ):ℝ)*C^(((k+1:ℕ):ℝ)-1/2)*A *
        Real.sqrt ((α^2)⁻¹ * ∫ y : Spatial.EuclideanSpace3, localizedComplementNumberEnergy b L U y) := by
  let K := 2*Real.sqrt ((k+1:ℕ):ℝ)*C^(((k+1:ℕ):ℝ)-1/2)*A
  let w (y : Spatial.EuclideanSpace3) :=
    ‖electronLocalization L y ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U)‖ *
      Real.sqrt ((α^2)⁻¹*localizedComplementNumberEnergy b L U y)
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    (Real.rpow_nonneg hC _)) hA
  have hc := localizedComplementNumberEnergy_cauchy b L α hL N U hU hunit
  have hb (y : Spatial.EuclideanSpace3) : |physicalLocalizedEmpiricalCompressionError b L α A k N F hF hA hbound U y| ≤ K*w y := by
    simpa only [K,w,mul_assoc] using
      physicalLocalizedEmpiricalCompressionError_bound b L α C A k N hα hC hN F hF hA hbound U hU y
  have hi : Integrable (fun y : Spatial.EuclideanSpace3 => |physicalLocalizedEmpiricalCompressionError b L α A k N F hF hA hbound U y|) :=
    (hc.1.const_mul K).mono'
      (continuous_abs.comp (continuous_physicalLocalizedEmpiricalCompressionError b L α A k N F hF hA hbound U)).aestronglyMeasurable
      (Eventually.of_forall (fun y => by simpa only [Real.norm_eq_abs,abs_abs] using hb y))
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ y : Spatial.EuclideanSpace3, K*w y := integral_mono_ae hi (hc.1.const_mul K) (Eventually.of_forall hb)
    _ = K * ∫ y : Spatial.EuclideanSpace3, w y := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hc.2 hK

end Spatial.Analysis

end
end

section

/-! same-law physical empirical observable budget from the actual original
collision, compression and ordering errors. No budget is assumed. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons
private local instance : MeasurableSpace Spatial.OnePhonon := borel _
private local instance : BorelSpace Spatial.OnePhonon := ⟨rfl⟩
variable {J : Type*} {d : ℕ}

/-- The same actual quantum term cancels, before any estimate is taken. -/
theorem physicalCompression_sub_ordering_identity
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α A : ℝ) (k N : ℕ)
    (F : Coordinates (k+1) → ℝ) (hF : Measurable F) (hA : 0 ≤ A) (hbound : ∀ z, |F z| ≤ A)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hCompat : (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (y : Spatial.EuclideanSpace3) :
    physicalLocalizedEmpiricalCompressionError b L α A k N F hF hA hbound U y -
      (localizedPhysicalOrderingError b L α N F hF hbound G y).re =
    let Vy := physicalFrameElectronState b y (inverseFrameLocalizedElectronState b L (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) y)
    (⟪Vy,(distinctEmpiricalCutoffAction α A (k+1) N F hF hA hbound).compLpL 2 volume Vy⟫_ℂ).re -
      (localizedCoherentKernelIntegral b L α F G y).re := by
  unfold physicalLocalizedEmpiricalCompressionError localizedPhysicalOrderingError localizedCoherentKernelIntegral
  dsimp only
  rw [hCompat,Complex.sub_re]
  ring

/-- The original distinct empirical observable versus the ALREADY fixed law. -/
theorem physical_distinct_empirical_law_bound
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α C D A : ℝ) (k N : ℕ)
    (hL : 0 < L) (hα : 0 < α) (hC : 0 ≤ C) (hN : (N:ℝ) ≤ C*α^2) (hD : (d:ℝ)*α⁻¹^2 ≤ D)
    (F : Coordinates (k+1) → ℝ) (hF : Measurable F) (hA : 0 ≤ A) (hbound : ∀ z, |F z| ≤ A)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hCompat : (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (hG : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (hunit : ‖G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 = 1) :
    let V := (secondQuantization b (physicalFourierUnitary (H := ℂ)).symm).toContinuousLinearEquiv.toContinuousLinearMap.compLpL
      2 volume (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    |(⟪V,(distinctEmpiricalCutoffAction α A (k+1) N F hF hA hbound).compLpL 2 volume V⟫_ℂ).re -
      (∫ f : Spatial.OnePhonon, fieldDensityPolynomial F f
        ∂localizedCoherentFieldLaw b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)))| ≤
    2*Real.sqrt ((k+1:ℕ):ℝ)*C^(((k+1:ℕ):ℝ)-1/2)*A *
      Real.sqrt ((α^2)⁻¹ * ∫ y : Spatial.EuclideanSpace3, localizedComplementNumberEnergy b L U y) +
      coherentOrderingErrorConstant (k+1) C D * A * ((d:ℝ)*α⁻¹^2) := by
  let Y0 := G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)
  let V := (secondQuantization b (physicalFourierUnitary (H := ℂ)).symm).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume Y0
  let T := distinctEmpiricalCutoffAction α A (k+1) N F hF hA hbound
  let dval (y : Spatial.EuclideanSpace3) :=
    let Vy := physicalFrameElectronState b y (inverseFrameLocalizedElectronState b L Y0 y)
    (⟪Vy,T.compLpL 2 volume Vy⟫_ℂ).re
  let c (y : Spatial.EuclideanSpace3) := physicalLocalizedEmpiricalCompressionError b L α A k N F hF hA hbound U y
  let o (y : Spatial.EuclideanSpace3) := localizedPhysicalOrderingError b L α N F hF hbound G y
  let H (y : Spatial.EuclideanSpace3) := localizedCoherentKernelIntegral b L α F G y
  let W := ∫ f : Spatial.OnePhonon, fieldDensityPolynomial F f ∂localizedCoherentFieldLaw b L α Y0
  have hU : (cutoff Sector N).compLpL 2 volume ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U := by rw [hCompat]; exact hG
  have hunitU : ‖(numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U‖^2 = 1 := by rw [hCompat]; exact hunit
  have hd := physicalFrame_fockOperator_real_resolution b T L hL Y0
  have hiD : Integrable dval := hd.1
  have heD : (∫ y, dval y) = (⟪V,T.compLpL 2 volume V⟫_ℂ).re := hd.2
  have hh := localizedCoherentKernelIntegral_law_resolution b L α hL hα N F hF A hA hbound G hG
  have hiH : Integrable (fun y => (H y).re) := hh.1
  have heH : (∫ y, (H y).re) = W := hh.2
  have ho := localizedPhysicalOrderingError_integral_bound b L α C D N hL hα hC hN hD F hF A hA hbound G hG
  have hiO : Integrable o := ho.1
  have hoB := ho.2
  rw [hunit,mul_one] at hoB
  have hc := physicalLocalizedEmpiricalCompressionError_integral_bound b L α C A k N hL hα hC hN F hF hA hbound U hU hunitU
  have hiC : Integrable c := hc.1.mono'
    (continuous_physicalLocalizedEmpiricalCompressionError b L α A k N F hF hA hbound U).aestronglyMeasurable
    (Eventually.of_forall (fun y => by simpa only [c,Real.norm_eq_abs] using (le_refl |c y|)))
  have hiORe : Integrable (fun y : Spatial.EuclideanSpace3 => (o y).re) := hiO.re
  have heRe : (∫ y : Spatial.EuclideanSpace3, (o y).re) = (∫ y : Spatial.EuclideanSpace3, o y).re := integral_re hiO
  have he (y : Spatial.EuclideanSpace3) : c y - (o y).re = dval y - (H y).re :=
    physicalCompression_sub_ordering_identity b L α A k N F hF hA hbound U G hCompat y
  have hint : (∫ y, c y) - (∫ y, o y).re = (⟪V,T.compLpL 2 volume V⟫_ℂ).re - W := by
    calc
      _ = ∫ y : Spatial.EuclideanSpace3, c y - (o y).re := by rw [integral_sub hiC hiORe,heRe]
      _ = ∫ y : Spatial.EuclideanSpace3, dval y - (H y).re := integral_congr_ae (Eventually.of_forall he)
      _ = _ := by rw [integral_sub hiD hiH,heD,heH]
  have hcint : |∫ y : Spatial.EuclideanSpace3, c y| ≤ ∫ y : Spatial.EuclideanSpace3, |c y| := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm c
  have hoint : |(∫ y : Spatial.EuclideanSpace3, o y).re| ≤ ∫ y : Spatial.EuclideanSpace3, ‖o y‖ :=
    (Complex.abs_re_le_norm _).trans (norm_integral_le_integral_norm o)
  have htri : |(∫ y : Spatial.EuclideanSpace3, c y) - (∫ y : Spatial.EuclideanSpace3, o y).re| ≤
      |∫ y : Spatial.EuclideanSpace3, c y| + |(∫ y : Spatial.EuclideanSpace3, o y).re| := by
    simpa only [Real.norm_eq_abs] using norm_sub_le (∫ y : Spatial.EuclideanSpace3, c y) (∫ y : Spatial.EuclideanSpace3, o y).re
  calc
    _ = |(∫ y : Spatial.EuclideanSpace3, c y) - (∫ y : Spatial.EuclideanSpace3, o y).re| := congrArg abs hint.symm
    _ ≤ |∫ y : Spatial.EuclideanSpace3, c y| + |(∫ y : Spatial.EuclideanSpace3, o y).re| := htri
    _ ≤ (∫ y : Spatial.EuclideanSpace3, |c y|) + ∫ y : Spatial.EuclideanSpace3, ‖o y‖ := add_le_add hcint hoint
    _ ≤ _ := add_le_add hc.2 hoB

/-- full actual empirical polynomial budget, all three errors explicit and
for the same original law fixed before this bounded Borel kernel F. -/
theorem physical_empirical_polynomial_law_bound
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α C D A : ℝ) (k N : ℕ)
    (hL : 0 < L) (hα : 0 < α) (hC : 0 ≤ C) (hN : (N:ℝ) ≤ C*α^2) (hD : (d:ℝ)*α⁻¹^2 ≤ D)
    (F : Coordinates (k+1) → ℝ) (hF : Measurable F) (hA : 0 ≤ A) (hbound : ∀ z, |F z| ≤ A)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hCompat : (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (hG : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (hunit : ‖G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 = 1) :
    let V := (secondQuantization b (physicalFourierUnitary (H := ℂ)).symm).toContinuousLinearEquiv.toContinuousLinearMap.compLpL
      2 volume (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    |(⟪V,(empiricalPolynomialCutoffAction α A (k+1) N F hF hA hbound).compLpL 2 volume V⟫_ℂ).re -
      (∫ f : Spatial.OnePhonon, fieldDensityPolynomial F f ∂localizedCoherentFieldLaw b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)))| ≤
      empiricalCollisionConstant (k+1) C α A +
      2*Real.sqrt ((k+1:ℕ):ℝ)*C^(((k+1:ℕ):ℝ)-1/2)*A *
        Real.sqrt ((α^2)⁻¹ * ∫ y : Spatial.EuclideanSpace3, localizedComplementNumberEnergy b L U y) +
      coherentOrderingErrorConstant (k+1) C D * A * ((d:ℝ)*α⁻¹^2) := by
  let V := (secondQuantization b (physicalFourierUnitary (H := ℂ)).symm).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
  let E := (⟪V,(empiricalPolynomialCutoffAction α A (k+1) N F hF hA hbound).compLpL 2 volume V⟫_ℂ).re
  let E0 := (⟪V,(distinctEmpiricalCutoffAction α A (k+1) N F hF hA hbound).compLpL 2 volume V⟫_ℂ).re
  let W := ∫ f : Spatial.OnePhonon, fieldDensityPolynomial F f ∂localizedCoherentFieldLaw b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
  have hv : ‖V‖^2 = 1 := by rw [secondQuantization_electron_norm,hunit]
  have hc := empiricalPolynomial_electron_collision_bound (Nat.succ_pos k) α C A N hα hC hA hN F hF hbound V
  rw [hv,mul_one] at hc
  have hd := physical_distinct_empirical_law_bound b L α C D A k N hL hα hC hN hD F hF hA hbound U G hCompat hG hunit
  calc
    _ = |(E-E0)+(E0-W)| := by congr 1; ring
    _ ≤ |E-E0|+|E0-W| := abs_add_le _ _
    _ ≤ _ := by linarith [hc,hd]

end Spatial.Analysis

end
end

section

/-! same-law observable budget on the original physical cutoff form vector.
Auxiliary Sobolev/number graphs and physical Fourier cancellation are DERIVED. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons
private local instance : MeasurableSpace Spatial.OnePhonon := borel _
private local instance : BorelSpace Spatial.OnePhonon := ⟨rfl⟩
variable {K J : Type*} {d : ℕ}

/-- Auxiliary basis choices do not change recovery of the original physical state. -/
theorem coherentObservablePhysicalState_inverseFourier
    (B : HilbertBasis K ℂ OneBoson) (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (Y : ElectronPhononSpace) :
    (secondQuantization b (physicalFourierUnitary (H := ℂ)).symm).toContinuousLinearEquiv.toContinuousLinearMap.compLpL
      2 volume (fullSpaceFockFourier B Y) = Y := by
  apply Lp.ext
  filter_upwards [(secondQuantization b (physicalFourierUnitary (H := ℂ)).symm).toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL
    (fullSpaceFockFourier B Y),fullSpaceFockFourier_ae B Y] with x ht hf
  rw [ht,hf]
  change secondQuantization b (physicalFourierUnitary (H := ℂ)).symm
    (secondQuantization B (physicalFourierUnitary (H := ℂ)) (Y x)) = Y x
  rw [secondQuantization_basis_independent b B (physicalFourierUnitary (H := ℂ)).symm,
    secondQuantization_symm,LinearIsometryEquiv.symm_apply_apply]

/-- The electron cutoff action is in the full original Fock-multiplier graph
almost everywhere, not merely a proxy observable. -/
theorem empiricalPolynomialCutoffAction_electron_full_graph {k : ℕ}
    (α A : ℝ) (N : ℕ) (F : Coordinates k → ℝ) (hF : Measurable F)
    (hA : 0 ≤ A) (hbound : ∀ z, |F z| ≤ A) (Y : ElectronPhononSpace)
    (hY : (cutoff Sector N).compLpL 2 volume Y = Y) :
    ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      (Y x,(empiricalPolynomialCutoffAction α A k N F hF hA hbound).compLpL 2 volume Y x) ∈
        (empiricalPolynomialObservable α k F).graph := by
  have hc := (cutoff Sector N).coeFn_compLpL Y
  rw [hY] at hc
  filter_upwards [hc,(empiricalPolynomialCutoffAction α A k N F hF hA hbound).coeFn_compLpL Y] with x hx ht
  rw [ht]
  exact empiricalPolynomialCutoffAction_full_graph α A k N F hF hA hbound (Y x) hx.symm

/-- One original law and number graph, chosen BEFORE every degree and kernel,
with the full physical observable budget. Auxiliary graph hypotheses are
constructed by the verified original joint-law theorem, not added to MAIN. -/
theorem unshiftedCutoffCoherentObservableBudget
    (B : HilbertBasis K ℂ OneBoson) (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (L α C D : ℝ) (N : ℕ) (hL : 0 < L) (hα : 0 < α) (hC : 0 ≤ C)
    (hN : (N:ℝ) ≤ C*α^2) (hD : (d:ℝ)*α⁻¹^2 ≤ D)
    (u : FreeFormDomain) (hcut : (cutoff Sector N).compLp (u.val : ElectronPhononSpace) = u.val)
    (hunit : ‖(u.val : ElectronPhononSpace)‖^2 = 1) :
    let v := fullSpaceFockFourierFormInput B u
    ∃ G : ResidualElectronSobolevSpace BosonicFockSpace,
    ∃ U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3),
      G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) = (v.val : ElectronPhononSpace) ∧
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U = (v.val : ElectronPhononSpace) ∧
      IsProbabilityMeasure (localizedCoherentFieldLaw b L α (v.val : ElectronPhononSpace)) ∧
      ∀ (k : ℕ) (F : Coordinates (k+1) → ℝ) (hF : Measurable F) (A : ℝ) (hA : 0 ≤ A) (hbound : ∀ z, |F z| ≤ A),
        |(⟪(u.val : ElectronPhononSpace),
          (empiricalPolynomialCutoffAction α A (k+1) N F hF hA hbound).compLpL 2 volume (u.val : ElectronPhononSpace)⟫_ℂ).re -
          (∫ f : Spatial.OnePhonon, fieldDensityPolynomial F f ∂localizedCoherentFieldLaw b L α (v.val : ElectronPhononSpace))| ≤
        empiricalCollisionConstant (k+1) C α A +
        2*Real.sqrt ((k+1:ℕ):ℝ)*C^(((k+1:ℕ):ℝ)-1/2)*A *
          Real.sqrt ((α^2)⁻¹ * ∫ y : Spatial.EuclideanSpace3, localizedComplementNumberEnergy b L U y) +
        coherentOrderingErrorConstant (k+1) C D * A * ((d:ℝ)*α⁻¹^2) := by
  let v := fullSpaceFockFourierFormInput B u
  have hc : (cutoff Sector N).compLp (v.val : ElectronPhononSpace) = v.val := by
    change (cutoff Sector N).compLpL 2 volume
      ((secondQuantization B (physicalFourierUnitary (H := ℂ))).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume (u.val : ElectronPhononSpace)) = _
    exact secondQuantization_electron_cutoff B (physicalFourierUnitary (H := ℂ)) N (u.val : ElectronPhononSpace) hcut
  have hu : ‖(v.val : ElectronPhononSpace)‖^2 = 1 := by
    change ‖fullSpaceFockFourier B (u.val : ElectronPhononSpace)‖^2 = 1
    rw [LinearIsometryEquiv.norm_map,hunit]
  obtain ⟨G,U,hG,hU,hrest⟩ := jointCoherentProbabilityLaw b L α hL hα N v hc hu
  have hGc : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) := by rw [hG]; exact hc
  have hGu : ‖G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 = 1 := by rw [hG]; exact hu
  have hCompat : (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) := hU.trans hG.symm
  refine ⟨G,U,hG,hU,?_,?_⟩
  · simpa only [hG] using localizedCoherentFieldLaw_isProbability b L α hL hα N G hGc hGu
  · intro k F hF A hA hbound
    have h := physical_empirical_polynomial_law_bound b L α C D A k N hL hα hC hN hD F hF hA hbound U G hCompat hGc hGu
    have hp : (secondQuantization b (physicalFourierUnitary (H := ℂ)).symm).toContinuousLinearEquiv.toContinuousLinearMap.compLpL
        2 volume (v.val : ElectronPhononSpace) = (u.val : ElectronPhononSpace) :=
      coherentObservablePhysicalState_inverseFourier B b (u.val : ElectronPhononSpace)
    dsimp only at h
    rw [hG,hp] at h
    exact h

end Spatial.Analysis

end
end
