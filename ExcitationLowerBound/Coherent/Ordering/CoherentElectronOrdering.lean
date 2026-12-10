import ExcitationLowerBound.Coherent.Measure.CoherentLawExpectations
import ExcitationLowerBound.Coherent.Ordering.CoherentKernelIntegrability
import ExcitationLowerBound.Coherent.Ordering.CoherentWeightedElectronForms
import ExcitationLowerBound.Coherent.Ordering.UnshiftedExtractionRows
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Basic

/-!
# Coherent Electron Ordering
-/

section

/-! Exact physical Fourier/modulation transport of the literal kernel used
in the original localized coherent law. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d k : ℕ}

/-- The same one-particle map appearing in coherentClassicalField. -/
def physicalObservableFrame (y : Spatial.EuclideanSpace3) : OneBoson ≃ₗᵢ[ℂ] OneBoson :=
  (oneBosonModulation y).trans (physicalFourierUnitary (H := ℂ)).symm

theorem physicalObservableFrame_retained_field
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (y : Spatial.EuclideanSpace3) (z : Fin d → ℂ) :
    physicalObservableFrame y (∑ j : Fin d, z j • b (Sum.inl j)) = coherentClassicalField b (y,z) := by
  change (physicalFourierUnitary (H := ℂ)).symm
    (oneBosonModulation y (∑ j : Fin d, z j • b (Sum.inl j))) = _
  simp only [map_sum,map_smul,coherentClassicalField]

/-- Literal M_F conjugated by the original full coordinate unitary; no
replacement of the Borel kernel by an almost-everywhere equivalence class. -/
def physicalFrameKernelOperator (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (y : Spatial.EuclideanSpace3) (F : Coordinates k → ℝ) (hF : Measurable F)
    {A : ℝ} (hbound : ∀ x, |F x| ≤ A) : AmbientSector k →L[ℂ] AmbientSector k :=
  let T := configurationUnitary b (physicalObservableFrame y) k
  T.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((densityKernelMultiplier F hF hbound).comp T.toContinuousLinearEquiv.toContinuousLinearMap)

theorem physicalFrameKernelOperator_quadratic
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (y : Spatial.EuclideanSpace3)
    (F : Coordinates k → ℝ) (hF : Measurable F) {A : ℝ} (hbound : ∀ x, |F x| ≤ A)
    (v : AmbientSector k) :
    ⟪v,physicalFrameKernelOperator b y F hF hbound v⟫_ℂ =
      ⟪configurationUnitary b (physicalObservableFrame y) k v,
        densityKernelMultiplier F hF hbound (configurationUnitary b (physicalObservableFrame y) k v)⟫_ℂ := by
  let T := configurationUnitary b (physicalObservableFrame y) k
  change ⟪v,T.symm (densityKernelMultiplier F hF hbound (T v))⟫_ℂ = _
  rw [←T.inner_map_map v (T.symm (densityKernelMultiplier F hF hbound (T v))),T.apply_symm_apply]

theorem physicalFrameKernelOperator_norm_le
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (y : Spatial.EuclideanSpace3)
    (F : Coordinates k → ℝ) (hF : Measurable F) {A : ℝ} (hA : 0 ≤ A) (hbound : ∀ x, |F x| ≤ A) :
    ‖physicalFrameKernelOperator b y F hF hbound‖ ≤ A := by
  apply ContinuousLinearMap.opNorm_le_bound _ hA
  intro v
  change ‖(configurationUnitary b (physicalObservableFrame y) k).symm
    (densityKernelMultiplier F hF hbound (configurationUnitary b (physicalObservableFrame y) k v))‖ ≤ A*‖v‖
  rw [LinearIsometryEquiv.norm_map]
  calc
    _ ≤ A*‖configurationUnitary b (physicalObservableFrame y) k v‖ :=
      ((densityKernelMultiplier F hF hbound).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (densityKernelMultiplier_norm_le F hF hA hbound) (norm_nonneg _))
    _ = _ := by rw [LinearIsometryEquiv.norm_map]

/-- The exact physical classical polynomial of the retained/symmetric
operator, in the very field coordinates of the fixed coherent law. -/
theorem physicalFrameKernelOperator_classical_polynomial
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (y : Spatial.EuclideanSpace3)
    (F : Coordinates k → ℝ) (hF : Measurable F) {A : ℝ} (hbound : ∀ x, |F x| ≤ A)
    (z : Fin d → ℂ) :
    let f := ∑ j : Fin d, z j • b (Sum.inl j)
    ⟪rawTensor k (fun _ => f),symmetricWickOperator k
      (retainedObservableOperator b k (physicalFrameKernelOperator b y F hF hbound))
      (rawTensor k (fun _ => f))⟫_ℂ =
      (fieldDensityPolynomial F (coherentClassicalField b (y,z)):ℂ) := by
  dsimp only
  rw [symmetricWickOperator_repeated_quadratic,retainedObservableOperator_field_quadratic,
    physicalFrameKernelOperator_quadratic,configurationUnitary_rawTensor,
    physicalObservableFrame_retained_field,densityKernelMultiplier_quadratic_real,
    ←fieldDensityPolynomial_eq_pairing F hF hbound]

end Spatial.Analysis

end
end

section

/-! Original physical-field Wick/extraction dictionary in the fixed coherent
law, retaining Fourier and moving-frame conjugation explicitly. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d k : ℕ}

/-- Original projected extraction formula for every bounded tensor operator. -/
theorem finiteModeWickExpression_retained_operator_pairing
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (N : ℕ)
    (B : AmbientSector k →L[ℂ] AmbientSector k)
    (u : finiteSectorDomain Sector) (hu : cutoff Sector N u.val = u.val) :
    ⟪u.val,(finiteModeWickExpression b α k B u).val⟫_ℂ =
      ∑ m : Fin (N+1),
        ⟪configurationBlockUnitary m.val k (finiteCutoffRetainedExtraction b α k N u.val m),
          amplify (sectorMeasure m.val) B
            (configurationBlockUnitary m.val k (finiteCutoffRetainedExtraction b α k N u.val m))⟫_ℂ := by
  rw [finiteModeWickExpression_extraction_pairing b α k N B u u hu]
  apply Finset.sum_congr rfl
  intro m hm
  rw [←retainedModeTensorLift_pairing,←configurationBlockUnitary_retained_extraction]

/-- Unsymmetrized repeated-field polynomial used by the native ordering API. -/
theorem physicalFrameKernelOperator_field_polynomial
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (y : Spatial.EuclideanSpace3)
    (F : Coordinates k → ℝ) (hF : Measurable F) {A : ℝ} (hbound : ∀ x, |F x| ≤ A)
    (z : Fin d → ℂ) :
    let f := ∑ j : Fin d, z j • b (Sum.inl j)
    ⟪rawTensor k (fun _ => f),
      retainedObservableOperator b k (physicalFrameKernelOperator b y F hF hbound)
        (rawTensor k (fun _ => f))⟫_ℂ =
      (fieldDensityPolynomial F (coherentClassicalField b (y,z)):ℂ) := by
  have h := physicalFrameKernelOperator_classical_polynomial b y F hF hbound z
  simpa only [symmetricWickOperator_repeated_quadratic] using h

/-- Physical classical kernel versus native Wick in the same moving frame. -/
theorem physicalFrameKernelOperator_coherent_ordering_bound
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (y : Spatial.EuclideanSpace3)
    (α C D : ℝ) (N : ℕ)
    (hα : 0 < α) (hC : 0 ≤ C) (hN : (N:ℝ) ≤ C*α^2) (hD : (d:ℝ)*α⁻¹^2 ≤ D)
    (F : Coordinates k → ℝ) (hF : Measurable F) (A : ℝ) (hA : 0 ≤ A) (hbound : ∀ x, |F x| ≤ A)
    (u : BosonicFockSpace) (hu : cutoff Sector N u = u) :
    let H := fun z : Fin d → ℂ =>
      (fieldDensityPolynomial F (coherentClassicalField b (y,z)):ℂ) *
        (‖finiteModeCoherentEvaluation b α u z‖^2:ℂ)
    Integrable H ∧
      ‖((α^2/Real.pi)^d:ℂ)*(∫ z, H z) -
        ⟪u,(finiteModeWickExpression b α k (physicalFrameKernelOperator b y F hF hbound)
          (unshiftedCutoffFiniteVector N u hu)).val⟫_ℂ‖ ≤
        coherentOrderingErrorConstant k C D * A * ((d:ℝ)*α⁻¹^2) * ‖u‖^2 := by
  have h := symmetricWickOperator_coherent_cutoff_error_norm_le b α C D k N hα hC hN hD
    (retainedObservableOperator b k (physicalFrameKernelOperator b y F hF hbound)) u hu
  simp only [physicalFrameKernelOperator_field_polynomial,
    finiteModeWickExpression_symmetricWickOperator,
    finiteModeWickExpression_retainedObservableOperator] at h
  refine ⟨h.1,h.2.trans ?_⟩
  have hc := coherentOrderingErrorConstant_nonneg k C D hC
  gcongr
  exact (retainedObservableOperator_norm_le b k _).trans
    (physicalFrameKernelOperator_norm_le b y F hF hA hbound)

/-- Exact physical-law polynomial versus the transported original retained
extraction operator; this keeps Fourier/modulation visible in the conclusion. -/
theorem physicalFrame_retainedExtraction_coherent_bound
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (y : Spatial.EuclideanSpace3)
    (α C D : ℝ) (N : ℕ)
    (hα : 0 < α) (hC : 0 ≤ C) (hN : (N:ℝ) ≤ C*α^2) (hD : (d:ℝ)*α⁻¹^2 ≤ D)
    (F : Coordinates k → ℝ) (hF : Measurable F) (A : ℝ) (hA : 0 ≤ A) (hbound : ∀ x, |F x| ≤ A)
    (u : BosonicFockSpace) (hu : cutoff Sector N u = u) :
    let H := fun z : Fin d → ℂ =>
      (fieldDensityPolynomial F (coherentClassicalField b (y,z)):ℂ) *
        (‖finiteModeCoherentEvaluation b α u z‖^2:ℂ)
    Integrable H ∧
      ‖((α^2/Real.pi)^d:ℂ)*(∫ z, H z) -
        ∑ m : Fin (N+1),
          ⟪configurationBlockUnitary m.val k (finiteCutoffRetainedExtraction b α k N u m),
            amplify (sectorMeasure m.val) (physicalFrameKernelOperator b y F hF hbound)
              (configurationBlockUnitary m.val k (finiteCutoffRetainedExtraction b α k N u m))⟫_ℂ‖ ≤
        coherentOrderingErrorConstant k C D * A * ((d:ℝ)*α⁻¹^2) * ‖u‖^2 := by
  have h := physicalFrameKernelOperator_coherent_ordering_bound b y α C D N hα hC hN hD F hF A hA hbound u hu
  have he := finiteModeWickExpression_retained_operator_pairing b α N
    (physicalFrameKernelOperator b y F hF hbound) (unshiftedCutoffFiniteVector N u hu) hu
  change ⟪u,(finiteModeWickExpression b α k (physicalFrameKernelOperator b y F hF hbound)
    (unshiftedCutoffFiniteVector N u hu)).val⟫_ℂ = _ at he
  dsimp only at h ⊢
  rw [he] at h
  exact h

end Spatial.Analysis

end
end

section

/-! Ordering on the original electron-valued cutoff state, with the literal
original extraction block and explicit physical Fourier/modulation operator. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d k : ℕ}

/-- Original retained extraction block in the original residual/extracted chart. -/
def retainedExtractionBlockMap (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (α : ℝ) (k N : ℕ) (m : Fin (N+1)) :
    BosonicFockSpace →L[ℂ] Lp (AmbientSector k) 2 (sectorMeasure m.val) :=
  (configurationBlockUnitary m.val k).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((PiLp.proj 2 (fun m : Fin (N+1) => AmbientSector (m.val+k)) m).comp
      (finiteCutoffRetainedExtraction b α k N))

theorem retainedExtractionBlockMap_apply (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (α : ℝ) (k N : ℕ) (m : Fin (N+1)) (u : BosonicFockSpace) :
    retainedExtractionBlockMap b α k N m u =
      configurationBlockUnitary m.val k (finiteCutoffRetainedExtraction b α k N u m) := rfl

/-- Literal Bochner lift of the original extraction pairing to electron L². -/
def retainedExtractionElectronPairing
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (N : ℕ)
    (B : AmbientSector k →L[ℂ] AmbientSector k) (Y : ElectronPhononSpace) : ℂ :=
  ∑ m : Fin (N+1),
    let V := (retainedExtractionBlockMap b α k N m).compLpL 2 volume Y
    ⟪V,(amplify (sectorMeasure m.val) B).compLpL 2 volume V⟫_ℂ

/-- The original quantum block pairing commutes exactly with electron integration. -/
theorem retainedExtractionElectronPairing_integral
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (N : ℕ)
    (B : AmbientSector k →L[ℂ] AmbientSector k) (Y : ElectronPhononSpace) :
    let Q := fun x : Spatial.EuclideanSpace3 => ∑ m : Fin (N+1),
      ⟪retainedExtractionBlockMap b α k N m (Y x),
        amplify (sectorMeasure m.val) B (retainedExtractionBlockMap b α k N m (Y x))⟫_ℂ
    Integrable Q ∧ (∫ x, Q x) = retainedExtractionElectronPairing b α N B Y := by
  let V (m : Fin (N+1)) := (retainedExtractionBlockMap b α k N m).compLpL 2 volume Y
  let W (m : Fin (N+1)) := (amplify (sectorMeasure m.val) B).compLpL 2 volume (V m)
  let H (x : Spatial.EuclideanSpace3) := ∑ m : Fin (N+1), ⟪V m x,W m x⟫_ℂ
  have hi (m : Fin (N+1)) : Integrable (fun x : Spatial.EuclideanSpace3 => ⟪V m x,W m x⟫_ℂ) :=
    L2.integrable_inner (𝕜 := ℂ) (V m) (W m)
  have hH : Integrable H := integrable_finsetSum _ (fun m hm => hi m)
  have he : H =ᵐ[volume] (fun x : Spatial.EuclideanSpace3 => ∑ m : Fin (N+1),
      ⟪retainedExtractionBlockMap b α k N m (Y x),
        amplify (sectorMeasure m.val) B (retainedExtractionBlockMap b α k N m (Y x))⟫_ℂ) := by
    have hv : ∀ᵐ x ∂volume, ∀ m : Fin (N+1), V m x = retainedExtractionBlockMap b α k N m (Y x) :=
      ae_all_iff.mpr (fun m => (retainedExtractionBlockMap b α k N m).coeFn_compLpL Y)
    have hw : ∀ᵐ x ∂volume, ∀ m : Fin (N+1), W m x = amplify (sectorMeasure m.val) B (V m x) :=
      ae_all_iff.mpr (fun m => (amplify (sectorMeasure m.val) B).coeFn_compLpL (V m))
    filter_upwards [hv,hw] with x hx hy
    dsimp only [H]
    simp only [hx,hy]
  refine ⟨hH.congr he,?_⟩
  rw [←integral_congr_ae he]
  dsimp only [H,retainedExtractionElectronPairing]
  rw [integral_finsetSum _ (fun m hm => hi m)]
  apply Finset.sum_congr rfl
  intro m hm
  rw [L2.inner_def]

/-- Physical-kernel ordering on the original electron-valued cutoff state;
no electron pointwise cutoff or symmetry premise is added to the interface. -/
theorem physicalFrame_retainedExtraction_electron_ordering_bound
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (y : Spatial.EuclideanSpace3)
    (α C D : ℝ) (N : ℕ)
    (hα : 0 < α) (hC : 0 ≤ C) (hN : (N:ℝ) ≤ C*α^2) (hD : (d:ℝ)*α⁻¹^2 ≤ D)
    (F : Coordinates k → ℝ) (hF : Measurable F) (A : ℝ) (hA : 0 ≤ A) (hbound : ∀ x, |F x| ≤ A)
    (Y : ElectronPhononSpace) (hY : (cutoff Sector N).compLpL 2 volume Y = Y) :
    let H := fun z : Fin d → ℂ =>
      (fieldDensityPolynomial F (coherentClassicalField b (y,z)):ℂ) *
        (‖(finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y‖^2:ℂ)
    ‖((α^2/Real.pi)^d:ℂ)*(∫ z, H z) -
      retainedExtractionElectronPairing b α N (physicalFrameKernelOperator b y F hF hbound) Y‖ ≤
        coherentOrderingErrorConstant k C D * A * ((d:ℝ)*α⁻¹^2) * ‖Y‖^2 := by
  let B := physicalFrameKernelOperator b y F hF hbound
  let c : ℂ := ((α^2/Real.pi)^d:ℂ)
  let K := coherentOrderingErrorConstant k C D * A * ((d:ℝ)*α⁻¹^2)
  let q (x : Spatial.EuclideanSpace3) := ∑ m : Fin (N+1),
    ⟪retainedExtractionBlockMap b α k N m (Y x),
      amplify (sectorMeasure m.val) B (retainedExtractionBlockMap b α k N m (Y x))⟫_ℂ
  let h (x : Spatial.EuclideanSpace3) := ∫ z : Fin d → ℂ,
    (fieldDensityPolynomial F (coherentClassicalField b (y,z)):ℂ) *
      (‖finiteModeCoherentEvaluation b α (Y x) z‖^2:ℂ)
  let e (x : Spatial.EuclideanSpace3) := c*h x-q x
  have hh := finiteModeCoherentEvaluation_electron_kernel_interchange b y α hα N F hF A hA hbound Y hY
  have hq := retainedExtractionElectronPairing_integral b α N B Y
  have hie : Integrable e := (hh.1.const_mul c).sub hq.1
  have hcut := (cutoff Sector N).coeFn_compLpL Y
  rw [hY] at hcut
  have hb : ∀ᵐ x ∂volume, ‖e x‖ ≤ K*‖Y x‖^2 := by
    filter_upwards [hcut] with x hx
    have hp := (physicalFrame_retainedExtraction_coherent_bound b y α C D N hα hC hN hD
      F hF A hA hbound (Y x) hx.symm).2
    simpa only [e,h,q,c,K,B,retainedExtractionBlockMap_apply] using hp
  have hir : Integrable (fun x : Spatial.EuclideanSpace3 => K*‖Y x‖^2) :=
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp Y).aestronglyMeasurable).mp (Lp.memLp Y)).const_mul K
  have heint : (∫ x, e x) = c * (∫ z : Fin d → ℂ,
      (fieldDensityPolynomial F (coherentClassicalField b (y,z)):ℂ) *
        (‖(finiteModeCoherentEvaluationCLM b α z).compLpL 2 volume Y‖^2:ℂ)) -
      retainedExtractionElectronPairing b α N B Y := by
    dsimp only [e]
    rw [integral_sub (hh.1.const_mul c) hq.1,integral_const_mul,hq.2,←hh.2]
  calc
    _ = ‖∫ x, e x‖ := congrArg norm heint.symm
    _ ≤ ∫ x, ‖e x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x : Spatial.EuclideanSpace3, K*‖Y x‖^2 := integral_mono_ae hie.norm hir hb
    _ = K*‖Y‖^2 := by rw [integral_const_mul,←l2_norm_sq (𝕜 := ℂ)]

/-- Norm conservation by the original inverse moving frame. -/
theorem inverseFrameLocalizedElectronState_norm_eq
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L : ℝ)
    (Y : ElectronPhononSpace) (y : Spatial.EuclideanSpace3) :
    ‖inverseFrameLocalizedElectronState b L Y y‖ = ‖electronLocalization L y Y‖ := by
  let T := (secondQuantization b (oneBosonModulation y)).symm
  let V := electronLocalization L y Y
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [l2_norm_sq (𝕜 := ℂ),l2_norm_sq (𝕜 := ℂ)]
  apply integral_congr_ae
  filter_upwards [T.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL V] with x hx
  change ‖(T.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume V) x‖^2 = ‖V x‖^2
  rw [hx]
  exact congrArg (fun r : ℝ => r^2) (T.norm_map (V x))

/-- The actual localized physical coherent section obeys the same ordering
bound, weighted by the original localization mass. -/
theorem physicalFrame_retainedExtraction_localized_ordering_bound
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α C D : ℝ) (N : ℕ)
    (hα : 0 < α) (hC : 0 ≤ C) (hN : (N:ℝ) ≤ C*α^2) (hD : (d:ℝ)*α⁻¹^2 ≤ D)
    (F : Coordinates k → ℝ) (hF : Measurable F) (A : ℝ) (hA : 0 ≤ A) (hbound : ∀ x, |F x| ≤ A)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (y : Spatial.EuclideanSpace3) :
    let Y := inverseFrameLocalizedElectronState b L (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) y
    let H := fun z : Fin d → ℂ =>
      (fieldDensityPolynomial F (coherentClassicalField b (y,z)):ℂ) *
        (‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) y z‖^2:ℂ)
    ‖((α^2/Real.pi)^d:ℂ)*(∫ z, H z) -
      retainedExtractionElectronPairing b α N (physicalFrameKernelOperator b y F hF hbound) Y‖ ≤
        coherentOrderingErrorConstant k C D * A * ((d:ℝ)*α⁻¹^2) *
          ‖electronLocalization L y (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))‖^2 := by
  have hc := inverseFrameLocalizedElectronState_cutoff b L N _ hG y
  have h := physicalFrame_retainedExtraction_electron_ordering_bound b y α C D N hα hC hN hD F hF A hA hbound
    (inverseFrameLocalizedElectronState b L (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) y) hc
  rw [inverseFrameLocalizedElectronState_norm_eq] at h
  exact h

end Spatial.Analysis

end
end
