import ExcitationLowerBound.Coherent.Ordering.ElectronEmpiricalCompression
import ExcitationLowerBound.Coherent.Ordering.PhysicalObservableOrdering
import ExcitationLowerBound.Electron.Localization.ElectronLocalizationCutoffInteractionIntegral
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Spatial.Basic

/-!
# Physical Observable Matrix Continuity
-/

section

/-! The actual full-versus-distinct empirical collision bound on original
electron-valued Fock states, with the exact pointwise kernel budget. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons
variable {k : ℕ}

/-- Bochner amplification preserves the actual difference of Fock operators. -/
theorem electronFockOperator_sub_compLpL
    (A B : BosonicFockSpace →L[ℂ] BosonicFockSpace) :
    (A-B).compLpL 2 (volume : Measure Spatial.EuclideanSpace3) =
      A.compLpL 2 volume - B.compLpL 2 volume := by
  apply ContinuousLinearMap.ext
  intro Y
  change (A-B).compLpL 2 volume Y = A.compLpL 2 volume Y-B.compLpL 2 volume Y
  apply Lp.ext
  filter_upwards [(A-B).coeFn_compLpL Y,A.coeFn_compLpL Y,B.coeFn_compLpL Y,
    Lp.coeFn_sub (A.compLpL 2 volume Y) (B.compLpL 2 volume Y)] with x hd ha hb hs
  rw [hd,hs]
  change A (Y x)-B (Y x) = (A.compLpL 2 volume Y) x-(B.compLpL 2 volume Y) x
  rw [ha,hb]

/-- Literal full empirical polynomial versus distinct empirical sum, on the
original electron L² carrier. No state cutoff/domain assumption is introduced
because both bounded actions already contain the actual number cutoff. -/
theorem empiricalPolynomial_electron_collision_bound (hk : 0 < k)
    (α C A : ℝ) (N : ℕ) (hα : 0 < α) (hC : 0 ≤ C) (hA : 0 ≤ A) (hN : (N:ℝ) ≤ C*α^2)
    (F : Coordinates k → ℝ) (hF : Measurable F) (hbound : ∀ z, |F z| ≤ A) (Y : ElectronPhononSpace) :
    |(⟪Y,(empiricalPolynomialCutoffAction α A k N F hF hA hbound).compLpL 2 volume Y⟫_ℂ).re -
      (⟪Y,(distinctEmpiricalCutoffAction α A k N F hF hA hbound).compLpL 2 volume Y⟫_ℂ).re| ≤
      empiricalCollisionConstant k C α A * ‖Y‖^2 := by
  let T := empiricalPolynomialCutoffAction α A k N F hF hA hbound
  let S := distinctEmpiricalCutoffAction α A k N F hF hA hbound
  let K := empiricalCollisionConstant k C α A
  have hd : ‖(T-S).compLpL 2 (volume : Measure Spatial.EuclideanSpace3)‖ ≤ K :=
    (ContinuousLinearMap.norm_compLpL_le (T-S)).trans
      (empiricalPolynomialCutoffAction_sub_distinct_norm_le hk α C A N hα hC hA hN F hF hbound)
  have he : (T-S).compLpL 2 volume Y = T.compLpL 2 volume Y-S.compLpL 2 volume Y := by
    rw [electronFockOperator_sub_compLpL,sub_apply]
  change |(⟪Y,T.compLpL 2 volume Y⟫_ℂ).re - (⟪Y,S.compLpL 2 volume Y⟫_ℂ).re| ≤ K*‖Y‖^2
  rw [←Complex.sub_re,←inner_sub_right,←he]
  calc
    _ ≤ ‖⟪Y,(T-S).compLpL 2 volume Y⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖Y‖*‖(T-S).compLpL 2 volume Y‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
    _ ≤ ‖Y‖*(K*‖Y‖) := mul_le_mul_of_nonneg_left
      (((T-S).compLpL 2 volume).le_opNorm Y |>.trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

end Spatial.Analysis

end
end

section

/-! Exact localization of original bounded Fock observables on the electron
space, including the proved physical moving-frame state. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons

theorem electronLocalization_fockOperator_commute
    (T : BosonicFockSpace →L[ℂ] BosonicFockSpace) (L : ℝ) (y : Spatial.EuclideanSpace3)
    (Y : ElectronPhononSpace) :
    T.compLpL 2 volume (electronLocalization L y Y) = electronLocalization L y (T.compLpL 2 volume Y) := by
  apply Lp.ext
  filter_upwards [T.coeFn_compLpL (electronLocalization L y Y),electronLocalization_ae L y Y,
    electronLocalization_ae L y (T.compLpL 2 volume Y),T.coeFn_compLpL Y] with x ht hy hl hv
  rw [ht,hl,hv,hy]
  exact T.map_smul (electronLocalizationCoefficient L y x:ℂ) (Y x)

theorem electronLocalization_inner_integrable (L : ℝ) (hL : 0 < L) (Y Z : ElectronPhononSpace) :
    Integrable (fun y : Spatial.EuclideanSpace3 => ⟪electronLocalization L y Y,electronLocalization L y Z⟫_ℂ) := by
  have he : (fun y : Spatial.EuclideanSpace3 =>
      ⟪electronLocalizationCenterMass L hL Y y,electronLocalizationCenterMass L hL Z y⟫_ℂ) =ᵐ[volume]
      (fun y => ⟪electronLocalization L y Y,electronLocalization L y Z⟫_ℂ) := by
    filter_upwards [electronLocalizationCenterMass_ae L hL Y,electronLocalizationCenterMass_ae L hL Z] with y hy hz
    rw [hy,hz]
  exact (L2.integrable_inner (𝕜 := ℂ) (electronLocalizationCenterMass L hL Y) (electronLocalizationCenterMass L hL Z)).congr he

/-- Exact complex expectation localization for every bounded original Fock operator. -/
theorem electronLocalization_fockOperator_resolution
    (T : BosonicFockSpace →L[ℂ] BosonicFockSpace) (L : ℝ) (hL : 0 < L) (Y : ElectronPhononSpace) :
    Integrable (fun y : Spatial.EuclideanSpace3 =>
      ⟪electronLocalization L y Y,T.compLpL 2 volume (electronLocalization L y Y)⟫_ℂ) ∧
    (∫ y : Spatial.EuclideanSpace3,
      ⟪electronLocalization L y Y,T.compLpL 2 volume (electronLocalization L y Y)⟫_ℂ) = ⟪Y,T.compLpL 2 volume Y⟫_ℂ := by
  refine ⟨?_,?_⟩
  · simpa only [electronLocalization_fockOperator_commute] using
      electronLocalization_inner_integrable L hL Y (T.compLpL 2 volume Y)
  · simpa only [electronLocalization_fockOperator_commute] using
      electronLocalization_inner_resolution L hL Y (T.compLpL 2 volume Y)

theorem electronLocalization_fockOperator_real_resolution
    (T : BosonicFockSpace →L[ℂ] BosonicFockSpace) (L : ℝ) (hL : 0 < L) (Y : ElectronPhononSpace) :
    Integrable (fun y : Spatial.EuclideanSpace3 =>
      (⟪electronLocalization L y Y,T.compLpL 2 volume (electronLocalization L y Y)⟫_ℂ).re) ∧
    (∫ y : Spatial.EuclideanSpace3,
      (⟪electronLocalization L y Y,T.compLpL 2 volume (electronLocalization L y Y)⟫_ℂ).re) =
      (⟪Y,T.compLpL 2 volume Y⟫_ℂ).re := by
  have h := electronLocalization_fockOperator_resolution T L hL Y
  exact ⟨h.1.re,(integral_re h.1).trans (congrArg Complex.re h.2)⟩

variable {J : Type*} {d : ℕ}

/-- The actual physical moving-frame state is original localization of a
single fixed physical state, independently of the observable kernel. -/
theorem physicalFrameElectronState_inverseFrame_eq_localization
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L : ℝ) (Y : ElectronPhononSpace)
    (y : Spatial.EuclideanSpace3) :
    physicalFrameElectronState b y (inverseFrameLocalizedElectronState b L Y y) =
      electronLocalization L y
        ((secondQuantization b (physicalFourierUnitary (H := ℂ)).symm).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume Y) := by
  rw [physicalFrameElectronState_inverseFrame,electronLocalization_fockOperator_commute]

/-- Bounded original empirical operators therefore localize in the same
physical state used by ordering/compression; no observable-specific state. -/
theorem physicalFrame_fockOperator_real_resolution
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (T : BosonicFockSpace →L[ℂ] BosonicFockSpace)
    (L : ℝ) (hL : 0 < L) (Y : ElectronPhononSpace) :
    let V := (secondQuantization b (physicalFourierUnitary (H := ℂ)).symm).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume Y
    Integrable (fun y : Spatial.EuclideanSpace3 =>
      let Vy := physicalFrameElectronState b y (inverseFrameLocalizedElectronState b L Y y)
      (⟪Vy,T.compLpL 2 volume Vy⟫_ℂ).re) ∧
    (∫ y : Spatial.EuclideanSpace3,
      let Vy := physicalFrameElectronState b y (inverseFrameLocalizedElectronState b L Y y)
      (⟪Vy,T.compLpL 2 volume Vy⟫_ℂ).re) = (⟪V,T.compLpL 2 volume V⟫_ℂ).re := by
  simpa only [physicalFrameElectronState_inverseFrame_eq_localization] using
    electronLocalization_fockOperator_real_resolution T L hL
      ((secondQuantization b (physicalFourierUnitary (H := ℂ)).symm).toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 volume Y)

end Spatial.Analysis

end
end

section

/-! Pointwise localized physical observable ordering in the original state
and kernel coordinates, ready for localization averaging. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d k : ℕ}

/-- Literal physical M_F versus physical G_F on the original localized coherent
section, with its original localization mass and no assumed frame identity. -/
theorem physical_retainedExtraction_localized_ordering_bound
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α C D : ℝ) (N : ℕ)
    (hα : 0 < α) (hC : 0 ≤ C) (hN : (N:ℝ) ≤ C*α^2) (hD : (d:ℝ)*α⁻¹^2 ≤ D)
    (F : Coordinates k → ℝ) (hF : Measurable F) (A : ℝ) (hA : 0 ≤ A) (hbound : ∀ x, |F x| ≤ A)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : (cutoff Sector N).compLp (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
    (y : Spatial.EuclideanSpace3) :
    let c := unitaryImageBasis b (physicalObservableFrame y)
    let V := (secondQuantization b (physicalFourierUnitary (H := ℂ)).symm).toContinuousLinearEquiv.toContinuousLinearMap.compLpL
      2 volume (electronLocalization L y (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)))
    let p := (finiteCutoffRetainedExtraction c α k N).compLpL 2 volume V
    let H := fun z : Fin d → ℂ =>
      (fieldDensityPolynomial F (coherentClassicalField b (y,z)):ℂ) *
        (‖unshiftedLocalizedCoherentSection b L α (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) y z‖^2:ℂ)
    ‖((α^2/Real.pi)^d:ℂ)*(∫ z, H z) -
      ⟪p,(finiteExtractionKernelMultiplier F hF A hbound N).compLpL 2 volume p⟫_ℂ‖ ≤
        coherentOrderingErrorConstant k C D * A * ((d:ℝ)*α⁻¹^2) *
          ‖electronLocalization L y (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))‖^2 := by
  have hc := inverseFrameLocalizedElectronState_cutoff b L N _ hG y
  have h := physicalFrame_retainedExtraction_localized_ordering_bound b L α C D N hα hC hN hD
    F hF A hA hbound G hG y
  dsimp only at h ⊢
  rw [retainedExtractionElectronPairing_physical_kernel b y α N F hF A hbound _ hc,
    physicalFrameElectronState_inverseFrame] at h
  exact h

end Spatial.Analysis

end
end

section

/-! Finite retained row/matrix representation of the original electron
extraction pairing, for localization measurability without norm continuity
assumptions on the full moving-frame unitary. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d k : ℕ}

/-- A fixed original residual annihilation row of the actual extraction. -/
def retainedExtractionRowMap (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (α : ℝ) (k N : ℕ) (m : Fin (N+1)) (I : Fin k → Fin d) :
    BosonicFockSpace →L[ℂ] AmbientSector m.val :=
  (retainedTensorInsertion b m.val k I).adjoint.comp
    ((PiLp.proj 2 (fun m : Fin (N+1) => AmbientSector (m.val+k)) m).comp
      (finiteCutoffExtraction α k N))

theorem retainedExtractionRowMap_apply (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (α : ℝ) (k N : ℕ) (m : Fin (N+1)) (I : Fin k → Fin d) (u : BosonicFockSpace) :
    retainedExtractionRowMap b α k N m I u =
      (retainedTensorInsertion b m.val k I).adjoint (finiteCutoffExtraction α k N u m) := rfl

/-- Exact finite matrix/row expression on every original Fock state. -/
theorem retainedExtractionBlockMap_matrix_pairing
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (N : ℕ)
    (B : AmbientSector k →L[ℂ] AmbientSector k) (m : Fin (N+1)) (u : BosonicFockSpace) :
    ⟪retainedExtractionBlockMap b α k N m u,
      amplify (sectorMeasure m.val) B (retainedExtractionBlockMap b α k N m u)⟫_ℂ =
      ∑ I : Fin k → Fin d, ∑ K : Fin k → Fin d, retainedTensorMatrix b k B I K *
        ⟪retainedExtractionRowMap b α k N m I u,retainedExtractionRowMap b α k N m K u⟫_ℂ := by
  rw [retainedExtractionBlockMap_apply,configurationBlockUnitary_retained_extraction,
    retainedModeTensorLift_pairing]
  simp only [retainedExtractionRowMap_apply]

/-- Exact finite coefficient expression on original electron L² classes. -/
theorem retainedExtractionElectronPairing_matrix
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (N : ℕ)
    (B : AmbientSector k →L[ℂ] AmbientSector k) (Y : ElectronPhononSpace) :
    retainedExtractionElectronPairing b α N B Y =
      ∑ m : Fin (N+1), ∑ I : Fin k → Fin d, ∑ K : Fin k → Fin d,
        retainedTensorMatrix b k B I K *
          ⟪(retainedExtractionRowMap b α k N m I).compLpL 2 volume Y,
            (retainedExtractionRowMap b α k N m K).compLpL 2 volume Y⟫_ℂ := by
  let R (m : Fin (N+1)) (I : Fin k → Fin d) := (retainedExtractionRowMap b α k N m I).compLpL 2 volume Y
  let g (m : Fin (N+1)) (I K : Fin k → Fin d) (x : Spatial.EuclideanSpace3) :=
    retainedTensorMatrix b k B I K * ⟪R m I x,R m K x⟫_ℂ
  let H (x : Spatial.EuclideanSpace3) := ∑ m : Fin (N+1), ∑ I : Fin k → Fin d, ∑ K : Fin k → Fin d, g m I K x
  have hi (m : Fin (N+1)) (I K : Fin k → Fin d) : Integrable (g m I K) :=
    (L2.integrable_inner (𝕜 := ℂ) (R m I) (R m K)).const_mul _
  have he : (fun x : Spatial.EuclideanSpace3 => ∑ m : Fin (N+1),
      ⟪retainedExtractionBlockMap b α k N m (Y x),
        amplify (sectorMeasure m.val) B (retainedExtractionBlockMap b α k N m (Y x))⟫_ℂ) =ᵐ[volume] H := by
    have hc : ∀ᵐ x ∂volume, ∀ m : Fin (N+1), ∀ I : Fin k → Fin d,
        R m I x = retainedExtractionRowMap b α k N m I (Y x) :=
      ae_all_iff.mpr (fun m => ae_all_iff.mpr (fun I => (retainedExtractionRowMap b α k N m I).coeFn_compLpL Y))
    filter_upwards [hc] with x hx
    dsimp only [H,g]
    simp only [retainedExtractionBlockMap_matrix_pairing,←hx]
  calc
    _ = ∫ x : Spatial.EuclideanSpace3, ∑ m : Fin (N+1),
        ⟪retainedExtractionBlockMap b α k N m (Y x),
          amplify (sectorMeasure m.val) B (retainedExtractionBlockMap b α k N m (Y x))⟫_ℂ :=
      (retainedExtractionElectronPairing_integral b α N B Y).2.symm
    _ = ∫ x, H x := integral_congr_ae he
    _ = _ := by
      dsimp only [H,g]
      rw [integral_finsetSum _ (fun m hm => integrable_finsetSum _ (fun I hI => integrable_finsetSum _ (fun K hK => hi m I K)))]
      apply Finset.sum_congr rfl
      intro m hm
      rw [integral_finsetSum _ (fun I hI => integrable_finsetSum _ (fun K hK => hi m I K))]
      apply Finset.sum_congr rfl
      intro I hI
      rw [integral_finsetSum _ (fun K hK => hi m I K)]
      apply Finset.sum_congr rfl
      intro K hK
      rw [integral_const_mul,L2.inner_def]

/-- Only the finite retained matrix needs to be continuous; no norm continuity
of the infinite-dimensional physical frame unitary is assumed. -/
theorem continuous_retainedExtractionElectronPairing {X : Type*} [TopologicalSpace X]
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (N : ℕ)
    (B : X → (AmbientSector k →L[ℂ] AmbientSector k)) (Y : X → ElectronPhononSpace)
    (hB : ∀ I K : Fin k → Fin d, Continuous (fun x => retainedTensorMatrix b k (B x) I K))
    (hY : Continuous Y) : Continuous (fun x => retainedExtractionElectronPairing b α N (B x) (Y x)) := by
  have hr (m : Fin (N+1)) (I : Fin k → Fin d) :=
    ((retainedExtractionRowMap b α k N m I).compLpL 2 volume).continuous.comp hY
  have hc : Continuous (fun x => ∑ m : Fin (N+1), ∑ I : Fin k → Fin d, ∑ K : Fin k → Fin d,
      retainedTensorMatrix b k (B x) I K *
        ⟪(retainedExtractionRowMap b α k N m I).compLpL 2 volume (Y x),
          (retainedExtractionRowMap b α k N m K).compLpL 2 volume (Y x)⟫_ℂ) :=
    continuous_finsetSum _ (fun m hm => continuous_finsetSum _ (fun I hI =>
      continuous_finsetSum _ (fun K hK => (hB I K).mul ((hr m I).inner (𝕜 := ℂ) (hr m K)))))
  exact hc.congr (fun x => (retainedExtractionElectronPairing_matrix b α N (B x) (Y x)).symm)

end Spatial.Analysis

end
end

section

/-! The finite physical kernel matrix is continuous in localization, without
assuming norm continuity of the full infinite-dimensional frame unitary. -/
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace Classical
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d k : ℕ}

theorem continuous_physicalObservableFrame_orbit (f : OneBoson) :
    Continuous (fun y : Spatial.EuclideanSpace3 => physicalObservableFrame y f) := by
  change Continuous (fun y : Spatial.EuclideanSpace3 =>
    (physicalFourierUnitary (H := ℂ)).symm (physicalFourierUnitary
      (StrongCoupling.Analysis.Sobolev.lpTranslation 2 y ((physicalFourierUnitary (H := ℂ)).symm f))))
  simpa only [LinearIsometryEquiv.symm_apply_apply] using
    StrongCoupling.Analysis.Sobolev.continuous_lpTranslation_orbit 2 (by norm_num) ((physicalFourierUnitary (H := ℂ)).symm f)

theorem continuous_physicalRetainedTensorMode
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (k : ℕ) (I : Fin k → Fin d) :
    Continuous (fun y : Spatial.EuclideanSpace3 =>
      rawTensor k (fun j => physicalObservableFrame y (b (Sum.inl (I j))))) :=
  (rawTensorContinuous k).cont.comp
    (continuous_pi (fun j => continuous_physicalObservableFrame_orbit (b (Sum.inl (I j)))))

theorem continuous_physicalFrameKernel_matrix
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (F : Coordinates k → ℝ)
    (hF : Measurable F) {A : ℝ} (hbound : ∀ x, |F x| ≤ A) (I K : Fin k → Fin d) :
    Continuous (fun y : Spatial.EuclideanSpace3 =>
      retainedTensorMatrix b k (physicalFrameKernelOperator b y F hF hbound) I K) := by
  have hc := (continuous_physicalRetainedTensorMode b k I).inner (𝕜 := ℂ)
    ((densityKernelMultiplier F hF hbound).continuous.comp (continuous_physicalRetainedTensorMode b k K))
  apply hc.congr
  intro y
  rw [physicalFrameKernelOperator_eq_tensorConjugate,retainedTensorMatrix_tensorUnitaryConjugate]
  rfl

theorem continuous_inverseFrameLocalizedElectronState_of_graph
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L : ℝ)
    (G : ResidualElectronSobolevSpace BosonicFockSpace) :
    Continuous (fun y : Spatial.EuclideanSpace3 =>
      inverseFrameLocalizedElectronState b L (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) y) := by
  have h := (residualElectronComponentCLM (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)).continuous.comp
    (continuous_inverseFrameLocalizedElectronGraph b L G)
  exact h.congr (fun y => inverseFrameLocalizedElectronGraph_zero b L G y)

/-- The actual original quantum pairing is continuous in localization. -/
theorem continuous_localizedPhysicalRetainedPairing
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (N : ℕ)
    (F : Coordinates k → ℝ) (hF : Measurable F) {A : ℝ} (hbound : ∀ x, |F x| ≤ A)
    (G : ResidualElectronSobolevSpace BosonicFockSpace) :
    Continuous (fun y : Spatial.EuclideanSpace3 =>
      retainedExtractionElectronPairing b α N (physicalFrameKernelOperator b y F hF hbound)
        (inverseFrameLocalizedElectronState b L (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) y)) := by
  apply continuous_retainedExtractionElectronPairing b α N
  · exact continuous_physicalFrameKernel_matrix b F hF hbound
  · exact continuous_inverseFrameLocalizedElectronState_of_graph b L G

end Spatial.Analysis

end
end
