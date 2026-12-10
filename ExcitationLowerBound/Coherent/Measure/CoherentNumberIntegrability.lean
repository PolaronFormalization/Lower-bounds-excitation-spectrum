import ExcitationLowerBound.Coherent.Measure.CoherentJointResolutions
import ExcitationLowerBound.Coherent.Measure.ElectronLocalizationGraphContinuity
import ExcitationLowerBound.Coherent.Measure.PhysicalElectronSobolevGraph
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Coherent.FiniteModeComplementNumberResolution
import StrongCoupling.Spatial.Fock.BochnerGraph

/-!
# Coherent Number Integrability
-/

section

/-! Actual Bochner number-graph coefficients and finite coherent sections.
All output maps are the original number-domain inclusion and root-number map. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d : ℕ}

/-- The physical root-number domain admits a representative in the original
complete pointwise number graph, through its existing Bochner unitary. -/
theorem exists_electronNumberGraph_lift (u : ElectronPhononSpace)
    (hu : u ∈ (physicalNumberPower (1/2 : ℝ)).domain) :
    ∃ U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3),
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U = u := by
  have he : (bochnerNumberPower (volume : Measure Spatial.EuclideanSpace3) Sector (1/2 : ℝ)).domain =
      (bochnerShiftedNumberPower (volume : Measure Spatial.EuclideanSpace3) Sector (1/2 : ℝ)).domain := by
    rw [bochnerNumberPower_domain_map,bochnerShiftedNumberPower_domain_map,
      numberPower_domain_eq _ _ (by norm_num)]
  let V : PhysicalNumberDomain (1/2) (by norm_num) :=
    show (bochnerShiftedNumberPower (volume : Measure Spatial.EuclideanSpace3) Sector (1/2 : ℝ)).domain from
      ⟨u,he ▸ hu⟩
  let U := (physicalNumberGraphBochnerUnitary (1/2) (by norm_num)).symm V
  refine ⟨U,?_⟩
  have h := numberGraphBochnerUnitary_inclusion (volume : Measure Spatial.EuclideanSpace3)
    Sector (1/2) (by norm_num) U
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  change u = (numberDomainInclusion Sector (1/2) (by norm_num)).compLpL 2 volume U at h
  calc
    _ = (numberDomainInclusion Sector (1/2) (by norm_num)).compLpL 2 volume U := by
      apply Lp.ext
      filter_upwards [(numberDomainEmbedding (1/2) (by norm_num)).coeFn_compLpL U,
        (numberDomainInclusion Sector (1/2) (by norm_num)).coeFn_compLpL U] with x ha hb
      rw [ha,hb,numberDomainEmbedding_apply,numberDomainInclusion_apply]
      rfl
    _ = u := h.symm

/-- Residual occupation coefficient in the actual electron L²(number graph). -/
def finiteModeElectronNumberCoefficient (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (p : Fin d → ℕ) :
    Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3) →L[ℂ]
      Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (finiteModeNumberGraphCoefficientCLM b p).compLpL 2 volume

theorem finiteModeElectronNumberCoefficient_embedding
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (p : Fin d → ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume
      (finiteModeElectronNumberCoefficient b p U) =
    (complementOccupationFock b).toSubmodule.subtypeL.compLpL 2 volume
      ((finiteModeElectronCoefficientCLM b p).compLpL 2 volume
        ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U)) := by
  apply Lp.ext
  filter_upwards [(numberDomainEmbedding (1/2) (by norm_num)).coeFn_compLpL
      (finiteModeElectronNumberCoefficient b p U),
    (finiteModeNumberGraphCoefficientCLM b p).coeFn_compLpL U,
    (complementOccupationFock b).toSubmodule.subtypeL.coeFn_compLpL
      ((finiteModeElectronCoefficientCLM b p).compLpL 2 volume
        ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U)),
    (finiteModeElectronCoefficientCLM b p).coeFn_compLpL
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U),
    (numberDomainEmbedding (1/2) (by norm_num)).coeFn_compLpL U] with x he hc hs hp hu
  change (finiteModeElectronNumberCoefficient b p U) x =
    finiteModeNumberGraphCoefficient b p (U x) at hc
  rw [he,hc,hs,hp,hu]
  exact finiteModeNumberGraphCoefficient_embedding b p (U x)

/-- Finite coherent section valued in the original electron number graph. -/
def finiteCoherentElectronNumberSection (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (α : ℝ) (N : ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (z : Fin d → ℂ) : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3) :=
  finiteCoherentExpansion (finiteModeHardOccupations d N)
    (fun p => finiteModeElectronNumberCoefficient b p U) (α • z)

/-- Exact Gaussian resolution of the genuine residual root-number output. -/
theorem finiteCoherentElectronNumberSection_resolution
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (α : ℝ) (hα : 0 < α) (N : ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Integrable (fun z : Fin d → ℂ => ‖numberHalfMap.compLpL 2 volume
      (finiteCoherentElectronNumberSection b α N U z)‖^2) ∧
    (α^2/Real.pi)^d * (∫ z : Fin d → ℂ, ‖numberHalfMap.compLpL 2 volume
      (finiteCoherentElectronNumberSection b α N U z)‖^2) =
      ∑ p ∈ finiteModeHardOccupations d N,
        ‖numberHalfMap.compLpL 2 volume (finiteModeElectronNumberCoefficient b p U)‖^2 :=
  finiteCoherentExpansion_operator_resolution_scaled α hα (finiteModeHardOccupations d N)
    (fun p => finiteModeElectronNumberCoefficient b p U) (numberHalfMap.compLpL 2 volume)

end Spatial.Analysis

end
end

section

/-! Localization and moving-frame continuity in the original electron
number-half graph, with the original physical vector under its inclusion. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d : ℕ}

theorem exists_continuous_localized_electronNumberGraph (L : ℝ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    ∃ V : Spatial.EuclideanSpace3 → Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3),
      Continuous V ∧ ∀ y,
        (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume (V y) =
          electronLocalization L y ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) ∧
        V y =ᵐ[volume] (fun x => (electronLocalizationCoefficient L y x:ℂ) • U x) := by
  obtain ⟨C,D,hC0,hD0,hC,hD⟩ := exists_electronLocalization_graph_bounds L
  let c (y x : Spatial.EuclideanSpace3) : ℂ := electronLocalizationCoefficient L y x
  have hc : Continuous (fun p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3 => c p.1 p.2) :=
    Complex.continuous_ofReal.comp (electronLocalizationCoefficient_continuous L)
  let V (y : Spatial.EuclideanSpace3) := boundedMultiplier (c y)
    (hc.comp (continuous_const.prodMk continuous_id)).measurable
    (Eventually.of_forall (hC y)) U
  refine ⟨V,continuous_electron_boundedMultiplier_parameter c hc hC0 hC U,fun y => ⟨?_,?_⟩⟩
  · apply Lp.ext
    filter_upwards [(numberDomainEmbedding (1/2) (by norm_num)).coeFn_compLpL (V y),
      boundedMultiplier_ae (c y) (hc.comp (continuous_const.prodMk continuous_id)).measurable
        (Eventually.of_forall (hC y)) U,
      electronLocalization_ae L y ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U),
      (numberDomainEmbedding (1/2) (by norm_num)).coeFn_compLpL U] with x he hv hl hu
    change c y x • U x = V y x at hv
    rw [he,← hv,map_smul,hl,hu]
  · exact (boundedMultiplier_ae (c y) (hc.comp (continuous_const.prodMk continuous_id)).measurable
      (Eventually.of_forall (hC y)) U).symm

def localizedElectronNumberGraph (L : ℝ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :=
  Classical.choose (exists_continuous_localized_electronNumberGraph L U)

theorem continuous_localizedElectronNumberGraph (L : ℝ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Continuous (localizedElectronNumberGraph L U) :=
  (Classical.choose_spec (exists_continuous_localized_electronNumberGraph L U)).1

theorem localizedElectronNumberGraph_embedding (L : ℝ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) (y : Spatial.EuclideanSpace3) :
    (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume (localizedElectronNumberGraph L U y) =
      electronLocalization L y ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) :=
  ((Classical.choose_spec (exists_continuous_localized_electronNumberGraph L U)).2 y).1

theorem localizedElectronNumberGraph_ae (L : ℝ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) (y : Spatial.EuclideanSpace3) :
    localizedElectronNumberGraph L U y =ᵐ[volume]
      (fun x => (electronLocalizationCoefficient L y x:ℂ) • U x) :=
  ((Classical.choose_spec (exists_continuous_localized_electronNumberGraph L U)).2 y).2

/-- The moving inverse frame uses the same original graph unitary already
verified on the physical Fock carrier. -/
def inverseFrameLocalizedElectronNumberGraph (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (L : ℝ) (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (y : Spatial.EuclideanSpace3) : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (secondQuantizationNumberGraph b (oneBosonModulation y)).symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL
    2 volume (localizedElectronNumberGraph L U y)

theorem inverseFrameLocalizedElectronNumberGraph_embedding
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L : ℝ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) (y : Spatial.EuclideanSpace3) :
    (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume
      (inverseFrameLocalizedElectronNumberGraph b L U y) =
    inverseFrameLocalizedElectronState b L ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) y := by
  let V := localizedElectronNumberGraph L U y
  have he := localizedElectronNumberGraph_embedding L U y
  apply Lp.ext
  filter_upwards [(numberDomainEmbedding (1/2) (by norm_num)).coeFn_compLpL
      (inverseFrameLocalizedElectronNumberGraph b L U y),
    (secondQuantizationNumberGraph b (oneBosonModulation y)).symm.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL V,
    (secondQuantization b (oneBosonModulation y)).symm.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL
      (electronLocalization L y ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U)),
    (numberDomainEmbedding (1/2) (by norm_num)).coeFn_compLpL V] with x hi hv hs hemb
  change inverseFrameLocalizedElectronNumberGraph b L U y x =
    (secondQuantizationNumberGraph b (oneBosonModulation y)).symm (V x) at hv
  change inverseFrameLocalizedElectronState b L ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) y x =
    (secondQuantization b (oneBosonModulation y)).symm
      (electronLocalization L y ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) x) at hs
  rw [hi,hv,hs]
  rw [he] at hemb
  rw [hemb]
  apply (secondQuantization b (oneBosonModulation y)).injective
  rw [LinearIsometryEquiv.apply_symm_apply,← secondQuantizationNumberGraph_embedding,
    LinearIsometryEquiv.apply_symm_apply]

theorem continuous_inverseFrameLocalizedElectronNumberGraph
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L : ℝ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Continuous (inverseFrameLocalizedElectronNumberGraph b L U) := by
  let T (y : Spatial.EuclideanSpace3) :
      Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3) →ₗᵢ[ℂ]
        Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3) :=
    { toLinearMap := ((secondQuantizationNumberGraph b (oneBosonModulation y)).symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL
        2 volume).toLinearMap
      norm_map' := fun V => electron_compLp_unitary_norm _ V }
  let V := localizedElectronNumberGraph L U
  have hV := continuous_localizedElectronNumberGraph L U
  have hT (W : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
      Continuous (fun y => T y W) := continuous_coherentInverseFrame_electronNumberGraph b W
  apply continuous_iff_continuousAt.mpr
  intro y₀
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ₁,hδ₁,h₁⟩ := Metric.continuousAt_iff.mp (hV.continuousAt (x := y₀)) (ε/2) (by linarith)
  obtain ⟨δ₂,hδ₂,h₂⟩ := Metric.continuousAt_iff.mp ((hT (V y₀)).continuousAt (x := y₀)) (ε/2) (by linarith)
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,fun y hy => ?_⟩
  have hi := h₁ (lt_of_lt_of_le hy (min_le_left _ _))
  have ht := h₂ (lt_of_lt_of_le hy (min_le_right _ _))
  change dist (T y (V y)) (T y₀ (V y₀)) < ε
  calc
    _ ≤ dist (T y (V y)) (T y (V y₀)) + dist (T y (V y₀)) (T y₀ (V y₀)) := dist_triangle _ _ _
    _ = dist (V y) (V y₀) + dist (T y (V y₀)) (T y₀ (V y₀)) := by rw [(T y).dist_map]
    _ < ε := by linarith

def localizedFiniteCoherentElectronNumberSection (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson)
    (L α : ℝ) (N : ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (p : Spatial.EuclideanSpace3 × (Fin d → ℂ)) :=
  finiteCoherentElectronNumberSection b α N (inverseFrameLocalizedElectronNumberGraph b L U p.1) p.2

theorem continuous_localizedFiniteCoherentElectronNumberSection
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (N : ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Continuous (localizedFiniteCoherentElectronNumberSection b L α N U) :=
  continuous_finiteCoherentExpansion_parameters α (finiteModeHardOccupations d N)
    (fun y p => finiteModeElectronNumberCoefficient b p (inverseFrameLocalizedElectronNumberGraph b L U y))
    (fun p => (finiteModeElectronNumberCoefficient b p).continuous.comp
      (continuous_inverseFrameLocalizedElectronNumberGraph b L U))

/-- The number-graph section is the original coherent vector under the
original residual Fock inclusion; hard cutoff is the only truncation premise. -/
theorem localizedFiniteCoherentElectronNumberSection_embedding
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (N : ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hU : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U)
    (y : Spatial.EuclideanSpace3) (z : Fin d → ℂ) :
    (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume
      (localizedFiniteCoherentElectronNumberSection b L α N U (y,z)) =
    (complementOccupationFock b).toSubmodule.subtypeL.compLpL 2 volume
      (unshiftedLocalizedCoherentSection b L α
        ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) y z) := by
  let A := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 (volume : Measure Spatial.EuclideanSpace3)
  let S := (complementOccupationFock b).toSubmodule.subtypeL.compLpL 2 (volume : Measure Spatial.EuclideanSpace3)
  let V := inverseFrameLocalizedElectronNumberGraph b L U y
  let Y := inverseFrameLocalizedElectronState b L (A U) y
  have hv : A V = Y := inverseFrameLocalizedElectronNumberGraph_embedding b L U y
  have hY : (cutoff Sector N).compLpL 2 volume Y = Y :=
    inverseFrameLocalizedElectronState_cutoff b L N (A U) hU y
  change A (finiteCoherentExpansion (finiteModeHardOccupations d N)
    (fun p => finiteModeElectronNumberCoefficient b p V) (α • z)) = _
  rw [map_finiteCoherentExpansion]
  calc
    _ = finiteCoherentExpansion (finiteModeHardOccupations d N)
        (fun p => S ((finiteModeElectronCoefficientCLM b p).compLpL 2 volume Y)) (α • z) := by
      congr 1
      funext p
      change (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume
        (finiteModeElectronNumberCoefficient b p V) = _
      rw [finiteModeElectronNumberCoefficient_embedding]
      rw [show (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume V = Y from hv]
    _ = S (finiteCoherentExpansion (finiteModeHardOccupations d N)
        (fun p => (finiteModeElectronCoefficientCLM b p).compLpL 2 volume Y) (α • z)) :=
      (map_finiteCoherentExpansion S _ _ _).symm
    _ = _ := by
      rw [← finiteModeCoherentEvaluation_electron_eq_finite b N α z Y hY]
      rfl

/-- Fixed-center number resolution of the actual localized section. -/
theorem localizedFiniteCoherentElectronNumberSection_resolution
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (hα : 0 < α) (N : ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (y : Spatial.EuclideanSpace3) :
    Integrable (fun z : Fin d → ℂ => ‖numberHalfMap.compLpL 2 volume
      (localizedFiniteCoherentElectronNumberSection b L α N U (y,z))‖^2) ∧
    (α^2/Real.pi)^d * (∫ z : Fin d → ℂ, ‖numberHalfMap.compLpL 2 volume
      (localizedFiniteCoherentElectronNumberSection b L α N U (y,z))‖^2) =
      ∑ p ∈ finiteModeHardOccupations d N, ‖numberHalfMap.compLpL 2 volume
        (finiteModeElectronNumberCoefficient b p (inverseFrameLocalizedElectronNumberGraph b L U y))‖^2 :=
  finiteCoherentElectronNumberSection_resolution b α hα N (inverseFrameLocalizedElectronNumberGraph b L U y)

end Spatial.Analysis

end
end

section

/-! Outer residual-number integrability from scalar localization on the
original complete number graph, followed by the exact Gaussian resolution. -/
noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*} {d : ℕ}

/-- Graph coordinates are used only as a norm isometry to reuse the verified
localization integral; they do not replace the physical vector or number map. -/
theorem localizedElectronNumberGraph_mass_resolution (L : ℝ) (hL : 0 < L)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Integrable (fun y : Spatial.EuclideanSpace3 => ‖localizedElectronNumberGraph L U y‖^2) ∧
      (∫ y : Spatial.EuclideanSpace3, ‖localizedElectronNumberGraph L U y‖^2) = ‖U‖^2 := by
  let A := phononNumberFormGraphCoordinates.toContinuousLinearEquiv.toContinuousLinearMap
  have he (y : Spatial.EuclideanSpace3) : A.compLpL 2 volume (localizedElectronNumberGraph L U y) =
      electronLocalization L y (A.compLpL 2 volume U) := by
    apply Lp.ext
    filter_upwards [A.coeFn_compLpL (localizedElectronNumberGraph L U y),
      localizedElectronNumberGraph_ae L U y,
      electronLocalization_ae L y (A.compLpL 2 volume U),A.coeFn_compLpL U] with x ha hv hl hu
    rw [ha,hv,map_smul,hl,hu]
  have hnorm (V : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
      ‖A.compLpL 2 volume V‖ = ‖V‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [l2_norm_sq (𝕜 := ℂ),l2_norm_sq (𝕜 := ℂ)]
    apply integral_congr_ae
    filter_upwards [A.coeFn_compLpL V] with x hx
    rw [hx]
    exact congrArg (fun r : ℝ => r^2) (phononNumberFormGraphCoordinates.norm_map (V x))
  have hn (y : Spatial.EuclideanSpace3) : ‖localizedElectronNumberGraph L U y‖ =
      ‖electronLocalization L y (A.compLpL 2 volume U)‖ := by
    exact (hnorm (localizedElectronNumberGraph L U y)).symm.trans (congrArg norm (he y))
  have hm := electronLocalization_mass_resolution L hL (A.compLpL 2 volume U)
  simpa only [← hn,hnorm] using hm

theorem inverseFrameLocalizedElectronNumberGraph_norm
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L : ℝ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) (y : Spatial.EuclideanSpace3) :
    ‖inverseFrameLocalizedElectronNumberGraph b L U y‖ = ‖localizedElectronNumberGraph L U y‖ :=
  electron_compLp_unitary_norm _ _

/-- Each actual residual root-number coefficient has a finite outer integral. -/
theorem finiteModeElectronNumberCoefficient_energy_integrable
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L : ℝ) (hL : 0 < L) (p : Fin d → ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Integrable (fun y : Spatial.EuclideanSpace3 => ‖numberHalfMap.compLpL 2 volume
      (finiteModeElectronNumberCoefficient b p (inverseFrameLocalizedElectronNumberGraph b L U y))‖^2) := by
  let T := (numberHalfMap.compLpL 2 (volume : Measure Spatial.EuclideanSpace3)).comp
    (finiteModeElectronNumberCoefficient b p)
  have hc : Continuous (fun y : Spatial.EuclideanSpace3 =>
      ‖T (inverseFrameLocalizedElectronNumberGraph b L U y)‖^2) :=
    (T.continuous.comp (continuous_inverseFrameLocalizedElectronNumberGraph b L U)).norm.pow 2
  apply ((localizedElectronNumberGraph_mass_resolution L hL U).1.const_mul (‖T‖^2)).mono' hc.aestronglyMeasurable
  exact Eventually.of_forall (fun y => by
    change ‖‖T (inverseFrameLocalizedElectronNumberGraph b L U y)‖^2‖ ≤
      ‖T‖^2 * ‖localizedElectronNumberGraph L U y‖^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have ht := T.le_opNorm (inverseFrameLocalizedElectronNumberGraph b L U y)
    rw [inverseFrameLocalizedElectronNumberGraph_norm] at ht
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) ht 2)

/-- Exact finite residual-number resolution, jointly in localization center
and coherent parameter; the outer integral is proved finite. -/
theorem localizedFiniteCoherentElectronNumberSection_joint_resolution
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (hL : 0 < L) (hα : 0 < α) (N : ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Integrable (fun p : Spatial.EuclideanSpace3 × (Fin d → ℂ) => ‖numberHalfMap.compLpL 2 volume
      (localizedFiniteCoherentElectronNumberSection b L α N U p)‖^2)
      ((volume : Measure Spatial.EuclideanSpace3).prod volume) ∧
    (α^2/Real.pi)^d * (∫ p : Spatial.EuclideanSpace3 × (Fin d → ℂ), ‖numberHalfMap.compLpL 2 volume
      (localizedFiniteCoherentElectronNumberSection b L α N U p)‖^2
        ∂((volume : Measure Spatial.EuclideanSpace3).prod volume)) =
    ∫ y : Spatial.EuclideanSpace3, ∑ h ∈ finiteModeHardOccupations d N, ‖numberHalfMap.compLpL 2 volume
      (finiteModeElectronNumberCoefficient b h (inverseFrameLocalizedElectronNumberGraph b L U y))‖^2 := by
  let C : ℝ := (α^2/Real.pi)^d
  let f (p : Spatial.EuclideanSpace3 × (Fin d → ℂ)) : ℝ := ‖numberHalfMap.compLpL 2 volume
    (localizedFiniteCoherentElectronNumberSection b L α N U p)‖^2
  let g (y : Spatial.EuclideanSpace3) : ℝ := ∑ h ∈ finiteModeHardOccupations d N, ‖numberHalfMap.compLpL 2 volume
    (finiteModeElectronNumberCoefficient b h (inverseFrameLocalizedElectronNumberGraph b L U y))‖^2
  have hC : 0 < C := by dsimp [C]; positivity
  have hg (y) := localizedFiniteCoherentElectronNumberSection_resolution b L α hα N U y
  have hi (y : Spatial.EuclideanSpace3) : (∫ z : Fin d → ℂ, f (y,z)) = C⁻¹*g y :=
    ((inv_mul_eq_iff_eq_mul₀ hC.ne').mpr (hg y).2.symm).symm
  have hnorm (y : Spatial.EuclideanSpace3) : (∫ z : Fin d → ℂ, ‖f (y,z)‖) = C⁻¹*g y := by
    simpa only [f,Real.norm_eq_abs,abs_pow,abs_norm] using hi y
  have hgi : Integrable g := integrable_finsetSum _ (fun h _ =>
    finiteModeElectronNumberCoefficient_energy_integrable b L hL h U)
  have hc : Continuous f := ((numberHalfMap.compLpL 2 (volume : Measure Spatial.EuclideanSpace3)).continuous.comp
    (continuous_localizedFiniteCoherentElectronNumberSection b L α N U)).norm.pow 2
  have hf : Integrable f ((volume : Measure Spatial.EuclideanSpace3).prod volume) := by
    apply (integrable_prod_iff hc.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall (fun y => (hg y).1),?_⟩
    simp_rw [hnorm]
    exact hgi.const_mul _
  refine ⟨hf,?_⟩
  change C*(∫ p, f p ∂((volume : Measure Spatial.EuclideanSpace3).prod volume)) = ∫ y, g y
  rw [integral_prod _ hf]
  simp_rw [hi]
  rw [integral_const_mul,← mul_assoc,mul_inv_cancel₀ hC.ne',one_mul]

/-- The finite residual coefficient energy is the actual electron Bochner
form N minus the selected modal annihilator forms. -/
theorem finiteModeElectronComplementNumberEnergy_eq_finite
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (N : ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hU : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) :
    ‖numberHalfMap.compLpL 2 volume U‖^2 -
      (∑ j : Fin d, ‖(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U‖^2) =
      ∑ p ∈ finiteModeHardOccupations d N, ‖numberHalfMap.compLpL 2 volume
        (finiteModeElectronNumberCoefficient b p U)‖^2 := by
  have hcut := (cutoff Sector N).coeFn_compLpL
    ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U)
  rw [hU] at hcut
  have hA : ∀ᵐ x ∂volume, ∀ j : Fin d,
      (ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U x =
        ordinaryAnnihilationHalfMap (b (Sum.inl j)) (U x) :=
    ae_all_iff.mpr (fun j => (ordinaryAnnihilationHalfMap (b (Sum.inl j))).coeFn_compLpL U)
  have hC : ∀ᵐ x ∂volume, ∀ p : Fin d → ℕ,
      numberHalfMap.compLpL 2 volume (finiteModeElectronNumberCoefficient b p U) x =
        numberHalfMap (finiteModeNumberGraphCoefficient b p (U x)) := by
    apply ae_all_iff.mpr
    intro p
    filter_upwards [numberHalfMap.coeFn_compLpL (finiteModeElectronNumberCoefficient b p U),
      (finiteModeNumberGraphCoefficientCLM b p).coeFn_compLpL U] with x hn hc
    change finiteModeElectronNumberCoefficient b p U x = finiteModeNumberGraphCoefficient b p (U x) at hc
    rw [hn,hc]
  have hiN : Integrable (fun x : Spatial.EuclideanSpace3 => ‖numberHalfMap.compLpL 2 volume U x‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).mp (Lp.memLp _)
  have hiA (j : Fin d) : Integrable (fun x : Spatial.EuclideanSpace3 =>
      ‖(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U x‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).mp (Lp.memLp _)
  have hiC (p : Fin d → ℕ) : Integrable (fun x : Spatial.EuclideanSpace3 =>
      ‖numberHalfMap.compLpL 2 volume (finiteModeElectronNumberCoefficient b p U) x‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).mp (Lp.memLp _)
  have he : (fun x : Spatial.EuclideanSpace3 => ‖numberHalfMap.compLpL 2 volume U x‖^2 -
      ∑ j : Fin d, ‖(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U x‖^2) =ᵐ[volume]
    (fun x => ∑ p ∈ finiteModeHardOccupations d N,
      ‖numberHalfMap.compLpL 2 volume (finiteModeElectronNumberCoefficient b p U) x‖^2) := by
    filter_upwards [hcut,(numberDomainEmbedding (1/2) (by norm_num)).coeFn_compLpL U,
      numberHalfMap.coeFn_compLpL U,hA,hC] with x hs hu hn ha hc
    rw [hu] at hs
    have hphysical : cutoff Sector N (numberDomainEmbedding (1/2) (by norm_num) (U x)) =
        numberDomainEmbedding (1/2) (by norm_num) (U x) := hs.symm
    simp_rw [hn,ha,hc]
    exact finiteModeComplementNumberEnergy_eq_finite b N (U x) hphysical
  have hint := integral_congr_ae he
  rw [integral_sub hiN (integrable_finsetSum _ (fun j _ => hiA j)),
    integral_finsetSum _ (fun j _ => hiA j),integral_finsetSum _ (fun p _ => hiC p)] at hint
  simpa only [← l2_norm_sq (𝕜 := ℂ)] using hint

/-- The joint original residual number resolution, with its right-hand side
identified as the moving physical complementary-number quadratic form. -/
theorem localizedFiniteCoherentElectronNumberSection_physical_resolution
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (L α : ℝ) (hL : 0 < L) (hα : 0 < α) (N : ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hU : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) :
    (α^2/Real.pi)^d * (∫ p : Spatial.EuclideanSpace3 × (Fin d → ℂ), ‖numberHalfMap.compLpL 2 volume
      (localizedFiniteCoherentElectronNumberSection b L α N U p)‖^2
        ∂((volume : Measure Spatial.EuclideanSpace3).prod volume)) =
    ∫ y : Spatial.EuclideanSpace3, ‖numberHalfMap.compLpL 2 volume (inverseFrameLocalizedElectronNumberGraph b L U y)‖^2 -
      ∑ j : Fin d, ‖(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume
        (inverseFrameLocalizedElectronNumberGraph b L U y)‖^2 := by
  have he (y : Spatial.EuclideanSpace3) := inverseFrameLocalizedElectronNumberGraph_embedding b L U y
  have hcut (y : Spatial.EuclideanSpace3) : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume (inverseFrameLocalizedElectronNumberGraph b L U y)) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume (inverseFrameLocalizedElectronNumberGraph b L U y) := by
    rw [he]
    exact inverseFrameLocalizedElectronState_cutoff b L N _ hU y
  have h := (localizedFiniteCoherentElectronNumberSection_joint_resolution b L α hL hα N U).2
  rw [h]
  apply integral_congr_ae
  exact Eventually.of_forall (fun y =>
    (finiteModeElectronComplementNumberEnergy_eq_finite b N _ (hcut y)).symm)

/-- Actual retained number on electron L², in the finite coefficients used
by the Gaussian radial identity. This supplies the exact ordering correction. -/
theorem finiteModeElectronSelectedNumberEnergy_eq_finite
    (b : HilbertBasis (Fin d ⊕ J) ℂ OneBoson) (N : ℕ)
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3))
    (hU : (cutoff Sector N).compLpL 2 volume
      ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) =
      (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U) :
    (∑ j : Fin d, ‖(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U‖^2) =
      ∑ p ∈ finiteModeHardOccupations d N, ((∑ j, p j : ℕ):ℝ) *
        ‖(finiteModeElectronCoefficientCLM b p).compLpL 2 volume
          ((numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U)‖^2 := by
  let Y := (numberDomainEmbedding (1/2) (by norm_num)).compLpL 2 volume U
  have hcut := (cutoff Sector N).coeFn_compLpL Y
  change (cutoff Sector N).compLpL 2 volume Y =ᵐ[volume] (fun x => cutoff Sector N (Y x)) at hcut
  rw [hU] at hcut
  have hA : ∀ᵐ x ∂volume, ∀ j : Fin d,
      (ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U x =
        ordinaryAnnihilationHalfMap (b (Sum.inl j)) (U x) :=
    ae_all_iff.mpr (fun j => (ordinaryAnnihilationHalfMap (b (Sum.inl j))).coeFn_compLpL U)
  have hC : ∀ᵐ x ∂volume, ∀ p : Fin d → ℕ,
      (finiteModeElectronCoefficientCLM b p).compLpL 2 volume Y x = finiteModeFockFactorization b (Y x) p :=
    ae_all_iff.mpr (fun p => (finiteModeElectronCoefficientCLM b p).coeFn_compLpL Y)
  have hiA (j : Fin d) : Integrable (fun x : Spatial.EuclideanSpace3 =>
      ‖(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U x‖^2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).mp (Lp.memLp _)
  have hiC (p : Fin d → ℕ) : Integrable (fun x : Spatial.EuclideanSpace3 =>
      ((∑ j, p j : ℕ):ℝ) * ‖(finiteModeElectronCoefficientCLM b p).compLpL 2 volume Y x‖^2) :=
    ((memLp_two_iff_integrable_sq_norm (Lp.memLp _).aestronglyMeasurable).mp (Lp.memLp _)).const_mul _
  have he : (fun x : Spatial.EuclideanSpace3 => ∑ j : Fin d,
      ‖(ordinaryAnnihilationHalfMap (b (Sum.inl j))).compLpL 2 volume U x‖^2) =ᵐ[volume]
    (fun x => ∑ p ∈ finiteModeHardOccupations d N, ((∑ j, p j : ℕ):ℝ) *
      ‖(finiteModeElectronCoefficientCLM b p).compLpL 2 volume Y x‖^2) := by
    filter_upwards [hcut,(numberDomainEmbedding (1/2) (by norm_num)).coeFn_compLpL U,hA,hC] with x hs hu ha hc
    change Y x = numberDomainEmbedding (1/2) (by norm_num) (U x) at hu
    rw [hu] at hs
    have hphysical : cutoff Sector N (numberDomainEmbedding (1/2) (by norm_num) (U x)) =
        numberDomainEmbedding (1/2) (by norm_num) (U x) := hs.symm
    simp_rw [ha,hc,hu]
    exact finiteModeSelectedNumberEnergy_eq_finite b N (U x) hphysical
  have hint := integral_congr_ae he
  rw [integral_finsetSum _ (fun j _ => hiA j),integral_finsetSum _ (fun p _ => hiC p)] at hint
  simp_rw [integral_const_mul] at hint
  simpa only [← l2_norm_sq (𝕜 := ℂ)] using hint

end Spatial.Analysis

end
end
