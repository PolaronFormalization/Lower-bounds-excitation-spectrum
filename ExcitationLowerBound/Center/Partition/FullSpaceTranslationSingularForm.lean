import ExcitationLowerBound.Center.Measure.CollectiveCenterInsertionAlgebra
import ExcitationLowerBound.Center.Measure.EmpiricalCenterScoreMap
import ExcitationLowerBound.Center.Measure.JointConfigurationIntegrals
import ExcitationLowerBound.Center.Partition.PhysicalKernelElectronTranslation
import ExcitationLowerBound.Electron.Localization.PhysicalFullSpaceLocalization
import ExcitationLowerBound.Envelope.BroadEnvelopeLowerTransfer
import ExcitationLowerBound.Tube.Partition.RealConfigurationKernel
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Basic

/-!
# Full Space Translation Singular Form
-/

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}

/-- The existing Bochner coordinates of simultaneous translation. -/
theorem electronBosonUnitary_fullTranslation_coordinate (B : HilbertBasis J ℂ OneBoson)
    (a : Spatial.EuclideanSpace3) (U : ElectronPhononSpace) (n : ℕ) :
    electronBosonUnitary.symm (fullSpaceTranslation B a U) n=
      translation a (amplify volume (sectorTranslation n a).toContinuousLinearEquiv.toContinuousLinearMap
        (electronBosonUnitary.symm U n)) := by
  let T := (fockTranslation B a).toContinuousLinearEquiv.toContinuousLinearMap
  have he : electronBosonUnitary.symm (amplify volume T U) n=
      amplify volume (sectorTranslation n a).toContinuousLinearEquiv.toContinuousLinearMap
        (electronBosonUnitary.symm U n) := by
    rw [bochnerUnitary_symm_coordinate,bochnerUnitary_symm_coordinate]
    apply Lp.ext
    filter_upwards [bochnerCoordinate_ae volume Sector (amplify volume T U),
      bochnerCoordinate_ae volume Sector U,amplify_ae volume T U,
      amplify_ae volume (sectorTranslation n a).toContinuousLinearEquiv.toContinuousLinearMap
        (bochnerCoordinate volume Sector n U)] with x ho hi ht hs
    calc
      _ = amplify volume T U x n := ho n
      _ = fockTranslation B a (U x) n := congrArg (fun v : BosonicFockSpace => v n) ht
      _ = sectorTranslation n a (U x n) := fockTranslation_sector B a (U x) n
      _ = sectorTranslation n a (bochnerCoordinate volume Sector n U x) := congrArg _ (hi n).symm
      _ = _ := hs.symm
  change electronBosonUnitary.symm (translation a (amplify volume T U)) n=_
  rw [electronBosonUnitary_translation_coordinate,he]

/-- Exact original Hilbert-valued configuration kernel, before taking norms. -/
theorem jointConfigurationKernel_fullTranslation (B : HilbertBasis J ℂ OneBoson)
    (a : Spatial.EuclideanSpace3) (U : ElectronPhononSpace) (n : ℕ) :
    jointConfigurationKernel (fullSpaceTranslation B a U) n=
      amplify (sectorMeasure n) (translation (H := ℂ) a).toContinuousLinearMap
        (Lp.compMeasurePreserving (configurationShift n a) (configurationShift_preserving n a)
          (jointConfigurationKernel U n)) := by
  exact (congrArg (unshiftedKernelSectorMap n) (electronBosonUnitary_fullTranslation_coordinate B a U n)).trans
    (unshiftedKernelSectorMap_simultaneous_translation n a (electronBosonUnitary.symm U n))

theorem jointConfigurationKernel_fullTranslation_ae (B : HilbertBasis J ℂ OneBoson)
    (a : Spatial.EuclideanSpace3) (U : ElectronPhononSpace) (n : ℕ) :
    jointConfigurationKernel (fullSpaceTranslation B a U) n =ᵐ[sectorMeasure n]
      fun Y => translation a (jointConfigurationKernel U n (configurationShift n a Y)) := by
  rw [jointConfigurationKernel_fullTranslation]
  filter_upwards [amplify_ae (sectorMeasure n) (translation (H := ℂ) a).toContinuousLinearMap
      (Lp.compMeasurePreserving (configurationShift n a) (configurationShift_preserving n a)
        (jointConfigurationKernel U n)),
    Lp.coeFn_compMeasurePreserving (jointConfigurationKernel U n) (configurationShift_preserving n a)] with Y ht hU
  exact ht.trans (congrArg (translation a) hU)

/-- The electron translation disappears only after its actual L2 norm is taken. -/
theorem jointConfigurationKernel_fullTranslation_norm_ae (B : HilbertBasis J ℂ OneBoson)
    (a : Spatial.EuclideanSpace3) (U : ElectronPhononSpace) (n : ℕ) :
    (fun Y => ‖jointConfigurationKernel (fullSpaceTranslation B a U) n Y‖) =ᵐ[sectorMeasure n]
      fun Y => ‖jointConfigurationKernel U n (configurationShift n a Y)‖ :=
  (jointConfigurationKernel_fullTranslation_ae B a U n).mono
    (fun Y hY => (congrArg norm hY).trans ((translation a).norm_map _))

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}

/-- Exact pushforward of the derived original sector Born measure. -/
theorem jointConfigurationSectorMeasure_fullTranslation (B : HilbertBasis J ℂ OneBoson)
    (a : Spatial.EuclideanSpace3) (U : ElectronPhononSpace) (n : ℕ) :
    jointConfigurationSectorMeasure (fullSpaceTranslation B a U) n=
      Measure.map (configurationShift n (-a)) (jointConfigurationSectorMeasure U n) := by
  let d : Coordinates n → ℝ≥0∞ := fun Y => ENNReal.ofReal (‖jointConfigurationKernel U n Y‖^2)
  have hd : Measurable d := ENNReal.continuous_ofReal.measurable.comp
    ((Lp.stronglyMeasurable (jointConfigurationKernel U n)).norm.measurable.pow_const 2)
  have he : jointConfigurationSectorMeasure (fullSpaceTranslation B a U) n=
      (sectorMeasure n).withDensity (fun Y => d (configurationShift n a Y)) := by
    apply withDensity_congr_ae
    exact (jointConfigurationKernel_fullTranslation_norm_ae B a U n).mono
      (fun Y hY => congrArg (fun x : ℝ => ENNReal.ofReal (x^2)) hY)
  rw [he]
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (configurationShift_preserving n (-a)).measurable hs]
  change (sectorMeasure n).withDensity (fun Y => d (configurationShift n a Y)) s=
    (sectorMeasure n).withDensity d ((configurationShift n (-a)) ⁻¹' s)
  rw [withDensity_apply _ hs,withDensity_apply _ ((configurationShift_preserving n (-a)).measurable hs)]
  have hσ := configurationShift_preserving n (-a)
  have hgd : Measurable (fun Y => d (configurationShift n a Y)) :=
    hd.comp (configurationShift_preserving n a).measurable
  calc
    _ = ∫⁻ Y in (configurationShift n (-a)) ⁻¹' s,
        d (configurationShift n a (configurationShift n (-a) Y)) ∂sectorMeasure n :=
      (hσ.setLIntegral_comp_preimage hs hgd).symm
    _ = _ := by
      apply lintegral_congr
      intro Y
      congr 1
      funext i
      dsimp [configurationShift]
      abel

/-- Configuration translation in the original sigma carrier, including vacuum. -/
def jointConfigurationTranslate (a : Spatial.EuclideanSpace3)
    (c : JointConfiguration) : JointConfiguration := ⟨c.1,configurationShift c.1 (-a) c.2⟩

theorem jointConfigurationTranslate_measurable (a : Spatial.EuclideanSpace3) :
    Measurable (jointConfigurationTranslate a) := by
  apply jointConfiguration_measurable
  intro n
  exact (jointConfiguration_sigmaMk_measurable n).comp (configurationShift_preserving n (-a)).measurable

/-- Pushforward covariance of the original full configuration measure. -/
theorem jointConfigurationMeasure_fullTranslation (B : HilbertBasis J ℂ OneBoson)
    (a : Spatial.EuclideanSpace3) (U : ElectronPhononSpace) :
    jointConfigurationMeasure (fullSpaceTranslation B a U)=
      Measure.map (jointConfigurationTranslate a) (jointConfigurationMeasure U) := by
  unfold jointConfigurationMeasure
  rw [Measure.map_sum (jointConfigurationTranslate_measurable a).aemeasurable]
  congr 1
  funext n
  rw [jointConfigurationSectorMeasure_fullTranslation]
  rw [Measure.map_map (jointConfiguration_sigmaMk_measurable n)
    (configurationShift_preserving n (-a)).measurable]
  rw [Measure.map_map (jointConfigurationTranslate_measurable a) (jointConfiguration_sigmaMk_measurable n)]
  rfl

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}

/-- The actual unnormalized empirical measure is measurable, sectorwise. -/
theorem scaledEmpiricalConfigurationMeasure_measurable (α : ℝ) (n : ℕ) :
    Measurable (fun Y : Coordinates n => scaledEmpiricalConfigurationMeasure α Y) := by
  have hs : Measurable (fun Y : Coordinates n => ∑ i : Fin n, Measure.dirac (Y i)) :=
    Finset.measurable_fun_sum _ (fun i _ => Measure.measurable_dirac.comp (measurable_pi_apply i))
  apply Measure.measurable_of_measurable_coe
  intro s hsSet
  change Measurable (fun Y : Coordinates n =>
    (Real.toNNReal ((α^2)⁻¹)) • (∑ i : Fin n, Measure.dirac (Y i)) s)
  exact ((Measure.measurable_coe hsSet).comp hs).const_smul _

/-- This is the existing empirical measure evaluated on the original sigma
configuration, including its zero measure at vacuum. -/
def empiricalMeasure (α : ℝ) (c : JointConfiguration) : Measure Spatial.EuclideanSpace3 :=
  scaledEmpiricalConfigurationMeasure α c.2

theorem empiricalMeasure_measurable (α : ℝ) : Measurable (empiricalMeasure α) := by
  apply jointConfiguration_measurable
  exact scaledEmpiricalConfigurationMeasure_measurable α

theorem empiricalMeasure_translate (α : ℝ) (a : Spatial.EuclideanSpace3) (c : JointConfiguration) :
    empiricalMeasure α (jointConfigurationTranslate a c)=
      translatedProbabilityMeasure a (empiricalMeasure α c) := by
  change empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) (configurationShift c.1 (-a) c.2)=_
  have he : configurationShift c.1 (-a) c.2=(fun i => c.2 i+a) := by
    funext i
    exact sub_neg_eq_add _ _
  rw [he]
  exact empiricalConfigurationMeasure_translation _ c.2 a

/-- Pushforward covariance of the actual empirical-measure law, derived from
original sector kernels. Its mass is not postulated to be one. -/
theorem empiricalMeasure_law_fullTranslation (B : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (a : Spatial.EuclideanSpace3) (U : ElectronPhononSpace) :
    Measure.map (empiricalMeasure α) (jointConfigurationMeasure (fullSpaceTranslation B a U))=
      Measure.map (translatedProbabilityMeasure a)
        (Measure.map (empiricalMeasure α) (jointConfigurationMeasure U)) := by
  have ha : Measurable (fun x : Spatial.EuclideanSpace3 => x+a) :=
    (continuous_id.add continuous_const).measurable
  have ht : Measurable (translatedProbabilityMeasure a) := Measure.measurable_map _ ha
  rw [jointConfigurationMeasure_fullTranslation,
    Measure.map_map (empiricalMeasure_measurable α) (jointConfigurationTranslate_measurable a),
    Measure.map_map ht (empiricalMeasure_measurable α)]
  congr 1
  funext c
  exact empiricalMeasure_translate α a c

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}

/-- Literal original configuration support is transported by simultaneous
translation, rather than inferred from a replacement probability law. -/
theorem jointConfigurationSupported_fullTranslation (B : HilbertBasis J ℂ OneBoson)
    (a : Spatial.EuclideanSpace3) (U : ElectronPhononSpace) (S : Set JointConfiguration)
    (hU : JointConfigurationSupported U S) :
    JointConfigurationSupported (fullSpaceTranslation B a U)
      {c | jointConfigurationTranslate (-a) c ∈ S} := by
  intro n
  have hp := (configurationShift_preserving n a).quasiMeasurePreserving.ae (hU n)
  filter_upwards [hp,jointConfigurationKernel_fullTranslation_ae B a U n] with Y hY ht
  intro hn
  have he : (⟨n,configurationShift n a Y⟩ : JointConfiguration) ∉ S := by
    simpa only [jointConfigurationTranslate,neg_neg] using hn
  rw [ht,hY he]
  exact map_zero _

theorem empiricalOrbitDistance_translate (α : ℝ) (a : Spatial.EuclideanSpace3)
    (c : JointConfiguration) :
    empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField)
      (jointConfigurationTranslate a c)=
      empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c := by
  let : IsFiniteMeasure (empiricalMeasure α c) := by
    unfold empiricalMeasure scaledEmpiricalConfigurationMeasure
    infer_instance
  change boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField)
    (empiricalMeasure α (jointConfigurationTranslate a c))=_
  rw [empiricalMeasure_translate,boundedLipschitzOrbitDistance_translate_finite]
  rfl

theorem jointConfigurationSupported_tube_fullTranslation (B : HilbertBasis J ℂ OneBoson)
    (a : Spatial.EuclideanSpace3) (α δ : ℝ) (U : ElectronPhononSpace)
    (hU : JointConfigurationSupported U
      {c | empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c < δ}) :
    JointConfigurationSupported (fullSpaceTranslation B a U)
      {c | empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c < δ} := by
  have h := jointConfigurationSupported_fullTranslation B a U _ hU
  have hs : {c : JointConfiguration | jointConfigurationTranslate (-a) c ∈
      {x | empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) x < δ}}=
      {c | empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c < δ} := by
    ext c
    simp only [Set.mem_ofPred_eq,empiricalOrbitDistance_translate]
  rw [hs] at h
  exact h

theorem fockTranslation_cutoff (B : HilbertBasis J ℂ OneBoson) (a : Spatial.EuclideanSpace3)
    (N : ℕ) (u : BosonicFockSpace) :
    fockTranslation B a (cutoff Sector N u)=cutoff Sector N (fockTranslation B a u) := by
  apply lp.ext
  funext n
  rw [fockTranslation_sector,cutoff_apply,cutoff_apply]
  split_ifs
  · exact (fockTranslation_sector B a u n).symm
  · exact map_zero _

theorem fullSpaceTranslation_cutoff (B : HilbertBasis J ℂ OneBoson) (a : Spatial.EuclideanSpace3)
    (N : ℕ) (U : ElectronPhononSpace)
    (hU : amplify (volume : Measure Spatial.EuclideanSpace3) (cutoff Sector N) U=U) :
    amplify (volume : Measure Spatial.EuclideanSpace3) (cutoff Sector N) (fullSpaceTranslation B a U)=
      fullSpaceTranslation B a U := by
  have h := amplify_ae (volume : Measure Spatial.EuclideanSpace3) (cutoff Sector N) U
  rw [hU] at h
  have hp := (measurePreserving_sub_right (volume : Measure Spatial.EuclideanSpace3) a).quasiMeasurePreserving.ae h
  apply Lp.ext
  filter_upwards [amplify_ae (volume : Measure Spatial.EuclideanSpace3) (cutoff Sector N) (fullSpaceTranslation B a U),
    fullSpaceTranslationMap_ae B a U,hp] with x ho ht hc
  change fullSpaceTranslation B a U x=fockTranslation B a (U (x-a)) at ht
  rw [ho,ht,←fockTranslation_cutoff,←hc]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}
variable (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  (r : ℝ) (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m n K)
  (B : HilbertBasis J ℂ OneBoson)
  (hinv : ∀ n a K, m n (configurationShift (n+1) a K)=m n K)

include hinv

/-- Exact finite-smearing form invariance on the original full form domain,
without imposing a hard particle cutoff. -/
theorem weightedFullAnnihilationForm_fullTranslation (a : Spatial.EuclideanSpace3)
    (g : OneBoson) (u : FreeFormDomain) :
    weightedFullAnnihilationForm m hm hr hb hp g (fullSpaceTranslationFormInput B a u)
      (fullSpaceTranslationFormInput B a u)=weightedFullAnnihilationForm m hm hr hb hp g u u := by
  let F (v : FreeFormDomain) (x : Spatial.EuclideanSpace3) : ℂ :=
    inner ℂ (numberDomainEmbedding (1/2) (by norm_num) (unshiftedNumberGraphFamily v x))
      (configurationWeightedAnnihilationHalfMap m hm hr hb hp (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) (unshiftedNumberGraphFamily v x))
  have ht := weightedFullAnnihilationForm_slices m hm hr hb hp g (fullSpaceTranslationFormInput B a u)
  have hu := weightedFullAnnihilationForm_slices m hm hr hb hp g u
  have he : F (fullSpaceTranslationFormInput B a u) =ᵐ[volume] fun x => F u (x-a) := by
    filter_upwards [unshiftedNumberGraphFamily_fullTranslation_ae B a u] with x hx
    change inner ℂ (numberDomainEmbedding (1/2) (by norm_num)
      (unshiftedNumberGraphFamily (fullSpaceTranslationFormInput B a u) x))
      (configurationWeightedAnnihilationHalfMap m hm hr hb hp (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g)
        (unshiftedNumberGraphFamily (fullSpaceTranslationFormInput B a u) x))=F u (x-a)
    rw [hx,secondQuantizationNumberGraph_embedding]
    have hg : oneBosonTranslation a (StrongCoupling.Analysis.Sobolev.lpTranslation 2 (x-a) g)=StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g := by
      rw [oneBosonTranslation_apply,StrongCoupling.Analysis.Sobolev.lpTranslation_add]
      congr 1
      abel
    rw [←hg,configurationWeightedAnnihilationHalfMap_translation m hm r hr hb hp B hinv]
    exact (fockTranslation B a).inner_map_map _ _
  calc
    _ = ∫ x, F (fullSpaceTranslationFormInput B a u) x := ht.2
    _ = ∫ x, F u (x-a) := integral_congr_ae he
    _ = ∫ x, F u x := (measurePreserving_sub_right
      (volume : Measure Spatial.EuclideanSpace3) a).integral_comp
        (Homeomorph.subRight a).measurableEmbedding (F u)
    _ = _ := hu.2.symm

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators SpatialInteraction.GrossTransform
variable {J : Type*}

/-- Uniform native ultraviolet convergence passes the genuine simultaneous
translation identity to the physical singular annihilation form. -/
theorem weightedFullSingularForm_fullTranslation
    (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
    (r : ℝ) (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
      m n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m n K)
    (B : HilbertBasis J ℂ OneBoson)
    (hinv : ∀ n a K, m n (configurationShift (n+1) a K)=m n K)
    (α : ℝ) (hα : 1 ≤ α) (a : Spatial.EuclideanSpace3) (c : ℝ) (u : FreeFormDomain) :
    let T := alphaFullFormGraphMap α (by linarith)
    let S := weightedFullAlphaSingularAnnihilationForm m hm hr hb hp α hα c
    S (T (fullSpaceTranslationFormInput B a u)) (T (fullSpaceTranslationFormInput B a u))=
      S (T u) (T u) := by
  let T := alphaFullFormGraphMap α (by linarith)
  let v := fullSpaceTranslationFormInput B a u
  have hv := weightedFullAlphaAnnihilationForm_diagonal_nat_tendsto m hm r hr hb hp α hα c (T v)
  have hu := weightedFullAlphaAnnihilationForm_diagonal_nat_tendsto m hm r hr hb hp α hα c (T u)
  have he (n : ℕ) : weightedFullAlphaAnnihilationForm m hm hr hb hp α hα
      (physicalInverseNormCutoffSmearing c (positiveNatCutoff n).val (positiveNatCutoff n).property) (T v) (T v)=
      weightedFullAlphaAnnihilationForm m hm hr hb hp α hα
      (physicalInverseNormCutoffSmearing c (positiveNatCutoff n).val (positiveNatCutoff n).property) (T u) (T u) := by
    rw [weightedFullAlphaAnnihilationForm_original_input,weightedFullAlphaAnnihilationForm_original_input]
    exact congrArg (fun z : ℂ => ((α⁻¹:ℝ):ℂ)*z)
      (weightedFullAnnihilationForm_fullTranslation m hm r hr hb hp B hinv a _ u)
  exact tendsto_nhds_unique (hv.congr' (Eventually.of_forall he)) hu

theorem fullSpaceTranslationFormInput_freeAction_norm (B : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (a : Spatial.EuclideanSpace3) (u : FreeFormDomain) :
    let T := alphaFullFormGraphMap α (by linarith)
    let K := graphAction (alphaFullFormOperator α) (alphaFullFormOperator_closed α)
    ‖K (T (fullSpaceTranslationFormInput B a u))‖^2=‖K (T u)‖^2 := by
  have hv := alphaFullGraphAction_norm_sq α hα (fullSpaceTranslationFormInput B a u)
  have hu := alphaFullGraphAction_norm_sq α hα u
  rw [fullSpaceTranslationFormInput_norm,fullSpaceTranslationFormInput_number] at hv
  have hmass : ‖(fullSpaceTranslationFormInput B a u).val‖=‖u.val‖ :=
    (fullSpaceTranslation B a).norm_map _
  rw [hmass,LinearIsometryEquiv.norm_map] at hv
  exact hv.trans hu.symm

/-- Exact invariance of the original physical quadratic form, for every
original full-space form vector and every simultaneous spatial translation. -/
theorem fullSpacePhysicalForm_fullTranslation (B : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (a : Spatial.EuclideanSpace3) (u : FreeFormDomain) :
    (fullSpacePhysicalForm α hα
      (show freeFormOperator.domain from fullSpaceTranslationFormInput B a u)
      (show freeFormOperator.domain from fullSpaceTranslationFormInput B a u)).re=
    (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
      (show freeFormOperator.domain from u)).re := by
  let T := alphaFullFormGraphMap α (by linarith)
  have hv := weightedFullAlphaHamiltonianForm_negative_coupling unitConfigurationWeight
    unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
    unitConfigurationWeight_bound unitConfigurationWeight_permutation α hα
    (dilationAmplitude (2*Real.pi)) (T (fullSpaceTranslationFormInput B a u))
  have hu := weightedFullAlphaHamiltonianForm_negative_coupling unitConfigurationWeight
    unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
    unitConfigurationWeight_bound unitConfigurationWeight_permutation α hα
    (dilationAmplitude (2*Real.pi)) (T u)
  have hs := weightedFullSingularForm_fullTranslation unitConfigurationWeight
    unitConfigurationWeight_measurable 1 (by norm_num) unitConfigurationWeight_bound
    unitConfigurationWeight_permutation B (fun _ _ _ => rfl) α hα a (dilationAmplitude (2*Real.pi)) u
  have hk := fullSpaceTranslationFormInput_freeAction_norm B α hα a u
  exact hv.trans ((congrArg₂ (fun x y : ℝ => x-2*y) hk (congrArg Complex.re hs)).trans hu.symm)

end Spatial.Analysis

end
end
