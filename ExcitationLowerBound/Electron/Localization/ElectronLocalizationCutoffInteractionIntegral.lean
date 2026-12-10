import ExcitationLowerBound.Electron.Localization.ElectronLocalizationCoordinates
import StrongCoupling.Spatial.Analysis.SmoothTensorCore
import StrongCoupling.Spatial.Fock.BochnerGraph
import StrongCoupling.Spatial.Fock.MomentumCommutators
import StrongCoupling.Spatial.Interaction.GrossTransform.UltravioletForm

/-!
# Electron Localization Cutoff Interaction Integral
-/

section

/-! The actual radial momentum domain of almost every electron-localized
original-space vector, derived from the three coordinate graphs. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

private lemma freeMomentumModulus_graph_iff_absoluteMomentumPower
    (u v : ElectronPhononSpace) :
    (u,v) ∈ freeMomentumModulus.graph ↔
      (u,v) ∈ (absoluteMomentumPower (H := BosonicFockSpace) 1).graph := by
  unfold freeMomentumModulus absoluteMomentumPower fourierMultiplier
  rw [commutatorPhysicalMultiplier_graph, Spatial.Operators.unitaryTransport_graph_iff,
    realMultiplier_graph_ae, commutatorCoordinate_multiplier_ae]
  simp_rw [commutatorFourier_coordinate]
  simp only [Real.rpow_one]

/-- The radial physical sector momentum is the same closed operator as the
original Fock-valued Fourier modulus. -/
theorem freeMomentumModulus_eq_absoluteMomentumPower :
    freeMomentumModulus = absoluteMomentumPower (H := BosonicFockSpace) 1 := by
  apply LinearPMap.ext
  · ext u
    rw [LinearPMap.mem_domain_iff, LinearPMap.mem_domain_iff]
    exact exists_congr (fun v => freeMomentumModulus_graph_iff_absoluteMomentumPower u v)
  · intro u hu hv
    exact (absoluteMomentumPower (H := BosonicFockSpace) 1).mem_graph_snd_inj
      ((freeMomentumModulus_graph_iff_absoluteMomentumPower u _).mp
        (freeMomentumModulus.mem_graph ⟨u, hu⟩))
      ((absoluteMomentumPower (H := BosonicFockSpace) 1).mem_graph ⟨u, hv⟩) rfl

/-- Every localized free-form vector has genuine radial electron momentum at
almost every center, obtained from its three original coordinate graphs. -/
theorem electronLocalization_form_radial_domain_ae (L : ℝ) (hL : 0 < L)
    (u : FreeFormDomain) :
    ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      electronLocalization L y u.val ∈ freeMomentumModulus.domain := by
  obtain ⟨d, hgraph, _⟩ := electronLocalization_form_center_kinetic_coordinates L hL u
  filter_upwards [hgraph] with y hy
  have hr : electronLocalization L y u.val ∈
      (absoluteMomentumPower (H := BosonicFockSpace) 1).domain :=
    smoothCoreFirst_domain_reverse (electronLocalization L y u.val)
      (fun j => (-Complex.I) • d j y) hy
  simpa only [freeMomentumModulus_eq_absoluteMomentumPower] using hr

end Spatial.Analysis

end
end

section

/-! Electron localization preserves the complete root-number domain and hence
the actual original free-form domain at almost every center. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Multiplication by the real electron cutoff preserves the full physical
root-number domain at each center, using the actual fiber number graph. -/
theorem electronLocalization_form_rootNumber_domain (L : ℝ)
    (y : Spatial.EuclideanSpace3) (u : FreeFormDomain) :
    electronLocalization L y u.val ∈ (physicalNumberPower (1/2 : ℝ)).domain := by
  let v : freeFormOperator.domain := u
  have hr : u.val ∈ (physicalNumberPower (1/2 : ℝ)).domain := by
    rw [← freeRootNumber_eq]
    exact freeForm_rootNumber_mem v
  obtain ⟨V, hV⟩ :=
    (bochnerNumberPower_domain_iff_graph
      (volume : Measure Spatial.EuclideanSpace3) Sector (1/2 : ℝ) u.val).mp hr
  apply (bochnerNumberPower_domain_iff_graph
    (volume : Measure Spatial.EuclideanSpace3) Sector (1/2 : ℝ)
    (electronLocalization L y u.val)).mpr
  refine ⟨electronLocalization L y V, ?_⟩
  filter_upwards [hV, electronLocalization_ae L y u.val,
    electronLocalization_ae L y V] with x hx hu hVx
  rw [hu, hVx]
  have hsm := (numberPower Sector (1/2 : ℝ)).graph.smul_mem
    (electronLocalizationCoefficient L y x : ℂ) hx
  simpa only [Prod.smul_mk] using hsm

/-- Almost every localized original free-form state is again in the actual
free-form operator domain. -/
theorem electronLocalization_form_domain_ae (L : ℝ) (hL : 0 < L)
    (u : FreeFormDomain) :
    ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      electronLocalization L y u.val ∈ freeFormOperator.domain := by
  filter_upwards [electronLocalization_form_radial_domain_ae L hL u] with y hr
  rw [freeForm_domain_intersection]
  exact ⟨hr, electronLocalization_form_rootNumber_domain L y u⟩

end Spatial.Analysis

end
end

section

/-! Fiberwise covariance needed for finite cutoff interaction localization. -/
noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- The actual physical root representative of a localized form vector is the
pointwise localized original root representative. -/
theorem electronLocalization_form_rootRepresentative_ae (L : ℝ)
    (y : Spatial.EuclideanSpace3) (u : FreeFormDomain)
    (hy : electronLocalization L y u.val ∈ freeFormOperator.domain) :
    fiberRootRepresentative (grossFormRootMap
      (⟨electronLocalization L y u.val, hy⟩ : FreeFormDomain)) =ᵐ[volume]
      fun x => (electronLocalizationCoefficient L y x : ℂ) •
        fiberRootRepresentative (grossFormRootMap u) x := by
  let uy : FreeFormDomain := ⟨electronLocalization L y u.val, hy⟩
  have hloc := fiberRootRepresentative_ambient (grossFormRootMap uy)
  have hbase := fiberRootRepresentative_ambient (grossFormRootMap u)
  filter_upwards [hloc, hbase, electronLocalization_ae L y u.val] with x hl hb he
  apply Subtype.ext
  have hvloc : (fiberPhysicalRootInput (grossFormRootMap uy)).val =
      electronLocalization L y u.val := by
    rw [grossFormRootMap_value, freeFormDomainInclusion_apply]
  have hvbase : (fiberPhysicalRootInput (grossFormRootMap u)).val = u.val := by
    rw [grossFormRootMap_value, freeFormDomainInclusion_apply]
  have hl' := hl.trans (congrArg (fun v : ElectronPhononSpace => v x) hvloc)
  have hb' := hb.trans (congrArg (fun v : ElectronPhononSpace => v x) hvbase)
  rw [he, ← hb'] at hl'
  have hinc :
      numberDomainInclusion Sector (1/2 : ℝ) (by norm_num)
        (fiberRootRepresentative (grossFormRootMap uy) x) =
      numberDomainInclusion Sector (1/2 : ℝ) (by norm_num)
        ((electronLocalizationCoefficient L y x : ℂ) •
          fiberRootRepresentative (grossFormRootMap u) x) := by
    rw [map_smul]
    exact hl'
  simpa only [numberDomainInclusion_apply] using hinc

/-- The creation part of the finite-cutoff field commutes with localization
on the actual original electron-phonon carrier. -/
theorem electronLocalization_form_creator_action (L : ℝ)
    (y : Spatial.EuclideanSpace3) (f : OneBoson) (u : FreeFormDomain)
    (hy : electronLocalization L y u.val ∈ freeFormOperator.domain) :
    commutatorPhaseCreatorMap f (grossFormRootMap
      (⟨electronLocalization L y u.val, hy⟩ : FreeFormDomain)) =
      electronLocalization L y (commutatorPhaseCreatorMap f (grossFormRootMap u)) := by
  let uy : FreeFormDomain := ⟨electronLocalization L y u.val, hy⟩
  let F := phaseAt f
  let hF : AEStronglyMeasurable F
      (volume : Measure Spatial.EuclideanSpace3) :=
    (phaseAt_continuous f).aestronglyMeasurable
  let hM := commutatorPhase_norm_bound f
  have hcreator (v : FiberPhysicalRoot) :
      commutatorPhaseCreatorMap f v = fiberCreatorClass F hF hM v := by
    unfold commutatorPhaseCreatorMap
    rw [← commutatorPhase_kernel]
    change fiberGeneralizedCreator (fiberKernel F hF hM) v = _
    exact fiberCreation_identification_root F hF hM v
  rw [hcreator, hcreator]
  apply Lp.ext
  filter_upwards [fiberCreatorClass_ae F hF hM (grossFormRootMap uy),
    fiberCreatorClass_ae F hF hM (grossFormRootMap u),
    electronLocalization_form_rootRepresentative_ae L y u hy,
    electronLocalization_ae L y (fiberCreatorClass F hF hM (grossFormRootMap u))]
      with x hloc hbase hroot he
  rw [hloc, he, hbase]
  change fiberOrdinaryCreator (F x)
      (fiberRootRepresentative (grossFormRootMap uy) x) =
    (electronLocalizationCoefficient L y x : ℂ) •
      fiberOrdinaryCreator (F x) (fiberRootRepresentative (grossFormRootMap u) x)
  rw [hroot, fiberOrdinaryCreator_smul_vector]

/-- The annihilation part of the finite-cutoff field commutes with localization
on the actual original electron-phonon carrier. -/
theorem electronLocalization_form_annihilator_action (L : ℝ)
    (y : Spatial.EuclideanSpace3) (f : OneBoson) (u : FreeFormDomain)
    (hy : electronLocalization L y u.val ∈ freeFormOperator.domain) :
    commutatorPhaseAnnihilatorMap f (grossFormRootMap
      (⟨electronLocalization L y u.val, hy⟩ : FreeFormDomain)) =
      electronLocalization L y (commutatorPhaseAnnihilatorMap f (grossFormRootMap u)) := by
  let uy : FreeFormDomain := ⟨electronLocalization L y u.val, hy⟩
  let F := phaseAt f
  let hF : AEStronglyMeasurable F
      (volume : Measure Spatial.EuclideanSpace3) :=
    (phaseAt_continuous f).aestronglyMeasurable
  let hM := commutatorPhase_norm_bound f
  have hannihilator (v : FiberPhysicalRoot) :
      commutatorPhaseAnnihilatorMap f v = fiberAnnihilatorClass F hF hM v := by
    unfold commutatorPhaseAnnihilatorMap
    rw [← commutatorPhase_kernel]
    change fiberGeneralizedAnnihilatorMap (fiberKernel F hF hM) v = _
    exact fiberAnnihilationMap_identification_root F hF hM v
  rw [hannihilator, hannihilator]
  apply Lp.ext
  filter_upwards [fiberAnnihilatorClass_ae F hF hM (grossFormRootMap uy),
    fiberAnnihilatorClass_ae F hF hM (grossFormRootMap u),
    electronLocalization_form_rootRepresentative_ae L y u hy,
    electronLocalization_ae L y (fiberAnnihilatorClass F hF hM (grossFormRootMap u))]
      with x hloc hbase hroot he
  rw [hloc, he, hbase]
  change fiberOrdinaryAnnihilator (F x)
      (fiberRootRepresentative (grossFormRootMap uy) x) =
    (electronLocalizationCoefficient L y x : ℂ) •
      fiberOrdinaryAnnihilator (F x) (fiberRootRepresentative (grossFormRootMap u) x)
  rw [hroot, fiberOrdinaryAnnihilator_smul_vector]

/-- The actual original-space finite-cutoff field output commutes with the
electron-localization multiplier. -/
theorem electronLocalization_form_field_action (L : ℝ)
    (y : Spatial.EuclideanSpace3) (f : OneBoson) (u : FreeFormDomain)
    (hy : electronLocalization L y u.val ∈ freeFormOperator.domain) :
    grossFormFieldMap f (grossFormRootMap
      (⟨electronLocalization L y u.val, hy⟩ : FreeFormDomain)) =
      electronLocalization L y (grossFormFieldMap f (grossFormRootMap u)) := by
  change commutatorPhaseAnnihilatorMap f (grossFormRootMap
      (⟨electronLocalization L y u.val, hy⟩ : FreeFormDomain)) +
    commutatorPhaseCreatorMap f (grossFormRootMap
      (⟨electronLocalization L y u.val, hy⟩ : FreeFormDomain)) = _
  rw [electronLocalization_form_annihilator_action L y f u hy,
    electronLocalization_form_creator_action L y f u hy]
  change electronLocalization L y (commutatorPhaseAnnihilatorMap f (grossFormRootMap u)) +
    electronLocalization L y (commutatorPhaseCreatorMap f (grossFormRootMap u)) =
    electronLocalization L y
      (commutatorPhaseAnnihilatorMap f (grossFormRootMap u) +
        commutatorPhaseCreatorMap f (grossFormRootMap u))
  exact (map_add (electronLocalization L y) _ _).symm

end Spatial.Analysis

end
end

section

/-! Complex inner-product resolution for original electron localization. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- The center-indexed localization map on the original electron-phonon
space is a complex linear isometry. -/
def electronLocalizationCenterIsometry (L : ℝ) (hL : 0 < L) :
    ElectronPhononSpace →ₗᵢ[ℂ]
      Lp ElectronPhononSpace 2 (volume : Measure Spatial.EuclideanSpace3) :=
  { toFun := electronLocalizationCenterMass L hL
    map_add' := by
      intro u v
      apply Lp.ext
      filter_upwards [electronLocalizationCenterMass_ae L hL (u+v),
        electronLocalizationCenterMass_ae L hL u,
        electronLocalizationCenterMass_ae L hL v,
        Lp.coeFn_add (electronLocalizationCenterMass L hL u)
          (electronLocalizationCenterMass L hL v)] with y hsum hu hv hadd
      rw [hsum, hadd, Pi.add_apply, hu, hv]
      exact (electronLocalization L y).map_add u v
    map_smul' := by
      intro c u
      apply Lp.ext
      filter_upwards [electronLocalizationCenterMass_ae L hL (c • u),
        electronLocalizationCenterMass_ae L hL u,
        Lp.coeFn_smul c (electronLocalizationCenterMass L hL u)] with y hc hu hs
      simp only [RingHom.id_apply]
      rw [hc, hs, Pi.smul_apply, hu]
      exact (electronLocalization L y).map_smul c u
    norm_map' := electronLocalizationCenterMass_norm L hL }

/-- Exact integrated complex pairing of two actual original-space states. -/
theorem electronLocalization_inner_resolution (L : ℝ) (hL : 0 < L)
    (u v : ElectronPhononSpace) :
    (∫ y : Spatial.EuclideanSpace3,
      ⟪electronLocalization L y u, electronLocalization L y v⟫_ℂ ∂volume) =
      ⟪u, v⟫_ℂ := by
  have h := (electronLocalizationCenterIsometry L hL).inner_map_map u v
  rw [L2.inner_def] at h
  change (∫ y : Spatial.EuclideanSpace3,
      ⟪electronLocalizationCenterMass L hL u y,
        electronLocalizationCenterMass L hL v y⟫_ℂ ∂volume) = ⟪u, v⟫_ℂ at h
  have ha := electronLocalizationCenterMass_ae L hL u
  have hb := electronLocalizationCenterMass_ae L hL v
  have heq :
      (fun y : Spatial.EuclideanSpace3 =>
        ⟪electronLocalizationCenterMass L hL u y,
          electronLocalizationCenterMass L hL v y⟫_ℂ) =ᵐ[volume]
      (fun y : Spatial.EuclideanSpace3 =>
        ⟪electronLocalization L y u, electronLocalization L y v⟫_ℂ) :=
    (ha.and hb).mono (fun y hy => by
      change ⟪electronLocalizationCenterMass L hL u y,
        electronLocalizationCenterMass L hL v y⟫_ℂ =
        ⟪electronLocalization L y u, electronLocalization L y v⟫_ℂ
      rw [hy.1, hy.2])
  exact (integral_congr_ae heq).symm.trans h

end Spatial.Analysis

end
end

section

/-! Exact averaged finite-cutoff interaction form on the original
electron-phonon carrier. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform SpatialInteraction.Model

/-- A total choice of the localized free-form input, with zero on the null
exceptional set where the momentum domain is unavailable. -/
def electronLocalizationFormAt (L : ℝ) (y : Spatial.EuclideanSpace3)
    (u : FreeFormDomain) : FreeFormDomain := by
  classical
  exact if h : electronLocalization L y u.val ∈ freeFormOperator.domain then
    ⟨electronLocalization L y u.val, h⟩ else 0

theorem electronLocalizationFormAt_ae (L : ℝ) (hL : 0 < L)
    (u : FreeFormDomain) :
    ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      (electronLocalizationFormAt L y u).val = electronLocalization L y u.val := by
  classical
  filter_upwards [electronLocalization_form_domain_ae L hL u] with y hy
  change (if h : electronLocalization L y u.val ∈ freeFormOperator.domain then
    (⟨electronLocalization L y u.val, h⟩ : FreeFormDomain) else 0).val = _
  rw [dite_eq_left hy]

/-- The finite-cutoff form diagonal at a regular localization center is the
physical inner product of the two localized original-space vectors. -/
theorem electronLocalization_uvFieldForm_diagonal (L : ℝ)
    (y : Spatial.EuclideanSpace3) (f : OneBoson)
    (u : FreeFormDomain)
    (hy : electronLocalization L y u.val ∈ freeFormOperator.domain) :
    uvFieldForm f
      (⟨electronLocalization L y u.val, hy⟩ : FreeFormDomain)
      (⟨electronLocalization L y u.val, hy⟩ : FreeFormDomain) =
      ⟪electronLocalization L y u.val,
        electronLocalization L y (grossFormFieldMap f (grossFormRootMap u))⟫_ℂ := by
  let uy : FreeFormDomain := ⟨electronLocalization L y u.val, hy⟩
  calc
    uvFieldForm f uy uy =
        ⟪freeFormDomainInclusion uy,
          grossFormFieldMap f (grossFormRootMap uy)⟫_ℂ :=
      uvFieldForm_apply f uy uy
    _ = _ := by
      rw [freeFormDomainInclusion_apply]
      exact congrArg (fun w : ElectronPhononSpace => ⟪electronLocalization L y u.val, w⟫_ℂ)
        (electronLocalization_form_field_action L y f u hy)

/-- Exact averaged interaction at every finite ultraviolet cutoff. -/
theorem electronLocalization_uvCutoff_integral
    (L : ℝ) (hL : 0 < L) (α R : ℝ) (hα : 0 ≤ α) (hR : 0 < R)
    (u : FreeFormDomain) :
    Integrable (fun y : Spatial.EuclideanSpace3 =>
      uvCutoffForm α R hα hR (electronLocalizationFormAt L y u)
        (electronLocalizationFormAt L y u)) volume ∧
    (∫ y : Spatial.EuclideanSpace3,
      uvCutoffForm α R hα hR (electronLocalizationFormAt L y u)
        (electronLocalizationFormAt L y u) ∂volume) =
      uvCutoffForm α R hα hR u u := by
  classical
  let f := cutoffL2 α R hα hR
  let field := grossFormFieldMap f (grossFormRootMap u)
  have hpoint :
      (fun y : Spatial.EuclideanSpace3 =>
        uvCutoffForm α R hα hR (electronLocalizationFormAt L y u)
          (electronLocalizationFormAt L y u)) =ᵐ[volume]
      (fun y : Spatial.EuclideanSpace3 =>
        ⟪electronLocalization L y u.val, electronLocalization L y field⟫_ℂ) := by
    filter_upwards [electronLocalization_form_domain_ae L hL u] with y hy
    have hat : electronLocalizationFormAt L y u =
        (⟨electronLocalization L y u.val, hy⟩ : FreeFormDomain) := by
      apply Subtype.ext
      change (if h : electronLocalization L y u.val ∈ freeFormOperator.domain then
        (⟨electronLocalization L y u.val, h⟩ : FreeFormDomain) else 0).val = _
      rw [dite_eq_left hy]
    change uvFieldForm f (electronLocalizationFormAt L y u)
      (electronLocalizationFormAt L y u) = _
    rw [hat, electronLocalization_uvFieldForm_diagonal L y f u hy]
  have hc := electronLocalizationCenterMass_ae L hL u.val
  have hf := electronLocalizationCenterMass_ae L hL field
  have hinner : Integrable (fun y : Spatial.EuclideanSpace3 =>
      ⟪electronLocalization L y u.val, electronLocalization L y field⟫_ℂ) volume := by
    have hi := L2.integrable_inner (𝕜 := ℂ)
      (electronLocalizationCenterMass L hL u.val)
      (electronLocalizationCenterMass L hL field)
    apply hi.congr
    exact (hc.and hf).mono (fun y hy => by
      change ⟪electronLocalizationCenterMass L hL u.val y,
        electronLocalizationCenterMass L hL field y⟫_ℂ = _
      rw [hy.1, hy.2])
  constructor
  · exact hinner.congr hpoint.symm
  · calc
      _ = ∫ y : Spatial.EuclideanSpace3,
          ⟪electronLocalization L y u.val, electronLocalization L y field⟫_ℂ ∂volume :=
        integral_congr_ae hpoint
      _ = ⟪u.val, field⟫_ℂ := electronLocalization_inner_resolution L hL u.val field
      _ = uvCutoffForm α R hα hR u u := by
        have hp : uvFieldForm f u u = ⟪u.val, field⟫_ℂ := by
          rw [uvFieldForm_apply, freeFormDomainInclusion_apply]
        exact hp.symm

end Spatial.Analysis

end
end
