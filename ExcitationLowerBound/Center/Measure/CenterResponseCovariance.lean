import ExcitationLowerBound.Center.Geometry.CollectiveCenterCovariance
import ExcitationLowerBound.Center.Measure.BochnerDiagonalGraphs
import ExcitationLowerBound.Center.Measure.CollectiveCenterInsertionAlgebra
import ExcitationLowerBound.Center.Measure.EmpiricalCenterScoreMap
import ExcitationLowerBound.Center.Measure.JointConfigurationIntegrals
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Fock.FiberWeyl
import StrongCoupling.Spatial.Fourier.MomentumNumberCore

/-!
# Center Response Covariance
-/

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Constant bounded maps transport the original maximal physical number
graph whenever they transport the original Fock number graph. -/
theorem amplify_physicalNumberPower_graph (T : BosonicFockSpace →L[ℂ] BosonicFockSpace) (r : ℝ)
    (hT : ∀ u v : BosonicFockSpace, (u,v) ∈ (numberPower Sector r).graph →
      (T u,T v) ∈ (numberPower Sector r).graph)
    (U V : ElectronPhononSpace) (hUV : (U,V) ∈ (physicalNumberPower r).graph) :
    (amplify volume T U,amplify volume T V) ∈ (physicalNumberPower r).graph := by
  have h := (bochnerDiagonal_graph_iff_ae volume Sector (numberPowerCoefficient r) U V).mp hUV
  apply (bochnerDiagonal_graph_iff_ae volume Sector (numberPowerCoefficient r) _ _).mpr
  filter_upwards [h,amplify_ae volume T U,amplify_ae volume T V] with x hx hU hV
  rw [hU,hV]
  exact hT (U x) (V x) hx

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons
variable (a : ∀ n, Coordinates n → ℝ) (ha : ∀ n, Measurable (a n))
  (hb : ∀ n Y, |a n Y| ≤ 1)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)

theorem realConfigurationMultiplier_numberHalf_graph (u v : BosonicFockSpace)
    (huv : (u,v) ∈ (phononNumberPower (1/2)).graph) :
    (realConfigurationMultiplier a ha hb hp u,realConfigurationMultiplier a ha hb hp v) ∈
      (phononNumberPower (1/2)).graph := by
  obtain ⟨w,hw,hv⟩ := (phononNumberPower (1/2)).mem_graph_iff.mp huv
  obtain ⟨hMw,hact⟩ := fockSpatialMultiplier_numberHalf
    (fun n Y => (a n Y:ℂ))
    (fun n => Complex.continuous_ofReal.measurable.comp (ha n)) (by norm_num : (0:ℝ) ≤ 1)
    (fun n Y => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hb n Y)
    (fun n τ Y => congrArg Complex.ofReal (hp n τ Y)) w
  have hg := (phononNumberPower (1/2)).mem_graph ⟨realConfigurationMultiplier a ha hb hp w.val,hMw⟩
  have hact' : phononNumberPower (1/2) ⟨realConfigurationMultiplier a ha hb hp w.val,hMw⟩=
      realConfigurationMultiplier a ha hb hp (phononNumberPower (1/2) w) := hact
  rw [hact'] at hg
  simpa only [hw,hv] using hg

theorem realConfigurationMultiplier_physicalNumberHalf_graph (U V : ElectronPhononSpace)
    (hUV : (U,V) ∈ (physicalNumberPower (1/2)).graph) :
    (amplify volume (realConfigurationMultiplier a ha hb hp) U,
      amplify volume (realConfigurationMultiplier a ha hb hp) V) ∈ (physicalNumberPower (1/2)).graph :=
  amplify_physicalNumberPower_graph _ _ (realConfigurationMultiplier_numberHalf_graph a ha hb hp) U V hUV

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}
variable (a : ∀ n, Coordinates n → ℝ) (ha : ∀ n, Measurable (a n))
  (hb : ∀ n Y, |a n Y| ≤ 1)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)

theorem realConfigurationMultiplier_momentum_graph (B : HilbertBasis J ℂ OneBoson)
    (hInv : ∀ n q Y, a n (configurationShift n q Y)=a n Y) (j : Fin 3)
    (u v : BosonicFockSpace) (huv : (u,v) ∈ (phononMomentum B j).graph) :
    (realConfigurationMultiplier a ha hb hp u,realConfigurationMultiplier a ha hb hp v) ∈ (phononMomentum B j).graph := by
  obtain ⟨w,hw,hv⟩ := (phononMomentum B j).mem_graph_iff.mp huv
  obtain ⟨hMw,hact⟩ := fockSpatialMultiplier_momentum (fun n Y => (a n Y:ℂ))
    (fun n => Complex.continuous_ofReal.measurable.comp (ha n)) (by norm_num : (0:ℝ) ≤ 1)
    (fun n Y => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hb n Y)
    (fun n τ Y => congrArg Complex.ofReal (hp n τ Y)) B
    (fun n q Y => congrArg Complex.ofReal (hInv n q Y)) j w
  have hact' : phononMomentum B j ⟨realConfigurationMultiplier a ha hb hp w.val,hMw⟩=
      realConfigurationMultiplier a ha hb hp (phononMomentum B j w) := hact
  have hg := (phononMomentum B j).mem_graph ⟨realConfigurationMultiplier a ha hb hp w.val,hMw⟩
  rw [hact'] at hg
  simpa only [hw,hv] using hg

def fiberMomentumInput (B : HilbertBasis J ℂ OneBoson) (u : (jointMomentumNumber B).domain) (j : Fin 3) :
    (phononMomentum B j).domain :=
  ⟨u.val,(Submodule.mem_iInf _).mp ((jointMomentumNumber_domain B u.val).mp u.property).1 j⟩

def fiberNumberInput (B : HilbertBasis J ℂ OneBoson) (u : (jointMomentumNumber B).domain) :
    (phononNumberPower (1/2)).domain :=
  ⟨u.val,((jointMomentumNumber_domain B u.val).mp u.property).2⟩

theorem realConfigurationMultiplier_fiber_mem (B : HilbertBasis J ℂ OneBoson)
    (hInv : ∀ n q Y, a n (configurationShift n q Y)=a n Y) (u : (jointMomentumNumber B).domain) :
    realConfigurationMultiplier a ha hb hp u.val ∈ (jointMomentumNumber B).domain := by
  apply (jointMomentumNumber_domain B _).mpr
  constructor
  · apply (Submodule.mem_iInf _).mpr
    intro j
    exact (phononMomentum B j).mem_domain_of_mem_graph
      (realConfigurationMultiplier_momentum_graph a ha hb hp B hInv j _ _
        ((phononMomentum B j).mem_graph (fiberMomentumInput B u j)))
  · exact (phononNumberPower (1/2)).mem_domain_of_mem_graph
      (realConfigurationMultiplier_numberHalf_graph a ha hb hp _ _
        ((phononNumberPower (1/2)).mem_graph (fiberNumberInput B u)))

def realConfigurationFiberInput (B : HilbertBasis J ℂ OneBoson)
    (hInv : ∀ n q Y, a n (configurationShift n q Y)=a n Y) (u : (jointMomentumNumber B).domain) :
    (jointMomentumNumber B).domain :=
  ⟨realConfigurationMultiplier a ha hb hp u.val,realConfigurationMultiplier_fiber_mem a ha hb hp B hInv u⟩

theorem realConfigurationFiberInput_momentum (B : HilbertBasis J ℂ OneBoson)
    (hInv : ∀ n q Y, a n (configurationShift n q Y)=a n Y) (u : (jointMomentumNumber B).domain) (j : Fin 3) :
    phononMomentum B j (fiberMomentumInput B (realConfigurationFiberInput a ha hb hp B hInv u) j)=
      realConfigurationMultiplier a ha hb hp (phononMomentum B j (fiberMomentumInput B u j)) := by
  exact (phononMomentum B j).mem_graph_snd_inj ((phononMomentum B j).mem_graph _)
    (realConfigurationMultiplier_momentum_graph a ha hb hp B hInv j _ _
      ((phononMomentum B j).mem_graph (fiberMomentumInput B u j))) rfl

theorem realConfigurationFiberInput_numberHalf (B : HilbertBasis J ℂ OneBoson)
    (hInv : ∀ n q Y, a n (configurationShift n q Y)=a n Y) (u : (jointMomentumNumber B).domain) :
    phononNumberPower (1/2) (fiberNumberInput B (realConfigurationFiberInput a ha hb hp B hInv u))=
      realConfigurationMultiplier a ha hb hp (phononNumberPower (1/2) (fiberNumberInput B u)) := by
  exact (phononNumberPower (1/2)).mem_graph_snd_inj ((phononNumberPower (1/2)).mem_graph _)
    (realConfigurationMultiplier_numberHalf_graph a ha hb hp _ _
      ((phononNumberPower (1/2)).mem_graph (fiberNumberInput B u))) rfl

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

def centerTubeFockProjection (α δ : ℝ) : BosonicFockSpace →L[ℂ] BosonicFockSpace :=
  realConfigurationMultiplier (centerTubeSymbol α δ) (centerTubeSymbol_measurable α δ)
    (centerTubeSymbol_bound α δ) (centerTubeSymbol_permutation α δ)

theorem centerTubeFockProjection_norm (α δ : ℝ) : ‖centerTubeFockProjection α δ‖ ≤ 1 :=
  realConfigurationMultiplier_norm _ _ _ _

theorem centerTubeFockProjection_kernel (α δ : ℝ) (u : BosonicFockSpace) (n : ℕ) :
    ∀ᵐ Y ∂sectorMeasure n,
      SpatialInteraction.physicalSector n (centerTubeFockProjection α δ u n) Y=
        (centerTubeSymbol α δ n Y:ℂ) • SpatialInteraction.physicalSector n (u n) Y :=
  realConfigurationMultiplier_kernel _ _ _ _ u n

theorem centerTubeFockProjection_idempotent (α δ : ℝ) (u : BosonicFockSpace) :
    centerTubeFockProjection α δ (centerTubeFockProjection α δ u)=centerTubeFockProjection α δ u := by
  apply lp.ext
  funext n
  apply (SpatialInteraction.physicalSector n).injective
  apply Lp.ext
  filter_upwards [centerTubeFockProjection_kernel α δ (centerTubeFockProjection α δ u) n,
    centerTubeFockProjection_kernel α δ u n] with Y hP hU
  calc
    _ = (centerTubeSymbol α δ n Y:ℂ) • SpatialInteraction.physicalSector n (centerTubeFockProjection α δ u n) Y := hP
    _ = (centerTubeSymbol α δ n Y:ℂ) • ((centerTubeSymbol α δ n Y:ℂ) • SpatialInteraction.physicalSector n (u n) Y) :=
      congrArg (fun v => (centerTubeSymbol α δ n Y:ℂ) • v) hU
    _ = (centerTubeSymbol α δ n Y:ℂ) • SpatialInteraction.physicalSector n (u n) Y := by
      rw [smul_smul,centerTubeSymbol_complex_idempotent]
    _ = _ := hU.symm

def centerTubeFockSpace (α δ : ℝ) : Submodule ℂ BosonicFockSpace :=
  (centerTubeFockProjection α δ-ContinuousLinearMap.id ℂ BosonicFockSpace).ker

instance centerTubeFockSpace_complete (α δ : ℝ) : CompleteSpace (centerTubeFockSpace α δ) := by
  unfold centerTubeFockSpace
  infer_instance

theorem mem_centerTubeFockSpace (α δ : ℝ) (u : BosonicFockSpace) :
    u ∈ centerTubeFockSpace α δ ↔ centerTubeFockProjection α δ u=u := by
  change centerTubeFockProjection α δ u-u=0 ↔ _
  exact sub_eq_zero

theorem centerTubeFockProjection_mem (α δ : ℝ) (u : BosonicFockSpace) :
    centerTubeFockProjection α δ u ∈ centerTubeFockSpace α δ :=
  (mem_centerTubeFockSpace α δ _).mpr (centerTubeFockProjection_idempotent α δ u)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

def FockCenterTubeSupported (α δ : ℝ) (u : BosonicFockSpace) : Prop :=
  ∀ n, ∀ᵐ Y ∂sectorMeasure n,
    Y ∉ empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) δ → SpatialInteraction.physicalSector n (u n) Y=0

theorem mem_centerTubeFockSpace_iff_supported (α δ : ℝ) (u : BosonicFockSpace) :
    u ∈ centerTubeFockSpace α δ ↔ FockCenterTubeSupported α δ u := by
  classical
  constructor
  · intro hu n
    have hPu := (mem_centerTubeFockSpace α δ u).mp hu
    have hk := centerTubeFockProjection_kernel α δ u n
    rw [hPu] at hk
    filter_upwards [hk] with Y hY
    intro hnot
    simpa only [centerTubeSymbol,ite_eq_right hnot,Complex.ofReal_zero,zero_smul] using hY
  · intro hu
    apply (mem_centerTubeFockSpace α δ u).mpr
    apply lp.ext
    funext n
    apply (SpatialInteraction.physicalSector n).injective
    apply Lp.ext
    filter_upwards [centerTubeFockProjection_kernel α δ u n,hu n] with Y hP hU
    by_cases hY : Y ∈ empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) δ
    · simpa only [centerTubeSymbol,ite_eq_left hY,Complex.ofReal_one,one_smul] using hP
    · have hzero := hU hY
      simpa only [centerTubeSymbol,ite_eq_right hY,Complex.ofReal_zero,zero_smul,hzero] using hP

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem empiricalCenterTube_mass_error (α δ : ℝ) (n : ℕ) (Y : Coordinates n)
    (hY : Y ∈ empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) δ) :
    |(n:ℝ)*(α^2)⁻¹-‖StrongCoupling.Pekar.centeredField‖^2| < δ := by
  let : IsFiniteMeasure (scaledEmpiricalConfigurationMeasure α Y) := by
    unfold scaledEmpiricalConfigurationMeasure
    infer_instance
  have h := boundedLipschitzOrbitDistance_mass_finite (fieldDensityMeasure StrongCoupling.Pekar.centeredField)
    (scaledEmpiricalConfigurationMeasure α Y)
  rw [scaledEmpiricalConfigurationMeasure_mass,fieldDensityMeasure_mass] at h
  exact h.trans_lt hY

theorem empiricalCenterTube_number_window (α δ : ℝ) (hα : 0 < α) (n : ℕ) (Y : Coordinates n)
    (hY : Y ∈ empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) δ) :
    (‖StrongCoupling.Pekar.centeredField‖^2-δ)*α^2 ≤ (n:ℝ) ∧
      (n:ℝ) ≤ (‖StrongCoupling.Pekar.centeredField‖^2+δ)*α^2 := by
  have hm := abs_lt.mp (empiricalCenterTube_mass_error α δ n Y hY)
  have hp := sq_pos_of_pos hα
  have hlo : ‖StrongCoupling.Pekar.centeredField‖^2-δ ≤ (n:ℝ)/α^2 := by
    rw [div_eq_mul_inv]
    linarith only [hm.1]
  have hhi : (n:ℝ)/α^2 ≤ ‖StrongCoupling.Pekar.centeredField‖^2+δ := by
    rw [div_eq_mul_inv]
    linarith only [hm.2]
  exact ⟨(le_div_iff₀ hp).mp hlo,(div_le_iff₀ hp).mp hhi⟩

theorem centerTubeFockSpace_coordinate_zero (α δ : ℝ) (hα : 0 < α)
    (u : BosonicFockSpace) (hu : u ∈ centerTubeFockSpace α δ) (n : ℕ)
    (hn : ¬ ((‖StrongCoupling.Pekar.centeredField‖^2-δ)*α^2 ≤ (n:ℝ) ∧
      (n:ℝ) ≤ (‖StrongCoupling.Pekar.centeredField‖^2+δ)*α^2)) : u n=0 := by
  apply (SpatialInteraction.physicalSector n).injective
  rw [map_zero]
  apply Lp.ext
  filter_upwards [(mem_centerTubeFockSpace_iff_supported α δ u).mp hu n,
    Lp.coeFn_zero ℂ 2 (sectorMeasure n)] with Y hU hzero
  rw [hzero]
  apply hU
  intro hY
  exact hn (empiricalCenterTube_number_window α δ hα n Y hY)

theorem centerTubeFockSpace_vacuum_zero (α δ : ℝ) (hα : 0 < α)
    (hδ : δ ≤ centerLiftTubeRadius) (u : BosonicFockSpace)
    (hu : u ∈ centerTubeFockSpace α δ) : u 0=0 := by
  apply centerTubeFockSpace_coordinate_zero α δ hα u hu 0
  intro hn
  have hM := centerLiftTubeRadius_lt_mass_half
  have hmass := pekarChosenField_mass_pos
  have hp : 0 < (‖StrongCoupling.Pekar.centeredField‖^2-δ)*α^2 :=
    mul_pos (by linarith only [hM,hδ,hmass]) (sq_pos_of_pos hα)
  have hlo := hn.1
  norm_num only [Nat.cast_zero] at hlo
  linarith only [hlo,hp]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem centerResponseOperator_translate (ν : Measure Spatial.EuclideanSpace3) [IsFiniteMeasure ν]
    (a q : Spatial.EuclideanSpace3) :
    centerResponseOperator (translatedProbabilityMeasure a ν) (q+a)=centerResponseOperator ν q := by
  unfold centerResponseOperator translatedProbabilityMeasure
  have hm : Measurable (fun y : Spatial.EuclideanSpace3 => y+a) :=
    (continuous_id.add continuous_const).measurable
  have hD : Continuous (fderiv ℝ pekarTranslationScoreVector) :=
    pekarTranslationScoreVector_contDiff.continuous_fderiv (by simp)
  have hf : AEStronglyMeasurable (fun y => fderiv ℝ pekarTranslationScoreVector (y-(q+a)))
      (Measure.map (fun y => y+a) ν) :=
    (hD.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  rw [integral_map (μ := ν) hm.aemeasurable hf]
  apply integral_congr_ae
  filter_upwards [] with y
  apply congrArg (fderiv ℝ pekarTranslationScoreVector)
  abel

theorem collectiveCenterResponse_translate (ν : Measure Spatial.EuclideanSpace3)
    (hTube : ν ∈ collectiveCenterTube) (a : Spatial.EuclideanSpace3) :
    collectiveCenterResponse (translatedProbabilityMeasure a ν)=collectiveCenterResponse ν := by
  let : IsFiniteMeasure ν := hTube.1
  unfold collectiveCenterResponse
  rw [collectiveCenter_translate ν hTube a]
  exact centerResponseOperator_translate ν a (collectiveCenter ν)

theorem collectiveCenterResponseInverse_translate (ν : Measure Spatial.EuclideanSpace3)
    (hTube : ν ∈ collectiveCenterTube) (a : Spatial.EuclideanSpace3) :
    collectiveCenterResponseInverse (translatedProbabilityMeasure a ν)=collectiveCenterResponseInverse ν := by
  unfold collectiveCenterResponseInverse
  rw [collectiveCenterResponse_translate ν hTube a]

end Spatial.Analysis

end
end
