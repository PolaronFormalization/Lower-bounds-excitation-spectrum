import ExcitationLowerBound.Coherent.Measure.PekarPhysicalResidualDensityField
import ExcitationLowerBound.Coherent.Ordering.ConstantWeylNumberEnergy
import ExcitationLowerBound.Electron.Localization.PhysicalFullSpaceLocalization
import ExcitationLowerBound.Ground.Displacement.FreeFormRadialNumberGraph
import ExcitationLowerBound.Ground.Preparation.PekarBandApproximation
import StrongCoupling.Analysis.Sobolev.Embedding
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Classical.Electron.GroundState
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Energy.WeightedFiberSingularFormBounds

/-!
# Physical Energy Window Kinetic
-/

section

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis
open Spatial.Bosons

theorem continuous_constantWeyl_Bochner (U : ElectronPhononSpace) :
    Continuous (fun f : OneBoson => fiberWeylUnitary (fun _ => f) stronglyMeasurable_const U) := by
  simp_rw [fiberWeyl_const_eq_amplify]
  apply continuous_electron_compLp_strong_family
    (fun f => (weylUnitary f : BosonicFockSpace →L[ℂ] BosonicFockSpace))
  · intro u
    exact weylUnitary_strong_continuous u
  · intro f₀
    refine ⟨1, zero_le_one, ?_⟩
    intro f hf u
    exact (LinearIsometryEquiv.norm_map (weylUnitary f) u).le.trans_eq (one_mul _).symm

theorem continuous_constantWeyl_numberGraph
    (U : Lp PhononNumberFormGraph 2 (volume : Measure Spatial.EuclideanSpace3)) :
    Continuous (fun f : OneBoson =>
      (weylWeightedMap (1 / 2) (by norm_num) (by norm_num) f).compLpL 2 volume U) := by
  apply continuous_electron_compLp_strong_family
  · intro u
    exact weylWeightedMap_strong_continuous (1 / 2) (by norm_num) (by norm_num) u
  · intro f₀
    refine ⟨(2 + ‖f₀‖) ^ 2, sq_nonneg _, ?_⟩
    intro f hf u
    exact weylWeightedMap_local_bound (1 / 2) (by norm_num) (by norm_num) f₀ f hf u

theorem continuous_unshiftedNumberGraphFamily_weyl (u : FreeFormDomain) :
    Continuous (fun f : OneBoson => unshiftedNumberGraphFamily (constantWeylFormInput f u)) := by
  have he (f : OneBoson) : unshiftedNumberGraphFamily (constantWeylFormInput f u) =
      (weylWeightedMap (1 / 2) (by norm_num) (by norm_num) f).compLpL 2 volume
        (unshiftedNumberGraphFamily u) := by
    apply Lp.ext
    filter_upwards [unshiftedNumberGraphFamily_weyl_ae f u,
      (weylWeightedMap (1 / 2) (by norm_num) (by norm_num) f).coeFn_compLpL
        (unshiftedNumberGraphFamily u)] with x hl hr
    exact hl.trans hr.symm
  simp_rw [he]
  exact continuous_constantWeyl_numberGraph _

theorem constantWeylFormInput_radial (f : OneBoson) (u : FreeFormDomain) :
    freeFormRadialMap (constantWeylFormInput f u) =
      fiberWeylUnitary (fun _ => f) stronglyMeasurable_const (freeFormRadialMap u) :=
  constantWeylFreeInput_momentum f u

/-- Strong continuity in the displacement on the original full energy form
graph, needed to remove the temporary band assumption in the Weyl identity. -/
theorem continuous_constantWeylFormInput (u : FreeFormDomain) :
    Continuous (fun f : OneBoson => constantWeylFormInput f u) := by
  have hK : Continuous (fun f : OneBoson => freeFormRadialMap (constantWeylFormInput f u)) := by
    simp_rw [constantWeylFormInput_radial]
    exact continuous_constantWeyl_Bochner _
  have hN : Continuous (fun f : OneBoson => unshiftedNumberGraphFamilyCLM (constantWeylFormInput f u)) :=
    continuous_unshiftedNumberGraphFamily_weyl u
  apply continuous_iff_continuousAt.mpr
  intro f₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hs := (((hK.tendsto f₀).sub_const (freeFormRadialMap (constantWeylFormInput f₀ u))).norm).add
    (((hN.tendsto f₀).sub_const (unshiftedNumberGraphFamilyCLM (constantWeylFormInput f₀ u))).norm)
  have hs' : Tendsto (fun f : OneBoson =>
      ‖freeFormRadialMap (constantWeylFormInput f u) - freeFormRadialMap (constantWeylFormInput f₀ u)‖ +
      ‖unshiftedNumberGraphFamilyCLM (constantWeylFormInput f u) -
        unshiftedNumberGraphFamilyCLM (constantWeylFormInput f₀ u)‖) (𝓝 f₀) (𝓝 (0 : ℝ)) := by
    simpa only [sub_self, norm_zero, zero_add] using hs
  exact squeeze_zero (fun f => norm_nonneg _)
    (fun f => freeForm_radial_number_dist_bound (constantWeylFormInput f u) (constantWeylFormInput f₀ u)) hs'

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons
local notation "S" => weightedFullAlphaSingularAnnihilationForm unitConfigurationWeight
  unitConfigurationWeight_measurable (r := 1) (by norm_num)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation

/-- Remove the temporary band assumption on the actual Weyl displacement
using original full-form strong continuity and the pinned physical band cutoff. -/
theorem physicalSingularInteraction_weyl {I : Type*} [Countable I]
    (b : HilbertBasis I ℂ BosonicFockSpace) (α : ℝ) (ha : 1 ≤ α) (u : FreeFormDomain)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) = u.val) (f : OneBoson) :
    S α ha (dilationAmplitude (2 * Real.pi))
      (alphaFullFormGraphMap α (by linarith) (constantWeylFormInput f u))
      (alphaFullFormGraphMap α (by linarith) (constantWeylFormInput f u)) =
    S α ha (dilationAmplitude (2 * Real.pi))
      (alphaFullFormGraphMap α (by linarith) u) (alphaFullFormGraphMap α (by linarith) u) +
      ((α⁻¹ : ℝ) : ℂ) * inner ℂ (pekarPhysicalResidualDensityField b G) f := by
  let fn : ℕ → OneBoson := fun n => physicalFourierUnitary.symm
    (weakCutoffL2 (weakCutoffStep n) (physicalFourierUnitary f))
  have hn : Tendsto fn atTop (𝓝 f) := by
    have h := (physicalFourierUnitary (H := ℂ)).symm.continuous.tendsto (physicalFourierUnitary f)
    have ht := h.comp (weakCutoffL2_tendsto (physicalFourierUnitary f))
    rw [LinearIsometryEquiv.symm_apply_apply] at ht
    exact ht
  let B := S α ha (dilationAmplitude (2 * Real.pi))
  let W (g : OneBoson) := alphaFullFormGraphMap α (by linarith) (constantWeylFormInput g u)
  have hW : Continuous W := (alphaFullFormGraphMap α (by linarith)).continuous.comp
    (continuous_constantWeylFormInput u)
  have hleft : Continuous (fun g : OneBoson => B (W g) (W g)) :=
    (B.continuous.comp hW).clm_apply hW
  have hright : Continuous (fun g : OneBoson =>
      B (alphaFullFormGraphMap α (by linarith) u) (alphaFullFormGraphMap α (by linarith) u) +
        ((α⁻¹ : ℝ) : ℂ) * inner ℂ (pekarPhysicalResidualDensityField b G) g) :=
    continuous_const.add (continuous_const.mul (continuous_const.inner continuous_id))
  have he (n : ℕ) : B (W (fn n)) (W (fn n)) =
      B (alphaFullFormGraphMap α (by linarith) u) (alphaFullFormGraphMap α (by linarith) u) +
        ((α⁻¹ : ℝ) : ℂ) * inner ℂ (pekarPhysicalResidualDensityField b G) (fn n) := by
    obtain ⟨L, hL, hband⟩ := weakCutoffL2_eventually_inverseNorm
      (weakCutoffStep n) (weakCutoffStep_pos n) (physicalFourierUnitary f)
    apply physicalSingularInteraction_weyl_band b α ha u G hG (fn n) L hL
    intro Λ hΛ
    simpa only [fn, LinearIsometryEquiv.apply_symm_apply] using hband Λ hΛ
  exact tendsto_nhds_unique ((hleft.tendsto f).comp hn)
    (((hright.tendsto f).comp hn).congr' (Filter.EventuallyEq.symm (Eventually.of_forall he)))

end Spatial.Analysis

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators SpatialInteraction.GrossTransform

/-- Compatibility of the two EXISTING lifts of the same original state.
Use injectivity of the original ambient graph inclusion, not a new model. -/
theorem fullPhysicalGraphLift_eq_alphaMap (α : ℝ) (ha : 1 ≤ α) (u : FreeFormDomain) :
    fullPhysicalGraphLift α ha (show freeFormOperator.domain from u) =
      alphaFullFormGraphMap α (by linarith) u := by
  apply alphaFullPhysicalInclusion_injective α
  rw [fullPhysicalGraphLift_ambient]
  change u.val = graphInclusion (alphaFullFormOperator α) (alphaFullFormOperator_closed α)
    (alphaFullFormGraphMap α (by linarith) u)
  rw [alphaFullFormGraphMap_inclusion, freeFormDomainInclusion_apply]

def fullPhysicalKineticRemainder : ℝ :=
  weightedFullInteractionRemainder unitConfigurationWeight unitConfigurationWeight_measurable
    (r := 1) (by norm_num) unitConfigurationWeight_bound unitConfigurationWeight_permutation
    (-dilationAmplitude (2 * Real.pi)) + 1

theorem fullPhysicalKineticRemainder_pos : 0 < fullPhysicalKineticRemainder := by
  have h := weightedFullInteractionRemainder_nonneg unitConfigurationWeight unitConfigurationWeight_measurable
    (r := 1) (by norm_num) unitConfigurationWeight_bound unitConfigurationWeight_permutation
    (-dilationAmplitude (2 * Real.pi))
  unfold fullPhysicalKineticRemainder
  linarith

/-- Uniform coercivity of the original physical negative-cv form, with
unscaled Nhalf and constants chosen before alpha and the state. -/
theorem fullSpacePhysicalForm_kinetic_number_coercivity (α : ℝ) (ha : 1 ≤ α) (u : FreeFormDomain) :
    (1 / 2 : ℝ) * (‖freeMomentumModulus
        ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖ ^ 2 +
      α⁻¹ ^ 2 * ‖freeRootNumber
        ⟨u.val, freeForm_rootNumber_mem (show freeFormOperator.domain from u)⟩‖ ^ 2) -
      fullPhysicalKineticRemainder * ‖u.val‖ ^ 2 ≤
    (fullSpacePhysicalForm α ha (show freeFormOperator.domain from u) (show freeFormOperator.domain from u)).re := by
  let A := alphaFullFormGraphMap α (by linarith) u
  let Q := weightedFullAlphaHamiltonianForm unitConfigurationWeight unitConfigurationWeight_measurable
    (r := 1) (by norm_num) unitConfigurationWeight_bound unitConfigurationWeight_permutation α ha
    (-dilationAmplitude (2 * Real.pi))
  have hs := (weightedFullAlphaHamiltonianForm_shift_bounds unitConfigurationWeight unitConfigurationWeight_measurable
    (r := 1) (by norm_num) unitConfigurationWeight_bound unitConfigurationWeight_permutation α ha
    (-dilationAmplitude (2 * Real.pi)) A).1
  have hn := alphaFullFormGraphInput_norm_sq α (by linarith) u
  change ‖A‖ ^ 2 = ‖u.val‖ ^ 2 +
    ‖freeMomentumModulus ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖ ^ 2 +
    α⁻¹ ^ 2 * ‖freeRootNumber ⟨u.val, freeForm_rootNumber_mem (show freeFormOperator.domain from u)⟩‖ ^ 2 at hn
  have hA : alphaFullPhysicalInclusion α A = u.val := by
    change graphInclusion (alphaFullFormOperator α) (alphaFullFormOperator_closed α) A = u.val
    exact (alphaFullFormGraphMap_inclusion α (by linarith) u).trans (freeFormDomainInclusion_apply u)
  have hQ : Q A A = fullSpacePhysicalForm α ha (show freeFormOperator.domain from u)
      (show freeFormOperator.domain from u) := by
    have he := fullPhysicalGraphLift_eq_alphaMap α ha u
    have h := congrArg₂ (fun v w : AlphaFullFormDomain α => Q v w) he.symm he.symm
    exact h.trans (fullSpacePhysicalForm_apply α ha (show freeFormOperator.domain from u)
      (show freeFormOperator.domain from u)).symm
  change (1 / 2 : ℝ) * ‖A‖ ^ 2 ≤ (Q A A).re +
    fullPhysicalKineticRemainder * ‖alphaFullPhysicalInclusion α A‖ ^ 2 at hs
  rw [hA, hQ] at hs
  nlinarith only [hs, hn, sq_nonneg ‖u.val‖]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- Original canonical number slices embed as the actual full form state. -/
theorem unshiftedNumberGraphFamily_embedding (u : FreeFormDomain) :
    (numberDomainEmbedding (1 / 2) (by norm_num)).compLpL 2 volume (unshiftedNumberGraphFamily u) = u.val := by
  apply Lp.ext
  filter_upwards [(numberDomainEmbedding (1 / 2) (by norm_num)).coeFn_compLpL
    (unshiftedNumberGraphFamily u), unshiftedNumberGraphFamily_embedding_ae u] with x he hu
  exact he.trans hu

/-- Exact original unscaled number-half energy under constant photon Weyl. -/
theorem constantWeylFormInput_number_energy (f : OneBoson) (u : FreeFormDomain) :
    ‖physicalNumberPower (1 / 2) (uniformRootInput (constantWeylFormInput f u))‖ ^ 2 =
      ‖physicalNumberPower (1 / 2) (uniformRootInput u)‖ ^ 2 +
      2 * (inner ℂ u.val ((ordinaryAnnihilationHalfMap f).compLpL 2 volume
        (unshiftedNumberGraphFamily u))).re + ‖f‖ ^ 2 * ‖u.val‖ ^ 2 :=
  fiberWeyl_const_physicalNumber_energy f (unshiftedNumberGraphFamily u)
    (uniformRootInput u) (uniformRootInput (constantWeylFormInput f u))
    (unshiftedNumberGraphFamily_embedding u) rfl

/-- Original physical full-space form in its native kinetic/number variables,
with the actual positive-cv singular annihilation pairing and factor minus two. -/
theorem fullSpacePhysicalForm_diagonal_kinetic (α : ℝ) (ha : 1 ≤ α) (u : FreeFormDomain) :
    (fullSpacePhysicalForm α ha (show freeFormOperator.domain from u)
      (show freeFormOperator.domain from u)).re =
    ‖freeMomentumModulus ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖ ^ 2 +
      α⁻¹ ^ 2 * ‖physicalNumberPower (1 / 2) (uniformRootInput u)‖ ^ 2 -
      2 * (weightedFullAlphaSingularAnnihilationForm unitConfigurationWeight
        unitConfigurationWeight_measurable (r := 1) (by norm_num) unitConfigurationWeight_bound
        unitConfigurationWeight_permutation α ha (dilationAmplitude (2 * Real.pi))
        (alphaFullFormGraphMap α (by linarith) u) (alphaFullFormGraphMap α (by linarith) u)).re := by
  have h := fullSpacePhysicalForm_diagonal_graph α ha u
  have hn := freeForm_norm_identity u
  rw [uniformRootInput_action] at h ⊢
  nlinarith only [h, hn]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis

/-- The original electron excitation form on a square-summable H1 family. -/
def pekarResidualElectronForm {I : Type*} (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1)
    (v : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) : ℝ :=
  pekarResidualKineticEnergy v - 3 * StrongCoupling.Pekar.massEnergy 1 * pekarResidualMassSq v -
    2 * ⟪StrongCoupling.Pekar.optimalField u, pekarResidualDensityField v⟫_ℝ

/-- Literal sum of the actual scalar electron forms, with convergence proved. -/
theorem pekarResidualElectronForm_hasSum {I : Type*} (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1)
    (v : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) :
    HasSum (fun i => StrongCoupling.Pekar.electronForm u (v i)) (pekarResidualElectronForm u v) := by
  have hp := (pekarResidualDensityField_hasSum v).mapL (innerSL ℝ (StrongCoupling.Pekar.optimalField u))
  exact ((pekarResidualKinetic_summable v).hasSum.sub
    ((pekarResidualMass_summable v).hasSum.mul_left (3 * StrongCoupling.Pekar.massEnergy 1))).sub
      (hp.mul_left 2)

theorem pekarResidualElectronForm_nonneg {I : Type*} (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1)
    (hmass : ‖u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : StrongCoupling.Pekar.electronEnergy u = StrongCoupling.Pekar.massEnergy 1)
    (v : lp (fun _ : I => StrongCoupling.Analysis.Sobolev.WeakSpace 1) 2) :
    0 ≤ pekarResidualElectronForm u v :=
  hasSum_le (fun i => StrongCoupling.Pekar.electronForm_nonneg u hmass henergy (v i))
    (hasSum_zero) (pekarResidualElectronForm_hasSum u v)

/-- The actual residual Bochner weak graph form; its zeroth and derivative
components are the original physical ones, not a supplied coordinate packet. -/
def pekarPhysicalElectronForm {I R : Type*} [Countable I] [NormedAddCommGroup R]
    [InnerProductSpace ℂ R] [CompleteSpace R] (b : HilbertBasis I ℂ R)
    (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (G : ResidualElectronSobolevSpace R) : ℝ :=
  (∑ j : Fin 3, ‖G.val (StrongCoupling.Analysis.Sobolev.firstIndex j)‖ ^ 2) -
    3 * StrongCoupling.Pekar.massEnergy 1 * ‖G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖ ^ 2 -
    2 * ⟪StrongCoupling.Pekar.optimalField u, pekarPhysicalResidualDensityField b G⟫_ℝ

theorem pekarPhysicalElectronForm_eq_coordinates {I R : Type*} [Countable I]
    [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
    (b : HilbertBasis I ℂ R) (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1)
    (G : ResidualElectronSobolevSpace R) :
    pekarPhysicalElectronForm b u G =
      pekarResidualElectronForm u (residualElectronGraphCoordinates b G) := by
  have hm := pekarResidualGraphComponent_mass b.orthonormal (residualElectronGraphCoordinates b G)
  have hk := pekarResidualGraphComponent_kinetic b.orthonormal (residualElectronGraphCoordinates b G)
  simp_rw [residualElectronGraphCoordinates_component] at hm hk
  unfold pekarPhysicalElectronForm pekarResidualElectronForm pekarPhysicalResidualDensityField
  rw [hm, hk]

theorem pekarPhysicalElectronForm_nonneg {I R : Type*} [Countable I]
    [NormedAddCommGroup R] [InnerProductSpace ℂ R] [CompleteSpace R]
    (b : HilbertBasis I ℂ R) (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1)
    (hmass : ‖u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : StrongCoupling.Pekar.electronEnergy u = StrongCoupling.Pekar.massEnergy 1)
    (G : ResidualElectronSobolevSpace R) : 0 ≤ pekarPhysicalElectronForm b u G := by
  rw [pekarPhysicalElectronForm_eq_coordinates]
  exact pekarResidualElectronForm_nonneg u hmass henergy _

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons

/-- Uniform constant fixed before coupling, state, and Weyl displacement. -/
def physicalEnergyWindowKineticConstant (e D : ℝ) : ℝ :=
  Real.sqrt (2 * (|e| + |D| + fullPhysicalKineticRemainder)) + 1

theorem physicalEnergyWindowKineticConstant_pos (e D : ℝ) :
    0 < physicalEnergyWindowKineticConstant e D := by
  unfold physicalEnergyWindowKineticConstant
  positivity

/-- Actual electron kinetic control from the original physical energy window. -/
theorem physicalEnergyWindow_kinetic (e D α : ℝ) (ha : 1 ≤ α)
    (u : FreeFormDomain) (hunit : ‖u.val‖ ^ 2 = 1)
    (henergy : (fullSpacePhysicalForm α ha (show freeFormOperator.domain from u)
      (show freeFormOperator.domain from u)).re ≤ e + D * α⁻¹ ^ 2) :
    ‖freeMomentumModulus ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖ ≤
      physicalEnergyWindowKineticConstant e D := by
  have hco := fullSpacePhysicalForm_kinetic_number_coercivity α ha u
  rw [hunit, mul_one] at hco
  have hi : 0 ≤ α⁻¹ := inv_nonneg.mpr (by linarith)
  have hi1 : α⁻¹ ≤ 1 := (inv_le_one₀ (by linarith : 0 < α)).mpr ha
  have hisq : α⁻¹ ^ 2 ≤ 1 := by nlinarith
  have hD : D * α⁻¹ ^ 2 ≤ |D| := calc
    D * α⁻¹ ^ 2 ≤ |D| * α⁻¹ ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self D) (sq_nonneg _)
    _ ≤ |D| * 1 := mul_le_mul_of_nonneg_left hisq (abs_nonneg D)
    _ = |D| := mul_one _
  have hN : 0 ≤ α⁻¹ ^ 2 * ‖freeRootNumber
      ⟨u.val, freeForm_rootNumber_mem (show freeFormOperator.domain from u)⟩‖ ^ 2 :=
    mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hb : 0 ≤ 2 * (|e| + |D| + fullPhysicalKineticRemainder) := by
    have := fullPhysicalKineticRemainder_pos
    positivity
  have hs := Real.sq_sqrt hb
  have hp := Real.sqrt_nonneg (2 * (|e| + |D| + fullPhysicalKineticRemainder))
  unfold physicalEnergyWindowKineticConstant
  nlinarith only [hco, henergy, hD, hN, le_abs_self e, hs, hp,
    norm_nonneg (freeMomentumModulus ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩)]

/-- The same uniform bound after any constant photon Weyl displacement. -/
theorem physicalEnergyWindow_displaced_kinetic (e D α : ℝ) (ha : 1 ≤ α)
    (u : FreeFormDomain) (hunit : ‖u.val‖ ^ 2 = 1)
    (henergy : (fullSpacePhysicalForm α ha (show freeFormOperator.domain from u)
      (show freeFormOperator.domain from u)).re ≤ e + D * α⁻¹ ^ 2) (f : OneBoson) :
    ‖freeMomentumModulus ⟨(constantWeylFreeInput f u).val,
      freeForm_momentum_mem (constantWeylFreeInput f u)⟩‖ ≤
      physicalEnergyWindowKineticConstant e D := by
  rw [constantWeylFreeInput_momentum_norm]
  exact physicalEnergyWindow_kinetic e D α ha u hunit henergy

end Spatial.Analysis

end
end
