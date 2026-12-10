import ExcitationLowerBound.Electron.Localization.PhysicalFullSpaceLocalization
import ExcitationLowerBound.Envelope.ConfigurationFullFieldSlices
import ExcitationLowerBound.Tube.Partition.FiberAnnihilationLimitValues
import ExcitationLowerBound.Tube.Partition.FiberConfigurationLaw
import ExcitationLowerBound.Tube.Partition.PhysicalFiberGraphWindowBound
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Energy.BoundedFormEvaluation
import StrongCoupling.Spatial.Fock.FiberWeyl

/-!
# Physical Alpha Graph Norms
-/

section

noncomputable section
namespace Spatial.Analysis

def numberPartitionParameter (C₀ α : ℝ) (n : ℕ) : ℝ := ((n:ℝ)-C₀*α^2)/(C₀*α^2)
def numberPartitionInner (C₀ α : ℝ) (n : ℕ) : ℝ := sinePartitionFirst (numberPartitionParameter C₀ α n)
def numberPartitionOuter (C₀ α : ℝ) (n : ℕ) : ℝ := sinePartitionSecond (numberPartitionParameter C₀ α n)

theorem numberPartition_identity (C₀ α : ℝ) (n : ℕ) :
    numberPartitionInner C₀ α n^2+numberPartitionOuter C₀ α n^2=1 :=
  sinePartition_identity _

theorem numberPartitionOuter_below (C₀ α : ℝ) (hC₀ : 0 < C₀) (hα : 0 < α)
    (n : ℕ) (hn : (n:ℝ) ≤ C₀*α^2) : numberPartitionOuter C₀ α n=0 := by
  apply (sinePartition_left _ ?_).2
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hn) (by positivity)

theorem numberPartitionInner_above (C₀ α : ℝ) (hC₀ : 0 < C₀) (hα : 0 < α)
    (n : ℕ) (hn : 2*C₀*α^2 ≤ (n:ℝ)) : numberPartitionInner C₀ α n=0 := by
  apply (sinePartition_right _ ?_).1
  change 1 ≤ ((n:ℝ)-C₀*α^2)/(C₀*α^2)
  apply (le_div_iff₀ (by positivity : 0 < C₀*α^2)).mpr
  linarith only [hn]

theorem numberPartition_increment (C₀ α : ℝ) (hC₀ : 0 < C₀) (hα : 0 < α) (n : ℕ) :
    |numberPartitionInner C₀ α (n+1)-numberPartitionInner C₀ α n|^2+
      |numberPartitionOuter C₀ α (n+1)-numberPartitionOuter C₀ α n|^2 ≤
      Real.pi^2*C₀⁻¹^2*α⁻¹^4 := by
  have h := sinePartition_increment (numberPartitionParameter C₀ α (n+1)) (numberPartitionParameter C₀ α n)
  have he : numberPartitionParameter C₀ α (n+1)-numberPartitionParameter C₀ α n=(C₀*α^2)⁻¹ := by
    unfold numberPartitionParameter
    rw [Nat.cast_add,Nat.cast_one]
    field_simp [ne_of_gt hC₀,ne_of_gt hα]
    ring
  rw [he] at h
  have hκ : Real.pi^2*|(C₀*α^2)⁻¹|^2=Real.pi^2*C₀⁻¹^2*α⁻¹^4 := by
    rw [abs_of_pos (inv_pos.mpr (by positivity : 0 < C₀*α^2)),mul_inv_rev,inv_pow]
    ring
  rw [hκ] at h
  exact h

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- Exact L2-smearing interaction localization on the original full-space
form domain. All electron integrability and native graph slices are derived. -/
theorem configurationPartition_full_annihilation_IMS
    (a b : ∀ n, Coordinates n → ℝ) (ha : ∀ n, Measurable (a n)) (hb : ∀ n, Measurable (b n))
    (hpart : ∀ n Y, (a n Y)^2+(b n Y)^2=1)
    (hpa : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)
    (hpb : ∀ n (τ : Equiv.Perm (Fin n)) Y, b n (fun i => Y (τ i))=b n Y)
    (κ : ℝ) (hκ : 0 ≤ κ) (hinc : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1),
      |a (n+1) K-a n (fun i => K i.succ)|^2+|b (n+1) K-b n (fun i => K i.succ)|^2 ≤ κ)
    (g : OneBoson) (u : FreeFormDomain) :
    let hab := fun n Y => (configuration_partition_component_bound _ _ (hpart n Y)).1
    let hbb := fun n Y => (configuration_partition_component_bound _ _ (hpart n Y)).2
    let v := realConfigurationFormInput a ha hab hpa u
    let w := realConfigurationFormInput b hb hbb hpb u
    let A₀ := weightedFullAnnihilationForm unitConfigurationWeight unitConfigurationWeight_measurable
      (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation g
    A₀ v v+A₀ w w-A₀ u u=weightedFullAnnihilationForm (configurationPartitionWeight a b)
      (configurationPartitionWeight_measurable a b ha hb) (div_nonneg hκ (by norm_num : (0:ℝ) ≤ 2))
      (configurationPartitionWeight_bound a b hpart κ hinc)
      (configurationPartitionWeight_permutation a b hpa hpb) g u u := by
  let hab := fun n Y => (configuration_partition_component_bound _ _ (hpart n Y)).1
  let hbb := fun n Y => (configuration_partition_component_bound _ _ (hpart n Y)).2
  let v := realConfigurationFormInput a ha hab hpa u
  let w := realConfigurationFormInput b hb hbb hpb u
  have hv := unshiftedNumberGraphFamily_localization_ae a ha hab hpa u
  have hw := unshiftedNumberGraphFamily_localization_ae b hb hbb hpb u
  have hSv := weightedFullAnnihilationForm_slices unitConfigurationWeight unitConfigurationWeight_measurable
    (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation g v
  have hSw := weightedFullAnnihilationForm_slices unitConfigurationWeight unitConfigurationWeight_measurable
    (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation g w
  have hSu := weightedFullAnnihilationForm_slices unitConfigurationWeight unitConfigurationWeight_measurable
    (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation g u
  have hSR := weightedFullAnnihilationForm_slices (configurationPartitionWeight a b)
    (configurationPartitionWeight_measurable a b ha hb) (div_nonneg hκ (by norm_num : (0:ℝ) ≤ 2))
    (configurationPartitionWeight_bound a b hpart κ hinc)
    (configurationPartitionWeight_permutation a b hpa hpb) g u
  let F := fun (t : FreeFormDomain) (x : Spatial.EuclideanSpace3) =>
    ⟪numberDomainEmbedding (1/2) (by norm_num) (unshiftedNumberGraphFamily t x),
      configurationWeightedAnnihilationHalfMap unitConfigurationWeight unitConfigurationWeight_measurable
        (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation
        (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) (unshiftedNumberGraphFamily t x)⟫_ℂ
  let H := fun x : Spatial.EuclideanSpace3 =>
    ⟪numberDomainEmbedding (1/2) (by norm_num) (unshiftedNumberGraphFamily u x),
      configurationWeightedAnnihilationHalfMap (configurationPartitionWeight a b)
        (configurationPartitionWeight_measurable a b ha hb) (div_nonneg hκ (by norm_num : (0:ℝ) ≤ 2))
        (configurationPartitionWeight_bound a b hpart κ hinc)
        (configurationPartitionWeight_permutation a b hpa hpb) (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) (unshiftedNumberGraphFamily u x)⟫_ℂ
  have hAdd : Integrable (fun x => F v x+F w x) volume := hSv.1.add hSw.1
  have hSum : (∫ x, F v x)+(∫ x, F w x)=∫ x, F v x+F w x :=
    (integral_add hSv.1 hSw.1).symm
  have hSub : (∫ x, F v x+F w x)-(∫ x, F u x)=∫ x, (F v x+F w x)-F u x :=
    (integral_sub hAdd hSu.1).symm
  dsimp only
  rw [hSv.2,hSw.2,hSu.2,hSR.2]
  change (∫ x, F v x)+(∫ x, F w x)-(∫ x, F u x)=∫ x, H x
  rw [hSum,hSub]
  apply integral_congr_ae
  filter_upwards [hv,hw] with x hx hy
  dsimp only [F,H]
  rw [hx,hy]
  exact configurationPartition_fock_annihilation_IMS a b ha hb hpart hpa hpb κ hκ hinc
    (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) (unshiftedNumberGraphFamily u x)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators
variable (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m n K)

theorem weightedFullAlphaAnnihilationForm_original (α : ℝ) (hα : 1 ≤ α)
    (g : OneBoson) (u : FreeFormDomain) :
    weightedFullAlphaAnnihilationForm m hm hr hb hp α hα g
      (alphaFullFormGraphMap α (by linarith) u) (alphaFullFormGraphMap α (by linarith) u)=
      ((α⁻¹:ℝ):ℂ)*weightedFullAnnihilationForm m hm hr hb hp g u u := by
  have he : alphaFullToFreeForm α hα (alphaFullFormGraphMap α (by linarith) u)=u :=
    (alphaFullFormGraphEquiv α (by linarith)).symm_apply_apply u
  rw [weightedFullAlphaAnnihilationForm_transport,he]

theorem weightedFullAlphaSingularAnnihilationForm_value_tendsto
    (α : ℝ) (hα : 1 ≤ α) (c : ℝ) (u : FreeFormDomain) :
    Tendsto (fun ℓ : PositiveCutoff => weightedFullAlphaAnnihilationForm m hm hr hb hp α hα
      (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property)
      (alphaFullFormGraphMap α (by linarith) u) (alphaFullFormGraphMap α (by linarith) u)) atTop
      (𝓝 (weightedFullAlphaSingularAnnihilationForm m hm hr hb hp α hα c
        (alphaFullFormGraphMap α (by linarith) u) (alphaFullFormGraphMap α (by linarith) u))) := by
  exact ((boundedFormEvaluation_continuous (alphaFullFormGraphMap α (by linarith) u)
    (alphaFullFormGraphMap α (by linarith) u)).tendsto _).comp
      (weightedFullAlphaSingularAnnihilationForm_tendsto m hm hr hb hp α hα c)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators
section
variable (a b : ∀ n, Coordinates n → ℝ) (ha : ∀ n, Measurable (a n)) (hb : ∀ n, Measurable (b n))
  (hpart : ∀ n Y, (a n Y)^2+(b n Y)^2=1)
  (hpa : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)
  (hpb : ∀ n (τ : Equiv.Perm (Fin n)) Y, b n (fun i => Y (τ i))=b n Y)
  (κ : ℝ) (hκ : 0 ≤ κ) (hinc : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1),
    |a (n+1) K-a n (fun i => K i.succ)|^2+|b (n+1) K-b n (fun i => K i.succ)|^2 ≤ κ)
  (α : ℝ) (hα : 1 ≤ α) (u : FreeFormDomain)
local notation "v" => realConfigurationFormInput a ha
  (fun n Y => And.left (configuration_partition_component_bound _ _ (hpart n Y))) hpa u
local notation "w" => realConfigurationFormInput b hb
  (fun n Y => And.right (configuration_partition_component_bound _ _ (hpart n Y))) hpb u
local notation "T" => alphaFullFormGraphMap α (by linarith)
local notation "W₀" => weightedFullAlphaAnnihilationForm unitConfigurationWeight unitConfigurationWeight_measurable
  (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation α hα
local notation "S₀" => weightedFullAlphaSingularAnnihilationForm unitConfigurationWeight unitConfigurationWeight_measurable
  (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation α hα
local notation "WR" => weightedFullAlphaAnnihilationForm (configurationPartitionWeight a b)
  (configurationPartitionWeight_measurable a b ha hb) (div_nonneg hκ (by norm_num : (0:ℝ) ≤ 2))
  (configurationPartitionWeight_bound a b hpart κ hinc) (configurationPartitionWeight_permutation a b hpa hpb) α hα
local notation "SR" => weightedFullAlphaSingularAnnihilationForm (configurationPartitionWeight a b)
  (configurationPartitionWeight_measurable a b ha hb) (div_nonneg hκ (by norm_num : (0:ℝ) ≤ 2))
  (configurationPartitionWeight_bound a b hpart κ hinc) (configurationPartitionWeight_permutation a b hpa hpb) α hα

theorem configurationPartition_full_alpha_annihilation_IMS (g : OneBoson) :
    W₀ g (T v) (T v)+W₀ g (T w) (T w)-W₀ g (T u) (T u)=WR g (T u) (T u) := by
  simp only [weightedFullAlphaAnnihilationForm_original]
  rw [←mul_add,←mul_sub]
  exact congrArg (fun z : ℂ => ((α⁻¹:ℝ):ℂ)*z)
    (configurationPartition_full_annihilation_IMS a b ha hb hpart hpa hpb κ hκ hinc g u)

/-- The original SINGULAR interaction identity, obtained from the existing
operator-norm limit. No finite-mode or finite-particle replacement remains. -/
theorem configurationPartition_full_singular_annihilation_IMS (c : ℝ) :
    S₀ c (T v) (T v)+S₀ c (T w) (T w)-S₀ c (T u) (T u)=SR c (T u) (T u) := by
  have hV := weightedFullAlphaSingularAnnihilationForm_value_tendsto unitConfigurationWeight
    unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
    unitConfigurationWeight_bound unitConfigurationWeight_permutation α hα c v
  have hW := weightedFullAlphaSingularAnnihilationForm_value_tendsto unitConfigurationWeight
    unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
    unitConfigurationWeight_bound unitConfigurationWeight_permutation α hα c w
  have hU := weightedFullAlphaSingularAnnihilationForm_value_tendsto unitConfigurationWeight
    unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
    unitConfigurationWeight_bound unitConfigurationWeight_permutation α hα c u
  have hR := weightedFullAlphaSingularAnnihilationForm_value_tendsto (configurationPartitionWeight a b)
    (configurationPartitionWeight_measurable a b ha hb) (div_nonneg hκ (by norm_num : (0:ℝ) ≤ 2))
    (configurationPartitionWeight_bound a b hpart κ hinc) (configurationPartitionWeight_permutation a b hpa hpb) α hα c u
  have he : (fun ℓ : PositiveCutoff => W₀ (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property) (T v) (T v)+
      W₀ (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property) (T w) (T w)-
      W₀ (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property) (T u) (T u))=
      (fun ℓ : PositiveCutoff => WR (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property) (T u) (T u)) :=
    funext (fun ℓ => configurationPartition_full_alpha_annihilation_IMS a b ha hb hpart hpa hpb κ hκ hinc α hα u _)
  have hR' : Tendsto (fun ℓ : PositiveCutoff => W₀ (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property) (T v) (T v)+
      W₀ (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property) (T w) (T w)-
      W₀ (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property) (T u) (T u)) atTop (𝓝 (SR c (T u) (T u))) := by
    rw [he]
    exact hR
  exact tendsto_nhds_unique ((hV.add hW).sub hU) hR'
end
end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Original electron/Fock tensor norm identity for any actual bounded
phonon partition. Valid on infinite electron volume. -/
theorem amplify_partition_norm_sq (T S : BosonicFockSpace →L[ℂ] BosonicFockSpace)
    (hpart : ∀ v, ‖T v‖^2+‖S v‖^2=‖v‖^2) (U : ElectronPhononSpace) :
    ‖amplify volume T U‖^2+‖amplify volume S U‖^2=‖U‖^2 := by
  have hiT := (Lp.memLp (amplify volume T U)).integrable_norm_pow (p := 2) (by norm_num)
  have hiS := (Lp.memLp (amplify volume S U)).integrable_norm_pow (p := 2) (by norm_num)
  rw [l2_norm_sq (𝕜 := ℂ) (amplify volume T U),l2_norm_sq (𝕜 := ℂ) (amplify volume S U),
    l2_norm_sq (𝕜 := ℂ) U,←integral_add hiT hiS]
  apply integral_congr_ae
  filter_upwards [amplify_ae volume T U,amplify_ae volume S U] with x hx hy
  rw [hx,hy]
  exact hpart (U x)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- The original full-space norm, kinetic and number terms have ZERO
localization error. All localized vectors belong to the original form graph. -/
theorem configurationPartition_full_free_norms
    (a b : ∀ n, Coordinates n → ℝ) (ha : ∀ n, Measurable (a n)) (hb : ∀ n, Measurable (b n))
    (hpart : ∀ n Y, (a n Y)^2+(b n Y)^2=1)
    (hpa : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)
    (hpb : ∀ n (τ : Equiv.Perm (Fin n)) Y, b n (fun i => Y (τ i))=b n Y)
    (u : FreeFormDomain) :
    let hab := fun n Y => (configuration_partition_component_bound _ _ (hpart n Y)).1
    let hbb := fun n Y => (configuration_partition_component_bound _ _ (hpart n Y)).2
    let v := realConfigurationFormInput a ha hab hpa u
    let w := realConfigurationFormInput b hb hbb hpb u
    ‖v.val‖^2+‖w.val‖^2=‖u.val‖^2 ∧
    ‖freeMomentumModulus ⟨v.val,freeForm_momentum_mem (show freeFormOperator.domain from v)⟩‖^2+
      ‖freeMomentumModulus ⟨w.val,freeForm_momentum_mem (show freeFormOperator.domain from w)⟩‖^2=
      ‖freeMomentumModulus ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖^2 ∧
    ‖physicalNumberPower (1/2) (uniformRootInput v)‖^2+
      ‖physicalNumberPower (1/2) (uniformRootInput w)‖^2=
      ‖physicalNumberPower (1/2) (uniformRootInput u)‖^2 := by
  let hab := fun n Y => (configuration_partition_component_bound _ _ (hpart n Y)).1
  let hbb := fun n Y => (configuration_partition_component_bound _ _ (hpart n Y)).2
  let T := realConfigurationMultiplier a ha hab hpa
  let S := realConfigurationMultiplier b hb hbb hpb
  have hTS : ∀ z, ‖T z‖^2+‖S z‖^2=‖z‖^2 := realConfigurationMultiplier_partition_norm a b ha hb hpart hpa hpb
  dsimp only
  refine ⟨?_,?_,?_⟩
  · exact amplify_partition_norm_sq T S hTS u.val
  · rw [realConfigurationFormInput_momentum,realConfigurationFormInput_momentum]
    exact amplify_partition_norm_sq T S hTS _
  · rw [realConfigurationFormInput_numberHalf,realConfigurationFormInput_numberHalf]
    exact amplify_partition_norm_sq T S hTS _

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform
section
variable (a b : ∀ n, Coordinates n → ℝ) (ha : ∀ n, Measurable (a n)) (hb : ∀ n, Measurable (b n))
  (hpart : ∀ n Y, (a n Y)^2+(b n Y)^2=1)
  (hpa : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)
  (hpb : ∀ n (τ : Equiv.Perm (Fin n)) Y, b n (fun i => Y (τ i))=b n Y)
  (u : FreeFormDomain)
local notation "v" => realConfigurationFormInput a ha
  (fun n Y => And.left (configuration_partition_component_bound _ _ (hpart n Y))) hpa u
local notation "w" => realConfigurationFormInput b hb
  (fun n Y => And.right (configuration_partition_component_bound _ _ (hpart n Y))) hpb u

theorem configurationPartition_full_formGraph_norm : ‖v‖^2+‖w‖^2=‖u‖^2 := by
  obtain ⟨hNorm,hP,hN⟩ := configurationPartition_full_free_norms a b ha hb hpart hpa hpb u
  simp only [uniformRootInput_action] at hN
  have hv := freeForm_norm_identity v
  have hw := freeForm_norm_identity w
  have hu := freeForm_norm_identity u
  nlinarith only [hv,hw,hu,hNorm,hP,hN]

theorem configurationPartition_full_alphaGraph_norm (α : ℝ) (hα : 1 ≤ α) :
    ‖alphaFullFormGraphMap α (by linarith) v‖^2+
      ‖alphaFullFormGraphMap α (by linarith) w‖^2=‖alphaFullFormGraphMap α (by linarith) u‖^2 := by
  obtain ⟨hNorm,hP,hN⟩ := configurationPartition_full_free_norms a b ha hb hpart hpa hpb u
  simp only [uniformRootInput_action] at hN
  have hv := alphaFullFormGraphInput_norm_sq α (by linarith) v
  have hw := alphaFullFormGraphInput_norm_sq α (by linarith) w
  have hu := alphaFullFormGraphInput_norm_sq α (by linarith) u
  have hNα := congrArg (fun z : ℝ => α⁻¹^2*z) hN
  change ‖alphaFullFormGraphMap α (by linarith) v‖^2=_ at hv
  change ‖alphaFullFormGraphMap α (by linarith) w‖^2=_ at hw
  change ‖alphaFullFormGraphMap α (by linarith) u‖^2=_ at hu
  nlinarith only [hv,hw,hu,hNorm,hP,hNα]
end
end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform
section
variable (a b : ∀ n, Coordinates n → ℝ) (ha : ∀ n, Measurable (a n)) (hb : ∀ n, Measurable (b n))
  (hpart : ∀ n Y, (a n Y)^2+(b n Y)^2=1)
  (hpa : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)
  (hpb : ∀ n (τ : Equiv.Perm (Fin n)) Y, b n (fun i => Y (τ i))=b n Y)
  (κ : ℝ) (hκ : 0 ≤ κ) (hinc : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1),
    |a (n+1) K-a n (fun i => K i.succ)|^2+|b (n+1) K-b n (fun i => K i.succ)|^2 ≤ κ)
  (α : ℝ) (hα : 1 ≤ α) (u : FreeFormDomain)
local notation "v" => realConfigurationFormInput a ha
  (fun n Y => And.left (configuration_partition_component_bound _ _ (hpart n Y))) hpa u
local notation "w" => realConfigurationFormInput b hb
  (fun n Y => And.right (configuration_partition_component_bound _ _ (hpart n Y))) hpb u
local notation "T" => alphaFullFormGraphMap α (by linarith)
local notation "cᵥ" => dilationAmplitude (2*Real.pi)
local notation "SR" => weightedFullAlphaSingularAnnihilationForm (configurationPartitionWeight a b)
  (configurationPartitionWeight_measurable a b ha hb) (div_nonneg hκ (by norm_num : (0:ℝ) ≤ 2))
  (configurationPartitionWeight_bound a b hpart κ hinc) (configurationPartitionWeight_permutation a b hpa hpb) α hα
local notation "q" => fullSpacePhysicalForm α hα

theorem configurationPartition_full_physical_defect :
    (q (show freeFormOperator.domain from v) (show freeFormOperator.domain from v)).re+
      (q (show freeFormOperator.domain from w) (show freeFormOperator.domain from w)).re-
      (q (show freeFormOperator.domain from u) (show freeFormOperator.domain from u)).re=
      -2*(SR cᵥ (T u) (T u)).re := by
  have hGraph := configurationPartition_full_formGraph_norm a b ha hb hpart hpa hpb u
  have hfree := configurationPartition_full_free_norms a b ha hb hpart hpa hpb u
  have hNorm := hfree.1
  have hNα := congrArg (fun z : ℝ => (α⁻¹^2-1)*z) hfree.2.2
  have hS := congrArg Complex.re
    (configurationPartition_full_singular_annihilation_IMS a b ha hb hpart hpa hpb κ hκ hinc α hα u cᵥ)
  simp only [Complex.add_re,Complex.sub_re] at hS
  rw [fullSpacePhysicalForm_diagonal_graph,fullSpacePhysicalForm_diagonal_graph,fullSpacePhysicalForm_diagonal_graph]
  linear_combination hGraph-hNorm+hNα-2*hS

include hκ hinc in
theorem configurationPartition_full_physical_error :
    |(q (show freeFormOperator.domain from v) (show freeFormOperator.domain from v)).re+
      (q (show freeFormOperator.domain from w) (show freeFormOperator.domain from w)).re-
      (q (show freeFormOperator.domain from u) (show freeFormOperator.domain from u)).re| ≤
      2*weightedPhysicalFieldConstant cᵥ*κ*‖T u‖^2 := by
  rw [configurationPartition_full_physical_defect a b ha hb hpart hpa hpb κ hκ hinc α hα u]
  have hB := weightedFullSingularAnnihilationForm_alphaGraph_bound (configurationPartitionWeight a b)
    (configurationPartitionWeight_measurable a b ha hb) (div_nonneg hκ (by norm_num : (0:ℝ) ≤ 2))
    (configurationPartitionWeight_bound a b hpart κ hinc) (configurationPartitionWeight_permutation a b hpa hpb)
    α hα cᵥ (T u)
  calc
    _ = 2*|(SR cᵥ (T u) (T u)).re| := by rw [abs_mul]; norm_num
    _ ≤ 2*‖SR cᵥ (T u) (T u)‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
    _ ≤ 2*(2*weightedPhysicalFieldConstant cᵥ*(κ/2)*‖T u‖^2) :=
      mul_le_mul_of_nonneg_left hB (by norm_num)
    _ = _ := by ring
end
end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- Exact physical free energy controlling configuration IMS; every norm
is the original ambient momentum or number action. -/
theorem alphaFullFormGraphMap_norm_physical (α : ℝ) (hα : 1 ≤ α) (u : FreeFormDomain) :
    ‖alphaFullFormGraphMap α (by linarith) u‖^2=
      ‖freeMomentumModulus ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖^2+
      α⁻¹^2*‖physicalNumberPower (1/2) (uniformRootInput u)‖^2+‖u.val‖^2 := by
  have h := alphaFullFormGraphInput_norm_sq α (by linarith) u
  change ‖alphaFullFormGraphMap α (by linarith) u‖^2=_ at h
  rw [uniformRootInput_action]
  linear_combination h

end Spatial.Analysis

end
end
