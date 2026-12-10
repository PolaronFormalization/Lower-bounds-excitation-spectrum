import ExcitationLowerBound.Center.Measure.BochnerDiagonalGraphs
import ExcitationLowerBound.Center.Measure.CenterResponseCovariance
import ExcitationLowerBound.Tube.Partition.ConfigurationFiberNumberInputs
import ExcitationLowerBound.Tube.Partition.FiberAnnihilationLimitValues
import ExcitationLowerBound.Tube.Partition.FiberConfigurationLaw
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Energy.PhysicalVariationalInputs
import StrongCoupling.Spatial.Energy.WeightedPhysicalFieldBounds
import StrongCoupling.Spatial.Operators.GraphIntegration

/-!
# Physical Fiber Graph Window Bound
-/

section

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators
variable {J : Type*}
section
variable (a b : ∀ n, Coordinates n → ℝ) (ha : ∀ n, Measurable (a n)) (hb : ∀ n, Measurable (b n))
  (hpart : ∀ n Y, (a n Y)^2+(b n Y)^2=1)
  (hpa : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)
  (hpb : ∀ n (τ : Equiv.Perm (Fin n)) Y, b n (fun i => Y (τ i))=b n Y)
  (B : HilbertBasis J ℂ OneBoson)
  (hIa : ∀ n q Y, a n (configurationShift n q Y)=a n Y)
  (hIb : ∀ n q Y, b n (configurationShift n q Y)=b n Y)
  (κ : ℝ) (hκ : 0 ≤ κ) (hinc : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1),
    |a (n+1) K-a n (fun i => K i.succ)|^2+|b (n+1) K-b n (fun i => K i.succ)|^2 ≤ κ)
  (α : ℝ) (hα : 1 ≤ α) (u : (jointMomentumNumber B).domain)
local notation "v" => realConfigurationFiberInput a ha
  (fun n Y => And.left (configuration_partition_component_bound _ _ (hpart n Y))) hpa B hIa u
local notation "w" => realConfigurationFiberInput b hb
  (fun n Y => And.right (configuration_partition_component_bound _ _ (hpart n Y))) hpb B hIb u
local notation "T" => fiberPhysicalGraphLift B α hα
local notation "W₀" => weightedFiberAnnihilationForm unitConfigurationWeight unitConfigurationWeight_measurable
  (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation B α hα
local notation "S₀" => weightedFiberSingularAnnihilationForm unitConfigurationWeight unitConfigurationWeight_measurable
  (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation B unitConfigurationWeight_covariance α hα
local notation "WR" => weightedFiberAnnihilationForm (configurationPartitionWeight a b)
  (configurationPartitionWeight_measurable a b ha hb) (div_nonneg hκ (by norm_num : (0:ℝ) ≤ 2))
  (configurationPartitionWeight_bound a b hpart κ hinc) (configurationPartitionWeight_permutation a b hpa hpb) B α hα
local notation "SR" => weightedFiberSingularAnnihilationForm (configurationPartitionWeight a b)
  (configurationPartitionWeight_measurable a b ha hb) (div_nonneg hκ (by norm_num : (0:ℝ) ≤ 2))
  (configurationPartitionWeight_bound a b hpart κ hinc) (configurationPartitionWeight_permutation a b hpa hpb)
  B (configurationPartitionWeight_translation a b hIa hIb) α hα

theorem configurationPartition_fiber_alpha_annihilation_IMS (g : OneBoson) :
    W₀ g (T v) (T v)+W₀ g (T w) (T w)-W₀ g (T u) (T u)=WR g (T u) (T u) := by
  have hv := configurationFiberNumberMap_localization a ha
    (fun n Y => (configuration_partition_component_bound _ _ (hpart n Y)).1) hpa B hIa α hα u
  have hw := configurationFiberNumberMap_localization b hb
    (fun n Y => (configuration_partition_component_bound _ _ (hpart n Y)).2) hpb B hIb α hα u
  simp only [weightedFiberAnnihilationForm_native]
  simp only [hv,hw]
  rw [←mul_add,←mul_sub]
  exact congrArg (fun z : ℂ => ((α⁻¹:ℝ):ℂ)*z)
    (configurationPartition_fock_annihilation_IMS a b ha hb hpart hpa hpb κ hκ hinc g (alphaFiberNumberMap B α hα (T u)))

theorem configurationPartition_fiber_singular_annihilation_IMS (c : ℝ) :
    S₀ c (T v) (T v)+S₀ c (T w) (T w)-S₀ c (T u) (T u)=SR c (T u) (T u) := by
  have hV := weightedFiberSingularAnnihilationForm_value_tendsto unitConfigurationWeight unitConfigurationWeight_measurable
    (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation B unitConfigurationWeight_covariance α hα c (T v)
  have hW := weightedFiberSingularAnnihilationForm_value_tendsto unitConfigurationWeight unitConfigurationWeight_measurable
    (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation B unitConfigurationWeight_covariance α hα c (T w)
  have hU := weightedFiberSingularAnnihilationForm_value_tendsto unitConfigurationWeight unitConfigurationWeight_measurable
    (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation B unitConfigurationWeight_covariance α hα c (T u)
  have hR := weightedFiberSingularAnnihilationForm_value_tendsto (configurationPartitionWeight a b)
    (configurationPartitionWeight_measurable a b ha hb) (div_nonneg hκ (by norm_num : (0:ℝ) ≤ 2))
    (configurationPartitionWeight_bound a b hpart κ hinc) (configurationPartitionWeight_permutation a b hpa hpb)
    B (configurationPartitionWeight_translation a b hIa hIb) α hα c (T u)
  have he : (fun ℓ : PositiveCutoff => W₀ (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property) (T v) (T v)+
      W₀ (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property) (T w) (T w)-
      W₀ (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property) (T u) (T u))=
      (fun ℓ : PositiveCutoff => WR (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property) (T u) (T u)) :=
    funext (fun ℓ => configurationPartition_fiber_alpha_annihilation_IMS a b ha hb hpart hpa hpb B hIa hIb κ hκ hinc α hα u _)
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
open scoped BigOperators
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators
variable {J : Type*}

theorem alphaFiberGraph_norm_sq (B : HilbertBasis J ℂ OneBoson) (α : ℝ) (hα : 1 ≤ α)
    (u : AlphaMomentumNumberGraph B α) :
    ‖u‖^2=‖alphaFiberAmbient B α u‖^2+
      (∑ j : Fin 3, ‖phononMomentum B j (alphaFiberMomentumInput B α u j)‖^2)+
      α⁻¹^2*‖numberPower Sector (1/2) (alphaFiberNumberInput B α (by linarith) u)‖^2 := by
  have hsq := graphDomain_norm_sq (alphaJointMomentumNumber B α) (alphaJointMomentumNumber_closed B α) u
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_sum_type] at hsq
  simp only [Fintype.sum_unique] at hsq
  have hN : graphAction (alphaJointMomentumNumber B α) (alphaJointMomentumNumber_closed B α) u (.inr ())=
      ((α⁻¹:ℝ):ℂ) • numberPower Sector (1/2) (alphaFiberNumberInput B α (by linarith) u) := by
    have h := congrArg (fun v => graphAction (alphaJointMomentumNumber B α)
      (alphaJointMomentumNumber_closed B α) v (.inr ()))
      ((graphDomainEquiv (alphaJointMomentumNumber B α) (alphaJointMomentumNumber_closed B α)).apply_symm_apply u)
    change alphaJointMomentumNumber B α (alphaFiberInput B α u) (.inr ())=_ at h
    rw [←h,alphaJointMomentumNumber_apply]
    let v : (alphaNumberHalf α).domain := ⟨(alphaFiberInput B α u).val,
      (Submodule.mem_iInf _).mp (alphaFiberInput B α u).property (.inr ())⟩
    change alphaNumberHalf α v=_
    rw [alphaNumberHalf_action α (by linarith)]
    congr 2
    exact Subtype.ext (alphaFiberInput_val B α u)
  rw [hN,norm_smul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hsq
  simp_rw [←alphaFiberMomentumInput_action] at hsq
  change ‖u‖^2=‖alphaFiberAmbient B α u‖^2+_ at hsq
  simpa only [add_assoc] using hsq

theorem fiberPhysicalGraphLift_norm_physical (B : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (u : (jointMomentumNumber B).domain) :
    ‖fiberPhysicalGraphLift B α hα u‖^2=‖u.val‖^2+
      (∑ j : Fin 3, ‖phononMomentum B j (fiberMomentumInput B u j)‖^2)+
      α⁻¹^2*‖phononNumberPower (1/2) (fiberNumberInput B u)‖^2 := by
  have hA := fiberPhysicalGraphLift_ambient B α hα u
  have hP (j : Fin 3) : alphaFiberMomentumInput B α (fiberPhysicalGraphLift B α hα u) j=
      fiberMomentumInput B u j := Subtype.ext hA
  have hN : alphaFiberNumberInput B α (by linarith) (fiberPhysicalGraphLift B α hα u)=
      fiberNumberInput B u := Subtype.ext hA
  have h := alphaFiberGraph_norm_sq B α hα (fiberPhysicalGraphLift B α hα u)
  simp_rw [hP] at h
  rw [hA,hN] at h
  exact h

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}
section
variable (a b : ∀ n, Coordinates n → ℝ) (ha : ∀ n, Measurable (a n)) (hb : ∀ n, Measurable (b n))
  (hpart : ∀ n Y, (a n Y)^2+(b n Y)^2=1)
  (hpa : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)
  (hpb : ∀ n (τ : Equiv.Perm (Fin n)) Y, b n (fun i => Y (τ i))=b n Y)
  (B : HilbertBasis J ℂ OneBoson)
  (hIa : ∀ n q Y, a n (configurationShift n q Y)=a n Y)
  (hIb : ∀ n q Y, b n (configurationShift n q Y)=b n Y)
  (u : (jointMomentumNumber B).domain)
local notation "v" => realConfigurationFiberInput a ha
  (fun n Y => And.left (configuration_partition_component_bound _ _ (hpart n Y))) hpa B hIa u
local notation "w" => realConfigurationFiberInput b hb
  (fun n Y => And.right (configuration_partition_component_bound _ _ (hpart n Y))) hpb B hIb u

theorem configurationPartition_fiber_free_norms :
    ‖(v).val‖^2+‖(w).val‖^2=‖u.val‖^2 ∧
    (∀ j, ‖phononMomentum B j (fiberMomentumInput B v j)‖^2+
      ‖phononMomentum B j (fiberMomentumInput B w j)‖^2=
      ‖phononMomentum B j (fiberMomentumInput B u j)‖^2) ∧
    ‖phononNumberPower (1/2) (fiberNumberInput B v)‖^2+
      ‖phononNumberPower (1/2) (fiberNumberInput B w)‖^2=
      ‖phononNumberPower (1/2) (fiberNumberInput B u)‖^2 := by
  let ba := fun n Y => (configuration_partition_component_bound _ _ (hpart n Y)).1
  let bb := fun n Y => (configuration_partition_component_bound _ _ (hpart n Y)).2
  let M := realConfigurationMultiplier a ha ba hpa
  let N := realConfigurationMultiplier b hb bb hpb
  have hMN : ∀ z, ‖M z‖^2+‖N z‖^2=‖z‖^2 := realConfigurationMultiplier_partition_norm a b ha hb hpart hpa hpb
  refine ⟨hMN u.val,?_,?_⟩
  · intro j
    rw [realConfigurationFiberInput_momentum,realConfigurationFiberInput_momentum]
    exact hMN _
  · rw [realConfigurationFiberInput_numberHalf,realConfigurationFiberInput_numberHalf]
    exact hMN _

theorem configurationPartition_fiber_alphaGraph_norm (α : ℝ) (hα : 1 ≤ α) :
    ‖fiberPhysicalGraphLift B α hα v‖^2+‖fiberPhysicalGraphLift B α hα w‖^2=
      ‖fiberPhysicalGraphLift B α hα u‖^2 := by
  obtain ⟨hNorm,hP,hN⟩ := configurationPartition_fiber_free_norms a b ha hb hpart hpa hpb B hIa hIb u
  have hsum : (∑ j : Fin 3, ‖phononMomentum B j (fiberMomentumInput B v j)‖^2)+
      (∑ j : Fin 3, ‖phononMomentum B j (fiberMomentumInput B w j)‖^2)=
      (∑ j : Fin 3, ‖phononMomentum B j (fiberMomentumInput B u j)‖^2) := by
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => hP j)
  have hv := fiberPhysicalGraphLift_norm_physical B α hα v
  have hw := fiberPhysicalGraphLift_norm_physical B α hα w
  have hu := fiberPhysicalGraphLift_norm_physical B α hα u
  linear_combination hv+hw-hu+hNorm+hsum+α⁻¹^2*hN
end
end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators
variable (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m n K)

theorem weightedPhysicalFieldConstant_pos (c : ℝ) : 0 < weightedPhysicalFieldConstant c := by
  unfold weightedPhysicalFieldConstant
  positivity

/-- The existing sharp physical weighted-field estimate in the exact alpha
form norm. This retains the physical number and electron kinetic scales. -/
theorem weightedFullSingularAnnihilationForm_alphaGraph_bound
    (α : ℝ) (hα : 1 ≤ α) (c : ℝ) (u : AlphaFullFormDomain α) :
    ‖weightedFullAlphaSingularAnnihilationForm m hm hr hb hp α hα c u u‖ ≤
      2*weightedPhysicalFieldConstant c*r*‖u‖^2 := by
  have h := weightedFullSingularAnnihilationForm_physical_bound m hm hr hb hp α hα c u
  have hN := alphaFullNumberMap_scaled_bound α hα u
  have hP := alphaFullToFreeForm_kinetic_bound α hα u
  have hA : ‖alphaFullPhysicalInclusion α u‖ ≤ ‖u‖ :=
    graphInclusion_bound (alphaFullFormOperator α) (alphaFullFormOperator_closed α) u
  have hC : 0 ≤ weightedPhysicalFieldConstant c := (weightedPhysicalFieldConstant_pos c).le
  have hL := mul_le_mul_of_nonneg_left hN (mul_nonneg hC hr)
  have hR := add_le_add hP hA
  have hMul := mul_le_mul hL hR
    (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (mul_nonneg hC hr) (norm_nonneg u))
  exact h.trans (hMul.trans_eq (by ring))

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators
variable {J : Type*}
variable (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m n K)

theorem weightedFiberSingularAnnihilationForm_alphaGraph_bound (B : HilbertBasis J ℂ OneBoson)
    (hInv : ∀ n q K, m n (configurationShift (n+1) q K)=m n K)
    (α : ℝ) (hα : 1 ≤ α) (c : ℝ) (u : AlphaMomentumNumberGraph B α) :
    ‖weightedFiberSingularAnnihilationForm m hm hr hb hp B hInv α hα c u u‖ ≤
      2*weightedPhysicalFieldConstant c*r*‖u‖^2 := by
  have h := weightedFiberSingularAnnihilationForm_physical_bound m hm hr hb hp B hInv α hα c u
  have hN : α⁻¹*‖alphaFiberNumberMap B α hα u‖ ≤ ‖u‖ := alphaFiberNumberLinear_scaled_bound B α hα u
  have hP : alphaFiberMomentumNorm B α u ≤ ‖u‖ := alphaFiberMomentum_norm_bound B α u
  have hA : ‖alphaFiberAmbient B α u‖ ≤ ‖u‖ :=
    graphInclusion_bound (alphaJointMomentumNumber B α) (alphaJointMomentumNumber_closed B α) u
  have hC := (weightedPhysicalFieldConstant_pos c).le
  have hL := mul_le_mul_of_nonneg_left hN (mul_nonneg hC hr)
  have hR := add_le_add hP hA
  have hMul := mul_le_mul hL hR
    (add_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (mul_nonneg (mul_nonneg hC hr) (norm_nonneg u))
  exact h.trans (hMul.trans_eq (by ring))

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators
variable {J : Type*}

theorem zeroMomentumPhysicalForm_diagonal_graph (B : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (u : (jointMomentumNumber B).domain) :
    (zeroMomentumPhysicalForm B α hα u u).re=‖fiberPhysicalGraphLift B α hα u‖^2-‖u.val‖^2-
      2*(weightedFiberSingularAnnihilationForm unitConfigurationWeight unitConfigurationWeight_measurable
        (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation B unitConfigurationWeight_covariance
        α hα (dilationAmplitude (2*Real.pi)) (fiberPhysicalGraphLift B α hα u) (fiberPhysicalGraphLift B α hα u)).re := by
  let T := fiberPhysicalGraphLift B α hα
  have h := weightedFiberHamiltonianForm_negative_coupling unitConfigurationWeight unitConfigurationWeight_measurable
    (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation B unitConfigurationWeight_covariance
    α hα (dilationAmplitude (2*Real.pi)) (T u)
  change (zeroMomentumPhysicalForm B α hα u u).re=_ at h
  have hg := graphDomain_norm_sq (alphaJointMomentumNumber B α) (alphaJointMomentumNumber_closed B α) (T u)
  change ‖T u‖^2=‖alphaFiberAmbient B α (T u)‖^2+_ at hg
  rw [fiberPhysicalGraphLift_ambient] at hg
  linear_combination h-hg
section
variable (a b : ∀ n, Coordinates n → ℝ) (ha : ∀ n, Measurable (a n)) (hb : ∀ n, Measurable (b n))
  (hpart : ∀ n Y, (a n Y)^2+(b n Y)^2=1)
  (hpa : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)
  (hpb : ∀ n (τ : Equiv.Perm (Fin n)) Y, b n (fun i => Y (τ i))=b n Y)
  (B : HilbertBasis J ℂ OneBoson)
  (hIa : ∀ n q Y, a n (configurationShift n q Y)=a n Y)
  (hIb : ∀ n q Y, b n (configurationShift n q Y)=b n Y)
  (κ : ℝ) (hκ : 0 ≤ κ) (hinc : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1),
    |a (n+1) K-a n (fun i => K i.succ)|^2+|b (n+1) K-b n (fun i => K i.succ)|^2 ≤ κ)
  (α : ℝ) (hα : 1 ≤ α) (u : (jointMomentumNumber B).domain)
local notation "v" => realConfigurationFiberInput a ha
  (fun n Y => And.left (configuration_partition_component_bound _ _ (hpart n Y))) hpa B hIa u
local notation "w" => realConfigurationFiberInput b hb
  (fun n Y => And.right (configuration_partition_component_bound _ _ (hpart n Y))) hpb B hIb u
local notation "T" => fiberPhysicalGraphLift B α hα
local notation "cᵥ" => dilationAmplitude (2*Real.pi)
local notation "SR" => weightedFiberSingularAnnihilationForm (configurationPartitionWeight a b)
  (configurationPartitionWeight_measurable a b ha hb) (div_nonneg hκ (by norm_num : (0:ℝ) ≤ 2))
  (configurationPartitionWeight_bound a b hpart κ hinc) (configurationPartitionWeight_permutation a b hpa hpb)
  B (configurationPartitionWeight_translation a b hIa hIb) α hα
local notation "q" => zeroMomentumPhysicalForm B α hα

theorem configurationPartition_fiber_physical_defect :
    (q v v).re+(q w w).re-(q u u).re=-2*(SR cᵥ (T u) (T u)).re := by
  have hGraph := configurationPartition_fiber_alphaGraph_norm a b ha hb hpart hpa hpb B hIa hIb u α hα
  have hNorm := (configurationPartition_fiber_free_norms a b ha hb hpart hpa hpb B hIa hIb u).1
  have hS := congrArg Complex.re
    (configurationPartition_fiber_singular_annihilation_IMS a b ha hb hpart hpa hpb B hIa hIb κ hκ hinc α hα u cᵥ)
  simp only [Complex.add_re,Complex.sub_re] at hS
  rw [zeroMomentumPhysicalForm_diagonal_graph,zeroMomentumPhysicalForm_diagonal_graph,zeroMomentumPhysicalForm_diagonal_graph]
  linear_combination hGraph-hNorm-2*hS

include hκ hinc in
theorem configurationPartition_fiber_physical_error :
    |(q v v).re+(q w w).re-(q u u).re| ≤ 2*weightedPhysicalFieldConstant cᵥ*κ*‖T u‖^2 := by
  rw [configurationPartition_fiber_physical_defect a b ha hb hpart hpa hpb B hIa hIb κ hκ hinc α hα u]
  have hB := weightedFiberSingularAnnihilationForm_alphaGraph_bound (configurationPartitionWeight a b)
    (configurationPartitionWeight_measurable a b ha hb) (div_nonneg hκ (by norm_num : (0:ℝ) ≤ 2))
    (configurationPartitionWeight_bound a b hpart κ hinc) (configurationPartitionWeight_permutation a b hpa hpb)
    B (configurationPartitionWeight_translation a b hIa hIb) α hα cᵥ (T u)
  calc
    _ = 2*|(SR cᵥ (T u) (T u)).re| := by rw [abs_mul]; norm_num
    _ ≤ 2*‖SR cᵥ (T u) (T u)‖ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
    _ ≤ 2*(2*weightedPhysicalFieldConstant cᵥ*(κ/2)*‖T u‖^2) := mul_le_mul_of_nonneg_left hB (by norm_num)
    _ = _ := by ring
end
end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons
variable {J : Type*}

def physicalFiberGraphWindowConstant (B : HilbertBasis J ℂ OneBoson) (D : ℝ) : ℝ :=
  2 * (|D| + weightedFiberInteractionRemainder unitConfigurationWeight
    unitConfigurationWeight_measurable (r := 1) (by norm_num) unitConfigurationWeight_bound
    unitConfigurationWeight_permutation B unitConfigurationWeight_covariance (-dilationAmplitude (2 * Real.pi)) + 2)

lemma physicalFiberGraphWindowConstant_pos (B : HilbertBasis J ℂ OneBoson) (D : ℝ) :
    0 < physicalFiberGraphWindowConstant B D := by
  have h := weightedFiberInteractionRemainder_nonneg unitConfigurationWeight
    unitConfigurationWeight_measurable (r := 1) (by norm_num) unitConfigurationWeight_bound
    unitConfigurationWeight_permutation B unitConfigurationWeight_covariance (-dilationAmplitude (2 * Real.pi))
  unfold physicalFiberGraphWindowConstant
  positivity

/-- One graph ball for every normalized original state in the physical energy window. -/
theorem physicalFiberGraph_window_bound (B : HilbertBasis J ℂ OneBoson) (D α : ℝ)
    (ha : 1 ≤ α) (u : (jointMomentumNumber B).domain) (hn : ‖u.val‖ = 1)
    (he : (zeroMomentumPhysicalForm B α ha u u).re ≤ D) :
    ‖fiberPhysicalGraphLift B α ha u‖ ^ 2 ≤ physicalFiberGraphWindowConstant B D := by
  let U := fiberPhysicalGraphLift B α ha u
  have hlo := (weightedFiberHamiltonianForm_shift_bounds unitConfigurationWeight
    unitConfigurationWeight_measurable (r := 1) (by norm_num) unitConfigurationWeight_bound
    unitConfigurationWeight_permutation B unitConfigurationWeight_covariance α ha
    (-dilationAmplitude (2 * Real.pi)) U).1
  have hq : weightedFiberHamiltonianForm unitConfigurationWeight
      unitConfigurationWeight_measurable (r := 1) (by norm_num) unitConfigurationWeight_bound
      unitConfigurationWeight_permutation B unitConfigurationWeight_covariance α ha
      (-dilationAmplitude (2 * Real.pi)) U U = zeroMomentumPhysicalForm B α ha u u := rfl
  rw [hq, fiberPhysicalGraphLift_ambient, hn] at hlo
  unfold physicalFiberGraphWindowConstant
  change ‖U‖ ^ 2 ≤ _
  nlinarith only [hlo, he, le_abs_self D]

end Spatial.Analysis

end
end
