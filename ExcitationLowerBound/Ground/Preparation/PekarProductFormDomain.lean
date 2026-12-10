import StrongCoupling.Spatial.Coordinates.Fourier
import ExcitationLowerBound.Center.Measure.BochnerDiagonalGraphs
import ExcitationLowerBound.Coherent.Measure.PekarResidualWeakGraph
import ExcitationLowerBound.Electron.Localization.ElectronLocalizationCutoffInteractionIntegral
import ExcitationLowerBound.Electron.Localization.PhysicalFullSpaceLocalization
import ExcitationLowerBound.Ground.Preparation.PhysicalAlphaGraphNorms
import ExcitationLowerBound.Tube.Partition.RealConfigurationKernel
import StrongCoupling.Analysis.Sobolev.Embedding
import StrongCoupling.Analysis.Sobolev.FirstOrderFourier
import StrongCoupling.Analysis.Sobolev.FourierCoordinates
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Analysis.Sobolev.WeightedNorm
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Analysis.WeakDerivatives
import StrongCoupling.Spatial.Energy.ConfigurationWeightedFieldDomainsClosure
import StrongCoupling.Spatial.Fock.HilbertValuedBounds
import StrongCoupling.Spatial.Fock.SmoothProductCore

/-!
# Pekar Product Form Domain
-/

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

def physicalConfigurationIMSConstant : ℝ :=
  2*weightedPhysicalFieldConstant (dilationAmplitude (2*Real.pi))

theorem physicalConfigurationIMSConstant_pos : 0 < physicalConfigurationIMSConstant :=
  mul_pos (by norm_num) (weightedPhysicalFieldConstant_pos _)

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
local notation "q" => fullSpacePhysicalForm α hα

include hκ hinc in
theorem physicalPointwiseConfigurationIMS_error :
    |(q (show freeFormOperator.domain from v) (show freeFormOperator.domain from v)).re+
      (q (show freeFormOperator.domain from w) (show freeFormOperator.domain from w)).re-
      (q (show freeFormOperator.domain from u) (show freeFormOperator.domain from u)).re| ≤
      physicalConfigurationIMSConstant*κ*
        (‖freeMomentumModulus ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖^2+
          α⁻¹^2*‖physicalNumberPower (1/2) (uniformRootInput u)‖^2+‖u.val‖^2) := by
  have h := configurationPartition_full_physical_error a b ha hb hpart hpa hpb κ hκ hinc α hα u
  rw [alphaFullFormGraphMap_norm_physical α hα u] at h
  exact h
end
end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem jointConfigurationKernel_zero_iff_coordinate (u : ElectronPhononSpace) (n : ℕ) :
    jointConfigurationKernel u n=0 ↔ bochnerCoordinate volume Sector n u=0 := by
  have hn := jointConfigurationKernel_norm u n
  rw [bochnerUnitary_symm_coordinate volume Sector u n] at hn
  constructor
  · intro h
    apply norm_eq_zero.mp
    rw [←hn,h,norm_zero]
  · intro h
    apply norm_eq_zero.mp
    rw [hn,h,norm_zero]

variable (a : ∀ n, Coordinates n → ℝ) (ha : ∀ n, Measurable (a n))
  (hb : ∀ n Y, |a n Y| ≤ 1)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)

theorem realConfigurationMultiplier_coordinate_zero (u : ElectronPhononSpace) (n : ℕ)
    (hz : ∀ᵐ Y ∂sectorMeasure n, a n Y=0) :
    bochnerCoordinate volume Sector n (amplify volume (realConfigurationMultiplier a ha hb hp) u)=0 := by
  apply (jointConfigurationKernel_zero_iff_coordinate _ n).mp
  apply Lp.ext
  filter_upwards [jointConfigurationKernel_realConfiguration a ha hb hp u n,hz,
    (Lp.coeFn_zero ElectronL2 2 (sectorMeasure n))] with Y hY haY hzero
  simpa only [haY,Complex.ofReal_zero,zero_smul,hzero,Pi.zero_apply] using hY

theorem realConfigurationMultiplier_preserves_coordinate_zero (u : ElectronPhononSpace) (n : ℕ)
    (hz : bochnerCoordinate volume Sector n u=0) :
    bochnerCoordinate volume Sector n (amplify volume (realConfigurationMultiplier a ha hb hp) u)=0 := by
  have hk := jointConfigurationKernel_realConfiguration a ha hb hp u n
  rw [(jointConfigurationKernel_zero_iff_coordinate u n).mpr hz] at hk
  apply (jointConfigurationKernel_zero_iff_coordinate _ n).mp
  apply Lp.ext
  filter_upwards [hk,(Lp.coeFn_zero ElectronL2 2 (sectorMeasure n))] with Y hY hzero
  simpa only [hzero,Pi.zero_apply,smul_zero] using hY

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

def numberPartitionInnerFormInput (C₀ α : ℝ) (u : FreeFormDomain) : FreeFormDomain :=
  realConfigurationFormInput (fun n _ => numberPartitionInner C₀ α n) (fun _ => measurable_const)
    (fun n _ => (configuration_partition_component_bound _ _ (numberPartition_identity C₀ α n)).1)
    (fun _ _ _ => rfl) u

def numberPartitionOuterFormInput (C₀ α : ℝ) (u : FreeFormDomain) : FreeFormDomain :=
  realConfigurationFormInput (fun n _ => numberPartitionOuter C₀ α n) (fun _ => measurable_const)
    (fun n _ => (configuration_partition_component_bound _ _ (numberPartition_identity C₀ α n)).2)
    (fun _ _ _ => rfl) u

theorem numberPartitionFormInputs_norm (C₀ α : ℝ) (u : FreeFormDomain) :
    ‖(numberPartitionInnerFormInput C₀ α u).val‖^2+
      ‖(numberPartitionOuterFormInput C₀ α u).val‖^2=‖u.val‖^2 :=
  (configurationPartition_full_free_norms
    (fun n _ => numberPartitionInner C₀ α n) (fun n _ => numberPartitionOuter C₀ α n)
    (fun _ => measurable_const) (fun _ => measurable_const)
    (fun n _ => numberPartition_identity C₀ α n) (fun _ _ _ => rfl) (fun _ _ _ => rfl) u).1

theorem numberPartitionInnerFormInput_window (C₀ α : ℝ) (hC₀ : 0 < C₀) (hα : 0 < α)
    (u : FreeFormDomain) (n : ℕ) (hn : 2*C₀*α^2 < (n:ℝ)) :
    bochnerCoordinate volume Sector n (numberPartitionInnerFormInput C₀ α u).val=0 := by
  apply realConfigurationMultiplier_coordinate_zero
  exact ae_of_all _ (fun _ => numberPartitionInner_above C₀ α hC₀ hα n hn.le)

theorem numberPartitionOuterFormInput_exterior (C₀ α : ℝ) (hC₀ : 0 < C₀) (hα : 0 < α)
    (u : FreeFormDomain) (n : ℕ) (hn : (n:ℝ) < C₀*α^2) :
    bochnerCoordinate volume Sector n (numberPartitionOuterFormInput C₀ α u).val=0 := by
  apply realConfigurationMultiplier_coordinate_zero
  exact ae_of_all _ (fun _ => numberPartitionOuter_below C₀ α hC₀ hα n hn.le)

theorem numberPartitionFormInputs_error (C₀ α : ℝ) (hC₀ : 0 < C₀) (hα : 1 ≤ α)
    (u : FreeFormDomain) :
    let v := numberPartitionInnerFormInput C₀ α u
    let w := numberPartitionOuterFormInput C₀ α u
    |(fullSpacePhysicalForm α hα (show freeFormOperator.domain from v) (show freeFormOperator.domain from v)).re+
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from w) (show freeFormOperator.domain from w)).re-
      (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u) (show freeFormOperator.domain from u)).re| ≤
      physicalConfigurationIMSConstant*(Real.pi^2*C₀⁻¹^2*α⁻¹^4)*
        (‖freeMomentumModulus ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖^2+
          α⁻¹^2*‖physicalNumberPower (1/2) (uniformRootInput u)‖^2+‖u.val‖^2) := by
  have hαpos : 0 < α := by linarith only [hα]
  exact physicalPointwiseConfigurationIMS_error
    (fun n _ => numberPartitionInner C₀ α n) (fun n _ => numberPartitionOuter C₀ α n)
    (fun _ => measurable_const) (fun _ => measurable_const)
    (fun n _ => numberPartition_identity C₀ α n) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (Real.pi^2*C₀⁻¹^2*α⁻¹^4) (by positivity)
    (fun n => ae_of_all _ (fun _ => numberPartition_increment C₀ α hC₀ hαpos n)) α hα u

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons

theorem scalarNumberHalf_norm_sq_ge_exterior (B : ℝ)
    (w : (scalarDiagonal ElectronSector (numberPowerCoefficient (1/2))).domain)
    (hs : ∀ n : ℕ, (n:ℝ) < B → w.val n=0) :
    B*‖w.val‖^2 ≤ ‖scalarDiagonal ElectronSector (numberPowerCoefficient (1/2)) w‖^2 := by
  have hsumm : Summable (fun n => (numberPowerCoefficient (1/2) n)^2*‖w.val n‖^2) :=
    (scalarDiagonal_domain_iff ElectronSector (numberPowerCoefficient (1/2)) w.val).mp w.property
  have hw : Summable (fun n => ‖w.val n‖^2) := (memℓp_two_iff_sq _).mp (lp.memℓp w.val)
  have hp (n : ℕ) : B*‖w.val n‖^2 ≤ (numberPowerCoefficient (1/2) n)^2*‖w.val n‖^2 := by
    rw [rootNumberCoefficient,Real.sq_sqrt (Nat.cast_nonneg n)]
    by_cases hn : B ≤ (n:ℝ)
    · exact mul_le_mul_of_nonneg_right hn (sq_nonneg _)
    · rw [hs n (lt_of_not_ge hn),norm_zero]
      ring_nf
      exact le_refl _
  calc
    B*‖w.val‖^2 = ∑' n, B*‖w.val n‖^2 := by rw [tsum_mul_left,←lp_norm_sq]
    _ ≤ ∑' n, (numberPowerCoefficient (1/2) n)^2*‖w.val n‖^2 := (hw.mul_left B).tsum_le_tsum hp hsumm
    _ = _ := (scalarDiagonal_norm_sq _ _ _).symm

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem physicalNumberHalf_norm_sq_ge_of_exterior
    (B : ℝ) (u : (physicalNumberPower (1/2 : ℝ)).domain)
    (hs : ∀ n : ℕ, (n : ℝ) < B → bochnerCoordinate volume Sector n u.val=0) :
    B*‖u.val‖^2 ≤ ‖physicalNumberPower (1/2) u‖^2 := by
  let z : (scalarDiagonal ElectronSector (numberPowerCoefficient (1/2))).domain :=
    bochnerDiagonalInput volume Sector (numberPowerCoefficient (1/2)) u
  have h := scalarNumberHalf_norm_sq_ge_exterior B z (fun n hn =>
    (bochnerUnitary_symm_coordinate volume Sector u.val n).trans (hs n hn))
  have hz := bochnerDiagonal_norm_eq (numberPowerCoefficient (1/2)) u z rfl
  have hm : ‖z.val‖=‖u.val‖ := electronBosonUnitary.symm.norm_map u.val
  rw [hm,←hz] at h
  exact h

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis

theorem sobolevRadialFourier_norm_sq (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (p : Spatial.EuclideanSpace3) :
    ‖(‖p‖:ℂ)*physicalFourierUnitary (ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p‖^2=
      ∑ j : Fin 3, ‖(StrongCoupling.Analysis.Sobolev.coordinateMonomial (StrongCoupling.Analysis.Sobolev.firstIndex j) p:ℂ)*
        physicalFourierUnitary (ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p‖^2 := by
  simp only [StrongCoupling.Analysis.Sobolev.coordinateMonomial_firstIndex,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  rw [←Finset.sum_mul,EuclideanSpace.real_norm_sq_eq]

theorem memLp_sobolevRadialFourier (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) :
    MemLp (fun p : Spatial.EuclideanSpace3 => (‖p‖:ℂ)*physicalFourierUnitary (ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p) 2 volume := by
  have hMeas : AEStronglyMeasurable
      (fun p : Spatial.EuclideanSpace3 => (‖p‖:ℂ)*physicalFourierUnitary (ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p) volume :=
    (Complex.continuous_ofReal.comp continuous_norm).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
  have hSum := integrable_finsetSum Finset.univ
    (fun (j : Fin 3) _ => StrongCoupling.Analysis.Sobolev.integrable_sq_coordinateMoment ψ (StrongCoupling.Analysis.Sobolev.firstIndex j))
  have hFourier : physicalFourierUnitary (H := ℂ) = MathPhys.L2.physicalFourier (EuclideanSpace ℝ (Fin 3)) ℂ := Spatial.Coordinates.physicalFourier_eq
  simp only [← hFourier] at hSum
  have hSq : Integrable (fun p : Spatial.EuclideanSpace3 =>
      ‖(‖p‖:ℂ)*physicalFourierUnitary (ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p‖^2) volume :=
    hSum.congr (ae_of_all _ (fun p => (sobolevRadialFourier_norm_sq ψ p).symm))
  exact (memLp_two_iff_integrable_sq_norm hMeas).mpr hSq

def sobolevRadialFourierClass (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) : Spatial.OnePhonon :=
  (memLp_sobolevRadialFourier ψ).toLp
    (fun p : Spatial.EuclideanSpace3 => (‖p‖:ℂ)*physicalFourierUnitary (ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p)

theorem sobolevRadialFourierClass_ae (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) :
    sobolevRadialFourierClass ψ =ᵐ[volume]
      (fun p : Spatial.EuclideanSpace3 => (‖p‖:ℂ)*physicalFourierUnitary (ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p) :=
  (memLp_sobolevRadialFourier ψ).coeFn_toLp

theorem sobolevRadialFourierClass_norm_sq (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) :
    ‖sobolevRadialFourierClass ψ‖^2=StrongCoupling.Analysis.Sobolev.gradientNorm ψ^2 := by
  rw [l2_norm_sq (𝕜 := ℂ)]
  have hFourier : physicalFourierUnitary (H := ℂ) = MathPhys.L2.physicalFourier (EuclideanSpace ℝ (Fin 3)) ℂ := Spatial.Coordinates.physicalFourier_eq
  calc
    _ = ∫ p : Spatial.EuclideanSpace3,
        ‖(‖p‖:ℂ)*physicalFourierUnitary (ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p‖^2 := by
      apply integral_congr_ae
      filter_upwards [sobolevRadialFourierClass_ae ψ] with p hp
      rw [hp]
    _ = ∫ p : Spatial.EuclideanSpace3, ∑ j : Fin 3,
        ‖(StrongCoupling.Analysis.Sobolev.coordinateMonomial (StrongCoupling.Analysis.Sobolev.firstIndex j) p:ℂ)*physicalFourierUnitary (ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p‖^2 :=
      integral_congr_ae (ae_of_all _ (sobolevRadialFourier_norm_sq ψ))
    _ = ∑ j : Fin 3, ∫ p : Spatial.EuclideanSpace3,
        ‖(StrongCoupling.Analysis.Sobolev.coordinateMonomial (StrongCoupling.Analysis.Sobolev.firstIndex j) p:ℂ)*physicalFourierUnitary (ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) p‖^2 :=
      by simp only [hFourier]; exact integral_finsetSum Finset.univ (fun j _ => StrongCoupling.Analysis.Sobolev.integrable_sq_coordinateMoment ψ (StrongCoupling.Analysis.Sobolev.firstIndex j))
    _ = ∑ j : Fin 3, ‖ψ.val (StrongCoupling.Analysis.Sobolev.firstIndex j)‖^2 :=
      by simp only [hFourier]; exact Finset.sum_congr rfl (fun j _ => StrongCoupling.Analysis.Sobolev.integral_sq_coordinateMoment ψ (StrongCoupling.Analysis.Sobolev.firstIndex j))
    _ = StrongCoupling.Analysis.Sobolev.gradientNorm ψ^2 :=
      (Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).symm

theorem sobolevRadialFourierClass_graph (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) :
    (ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1),physicalFourierUnitary.symm (sobolevRadialFourierClass ψ)) ∈
      (fourierMultiplier (fun p : Spatial.EuclideanSpace3 => ‖p‖)).graph := by
  apply (fourierMultiplier_graph_iff_ae _ _ _).mpr
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (sobolevRadialFourierClass_ae ψ).symm

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

theorem residualElectronBasisLift_norm_sq {R : Type*} [NormedAddCommGroup R]
    [InnerProductSpace ℂ R] [CompleteSpace R] (ξ : R) (γ : Spatial.OnePhonon) :
    ‖residualElectronBasisLift ξ γ‖^2=‖ξ‖^2*‖γ‖^2 := by
  have h := residualElectronBasisLift_inner ξ ξ γ γ
  simp only [inner_self_eq_norm_sq_to_K] at h
  exact_mod_cast h

theorem scalarProduct_fourierMultiplier_graph (ξ : BosonicFockSpace)
    (m : Spatial.EuclideanSpace3 → ℝ) (γ δ : Spatial.OnePhonon)
    (hγ : (γ,δ) ∈ (fourierMultiplier m).graph) :
    (residualElectronBasisLift ξ γ,residualElectronBasisLift ξ δ) ∈ (fourierMultiplier m).graph := by
  let T : ℂ →L[ℂ] BosonicFockSpace := (1 : ℂ →L[ℂ] ℂ).smulRight ξ
  change (T.compLp γ,T.compLp δ) ∈ (fourierMultiplier m).graph
  apply (fourierMultiplier_graph_iff_ae _ _ _).mpr
  have h := (fourierMultiplier_graph_iff_ae m γ δ).mp hγ
  rw [smoothProduct_fourier_postcomp,smoothProduct_fourier_postcomp]
  filter_upwards [h,T.coeFn_compLp (physicalFourierUnitary γ),
    T.coeFn_compLp (physicalFourierUnitary δ)] with p hp hγ hδ
  rw [hγ,hδ,←hp,map_smul]

theorem pekarProduct_momentum_graph (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (ξ : BosonicFockSpace) :
    (residualElectronBasisLift ξ (ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)),
      residualElectronBasisLift ξ (physicalFourierUnitary.symm (sobolevRadialFourierClass ψ))) ∈ freeMomentumModulus.graph := by
  have h := scalarProduct_fourierMultiplier_graph ξ (fun p => ‖p‖) _ _ (sobolevRadialFourierClass_graph ψ)
  have he := congrArg (fun A : ElectronPhononSpace →ₗ.[ℂ] ElectronPhononSpace => A.graph)
    freeMomentumModulus_eq_absoluteMomentumPower
  rw [he]
  change (residualElectronBasisLift ξ (ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)),
    residualElectronBasisLift ξ (physicalFourierUnitary.symm (sobolevRadialFourierClass ψ))) ∈
    (fourierMultiplier (fun p : Spatial.EuclideanSpace3 => ‖p‖^(1:ℝ))).graph
  simpa only [Real.rpow_one] using h

theorem pekarProduct_number_graph (γ : Spatial.OnePhonon) (t : PhononNumberFormGraph) :
    (residualElectronBasisLift (numberDomainEmbedding (1/2) (by norm_num) t) γ,
      residualElectronBasisLift (numberHalfMap t) γ) ∈ (physicalNumberPower (1/2)).graph := by
  have ht : (numberDomainEmbedding (1/2) (by norm_num) t,numberHalfMap t) ∈ (numberPower Sector (1/2)).graph :=
    (numberPower Sector (1/2)).mem_graph (numberHalfWeightedInput t)
  apply (bochnerDiagonal_graph_iff_ae volume Sector (numberPowerCoefficient (1/2)) _ _).mpr
  filter_upwards [residualElectronBasisLift_ae (numberDomainEmbedding (1/2) (by norm_num) t) γ,
    residualElectronBasisLift_ae (numberHalfMap t) γ] with x hx hy
  rw [hx,hy]
  exact (numberPower Sector (1/2)).graph.smul_mem (γ x) ht

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

def pekarProductFormInput (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (t : PhononNumberFormGraph) : FreeFormDomain :=
  ⟨residualElectronBasisLift (numberDomainEmbedding (1/2) (by norm_num) t) (ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)),by
    change _ ∈ freeFormOperator.domain
    rw [freeForm_domain_intersection]
    exact ⟨freeMomentumModulus.mem_domain_of_mem_graph (pekarProduct_momentum_graph ψ _),
      (physicalNumberPower (1/2)).mem_domain_of_mem_graph (pekarProduct_number_graph _ t)⟩⟩

theorem pekarProductFormInput_val (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (t : PhononNumberFormGraph) :
    (pekarProductFormInput ψ t).val=
      residualElectronBasisLift (numberDomainEmbedding (1/2) (by norm_num) t) (ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) := rfl

theorem pekarProductFormInput_momentum (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (t : PhononNumberFormGraph) :
    freeMomentumModulus ⟨(pekarProductFormInput ψ t).val,
      freeForm_momentum_mem (show freeFormOperator.domain from pekarProductFormInput ψ t)⟩=
      residualElectronBasisLift (numberDomainEmbedding (1/2) (by norm_num) t)
        (physicalFourierUnitary.symm (sobolevRadialFourierClass ψ)) := by
  exact freeMomentumModulus.mem_graph_snd_inj (freeMomentumModulus.mem_graph _)
    (pekarProduct_momentum_graph ψ (numberDomainEmbedding (1/2) (by norm_num) t)) rfl

theorem pekarProductFormInput_number (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (t : PhononNumberFormGraph) :
    physicalNumberPower (1/2) (uniformRootInput (pekarProductFormInput ψ t))=
      residualElectronBasisLift (numberHalfMap t) (ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) := by
  exact (physicalNumberPower (1/2)).mem_graph_snd_inj ((physicalNumberPower (1/2)).mem_graph _)
    (pekarProduct_number_graph (ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) t) rfl

theorem pekarProductFormInput_norm_sq (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (t : PhononNumberFormGraph) :
    ‖(pekarProductFormInput ψ t).val‖^2=
      ‖numberDomainEmbedding (1/2) (by norm_num) t‖^2*‖ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 :=
  residualElectronBasisLift_norm_sq _ _

theorem pekarProductFormInput_momentum_norm_sq (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (t : PhononNumberFormGraph) :
    ‖freeMomentumModulus ⟨(pekarProductFormInput ψ t).val,
      freeForm_momentum_mem (show freeFormOperator.domain from pekarProductFormInput ψ t)⟩‖^2=
      ‖numberDomainEmbedding (1/2) (by norm_num) t‖^2*StrongCoupling.Analysis.Sobolev.gradientNorm ψ^2 := by
  rw [pekarProductFormInput_momentum,residualElectronBasisLift_norm_sq,
    (physicalFourierUnitary (H := ℂ)).symm.norm_map,sobolevRadialFourierClass_norm_sq]

theorem pekarProductFormInput_number_norm_sq (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (t : PhononNumberFormGraph) :
    ‖physicalNumberPower (1/2) (uniformRootInput (pekarProductFormInput ψ t))‖^2=
      ‖numberHalfMap t‖^2*‖ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 := by
  rw [pekarProductFormInput_number,residualElectronBasisLift_norm_sq]

theorem pekarProductFormInput_graph_norm_sq (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (t : PhononNumberFormGraph) :
    ‖pekarProductFormInput ψ t‖^2=
      ‖numberDomainEmbedding (1/2) (by norm_num) t‖^2*
        (‖ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2+StrongCoupling.Analysis.Sobolev.gradientNorm ψ^2)+
      ‖numberHalfMap t‖^2*‖ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 := by
  have h := freeForm_norm_identity (pekarProductFormInput ψ t)
  dsimp only at h
  rw [←uniformRootInput_action (pekarProductFormInput ψ t),pekarProductFormInput_norm_sq,
    pekarProductFormInput_momentum_norm_sq,pekarProductFormInput_number_norm_sq] at h
  linear_combination h

end Spatial.Analysis

end
end
