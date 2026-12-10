import ExcitationLowerBound.Coherent.Measure.PekarPhysicalResidualDensityField
import ExcitationLowerBound.Coherent.Ordering.ConstantWeylNumberEnergy
import ExcitationLowerBound.Electron.Localization.FullSpaceFourierDomains
import ExcitationLowerBound.Ground.Preparation.PekarProductFormDomain
import ExcitationLowerBound.Ground.Preparation.PhysicalAlphaGraphNorms
import StrongCoupling.Analysis.Sobolev.Embedding
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Analysis.WeakDerivatives
import StrongCoupling.Spatial.Energy.BoundedFormEvaluation
import StrongCoupling.Spatial.Energy.WeightedFullSpaceFormGraph
import StrongCoupling.Spatial.Fock.WeylGraphContinuity
import StrongCoupling.Spatial.Interaction.Model.Coefficient

/-!
# Pekar Band Approximation
-/

section

noncomputable section
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- The original scalar vacuum in the existing complete number-form graph. -/
def pekarVacuumNumberInput : PhononNumberFormGraph :=
  ⟨vacuum,scalarDiagonal_single_mem Sector (fun n => ((n:ℝ)+1)^(1/2:ℝ)) 0 (1:ℂ)⟩

theorem pekarVacuumNumberInput_embedding :
    numberDomainEmbedding (1/2) (by norm_num) pekarVacuumNumberInput=vacuum := by
  rw [numberDomainEmbedding_apply]
  rfl

theorem pekarVacuumNumberInput_half : numberHalfMap pekarVacuumNumberInput=0 := by
  change numberPower Sector (1/2) (numberHalfWeightedInput pekarVacuumNumberInput)=0
  apply lp.ext
  funext n
  rw [numberPower_apply Sector (1/2) (by norm_num)]
  change (((n:ℝ)^(1/2:ℝ):ℝ):ℂ) • numberDomainEmbedding (1/2) (by norm_num) pekarVacuumNumberInput n=0
  rw [pekarVacuumNumberInput_embedding]
  cases n with
  | zero => simp only [Nat.cast_zero,Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0),Complex.ofReal_zero,zero_smul]
  | succ n => rw [vacuum_succ,smul_zero]

theorem pekarVacuumNumberInput_annihilation (h : OneBoson) :
    ordinaryAnnihilationHalfMap h pekarVacuumNumberInput=0 := by
  have hOwn := (ordinaryAnnihilation h).mem_graph
    (ordinaryAnnihilationRootInput h (numberHalfWeightedInput pekarVacuumNumberInput))
  change (numberDomainEmbedding (1/2) (by norm_num) pekarVacuumNumberInput,
    ordinaryAnnihilationHalfMap h pekarVacuumNumberInput) ∈ (ordinaryAnnihilation h).graph at hOwn
  rw [pekarVacuumNumberInput_embedding] at hOwn
  have hVac : (vacuum,0) ∈ (ordinaryAnnihilation h).graph :=
    annihilation_vacuum_graph (sectorAnnihilation ordinarySectorKernel (ordinaryKernel h)) (1:ℂ)
  exact (ordinaryAnnihilation h).mem_graph_snd_inj hOwn hVac rfl

/-- Actual W(f)Omega on the original Nhalf graph. -/
def pekarCoherentNumberInput (f : OneBoson) : PhononNumberFormGraph :=
  weylWeightedMap (1/2) (by norm_num) (by norm_num) f pekarVacuumNumberInput

theorem pekarCoherentNumberInput_embedding (f : OneBoson) :
    numberDomainEmbedding (1/2) (by norm_num) (pekarCoherentNumberInput f)=weylUnitary f vacuum := by
  have h := weylWeightedInput_embedding (1/2) (by norm_num) (by norm_num) f pekarVacuumNumberInput
  rw [pekarVacuumNumberInput_embedding] at h
  exact h

theorem pekarCoherentNumberInput_norm (f : OneBoson) :
    ‖numberDomainEmbedding (1/2) (by norm_num) (pekarCoherentNumberInput f)‖=1 := by
  rw [pekarCoherentNumberInput_embedding,(weylUnitary f).norm_map,vacuum_norm]

theorem pekarCoherentNumberInput_half_energy (f : OneBoson) :
    ‖numberHalfMap (pekarCoherentNumberInput f)‖^2=‖f‖^2 := by
  have h := weylWeightedMap_numberHalf_energy f pekarVacuumNumberInput
  simpa only [pekarCoherentNumberInput,pekarVacuumNumberInput_half,pekarVacuumNumberInput_annihilation,
    pekarVacuumNumberInput_embedding,vacuum_norm,norm_zero,inner_zero_right,Complex.zero_re,
    zero_pow (by decide : (2:ℕ) ≠ 0),one_pow,mul_one,mul_zero,add_zero,zero_add] using h

theorem pekarCoherentNumberInput_annihilation (f h : OneBoson) :
    ordinaryAnnihilationHalfMap h (pekarCoherentNumberInput f)=
      ⟪h,f⟫_ℂ • numberDomainEmbedding (1/2) (by norm_num) (pekarCoherentNumberInput f) := by
  have he := weylWeightedMap_annihilation_intertwine f h pekarVacuumNumberInput
  rw [pekarVacuumNumberInput_annihilation,pekarVacuumNumberInput_embedding,zero_add,map_smul] at he
  exact he.trans (congrArg (fun z : BosonicFockSpace => ⟪h,f⟫_ℂ • z) (pekarCoherentNumberInput_embedding f).symm)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

def pekarCoherentProductFormInput (α : ℝ) (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (η : OneBoson) : FreeFormDomain :=
  pekarProductFormInput ψ (pekarCoherentNumberInput ((α:ℂ) • η))

theorem pekarCoherentProductFormInput_ae (α : ℝ) (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (η : OneBoson) :
    (pekarCoherentProductFormInput α ψ η).val =ᵐ[volume]
      (fun x => ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x • weylUnitary ((α:ℂ) • η) vacuum) := by
  have h := residualElectronBasisLift_ae
    (numberDomainEmbedding (1/2) (by norm_num) (pekarCoherentNumberInput ((α:ℂ) • η)))
    (ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
  filter_upwards [h] with x hx
  change residualElectronBasisLift
    (numberDomainEmbedding (1/2) (by norm_num) (pekarCoherentNumberInput ((α:ℂ) • η)))
    (ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) x = _
  rw [hx,pekarCoherentNumberInput_embedding]

theorem pekarCoherentProductFormInput_norm_sq (α : ℝ) (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (η : OneBoson) :
    ‖(pekarCoherentProductFormInput α ψ η).val‖^2=‖ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 := by
  change ‖(pekarProductFormInput ψ (pekarCoherentNumberInput ((α:ℂ) • η))).val‖^2=_
  rw [pekarProductFormInput_norm_sq,pekarCoherentNumberInput_norm,one_pow,one_mul]

theorem pekarCoherentProductFormInput_momentum_norm_sq (α : ℝ) (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (η : OneBoson) :
    ‖freeMomentumModulus ⟨(pekarCoherentProductFormInput α ψ η).val,
      freeForm_momentum_mem (show freeFormOperator.domain from pekarCoherentProductFormInput α ψ η)⟩‖^2=
      StrongCoupling.Analysis.Sobolev.gradientNorm ψ^2 := by
  change ‖freeMomentumModulus ⟨(pekarProductFormInput ψ (pekarCoherentNumberInput ((α:ℂ) • η))).val,
    freeForm_momentum_mem (show freeFormOperator.domain from pekarProductFormInput ψ (pekarCoherentNumberInput ((α:ℂ) • η)))⟩‖^2=_
  rw [pekarProductFormInput_momentum_norm_sq,pekarCoherentNumberInput_norm,one_pow,one_mul]

theorem pekarCoherentProductFormInput_number_norm_sq (α : ℝ) (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (η : OneBoson) :
    ‖physicalNumberPower (1/2) (uniformRootInput (pekarCoherentProductFormInput α ψ η))‖^2=
      α^2*‖η‖^2*‖ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 := by
  change ‖physicalNumberPower (1/2) (uniformRootInput (pekarProductFormInput ψ (pekarCoherentNumberInput ((α:ℂ) • η))))‖^2=_
  rw [pekarProductFormInput_number_norm_sq,pekarCoherentNumberInput_half_energy,norm_smul,
    Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

theorem pekarCoherentProductFormInput_free_energy (α : ℝ) (hα : α ≠ 0) (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (η : OneBoson) :
    ‖freeMomentumModulus ⟨(pekarCoherentProductFormInput α ψ η).val,
      freeForm_momentum_mem (show freeFormOperator.domain from pekarCoherentProductFormInput α ψ η)⟩‖^2+
      α⁻¹^2*‖physicalNumberPower (1/2) (uniformRootInput (pekarCoherentProductFormInput α ψ η))‖^2=
      StrongCoupling.Analysis.Sobolev.gradientNorm ψ^2+‖η‖^2*‖ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2 := by
  rw [pekarCoherentProductFormInput_momentum_norm_sq,pekarCoherentProductFormInput_number_norm_sq]
  have hc : α⁻¹^2*α^2=1 := by rw [inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 hα)]
  calc
    _ = StrongCoupling.Analysis.Sobolev.gradientNorm ψ^2+(α⁻¹^2*α^2)*(‖η‖^2*‖ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2) := by ring
    _ = _ := by rw [hc,one_mul]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

theorem pekarProductFormInput_numberMap (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (t : PhononNumberFormGraph) :
    freeFormNumberMap (pekarProductFormInput ψ t)=
      numberGraphProductInput (ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) t := by
  apply Subtype.ext
  rw [freeFormNumberMap_ambient,freeFormDomainInclusion_apply]
  apply Lp.ext
  filter_upwards [residualElectronBasisLift_ae
    (numberDomainEmbedding (1/2) (by norm_num) t) (ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)),
    numberGraphProductInput_ambient_ae (ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) t] with x hx hy
  exact hx.trans hy.symm

theorem pekarProductFormInput_field_pairing (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1)
    (s t : PhononNumberFormGraph) (g : OneBoson) :
    weightedFullAnnihilationForm unitConfigurationWeight unitConfigurationWeight_measurable
      (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation g
      (pekarProductFormInput ψ s) (pekarProductFormInput ψ t)=
      ∫ x, (star (ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x)*ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x)*
        ⟪numberDomainEmbedding (1/2) (by norm_num) s,
          ordinaryAnnihilationHalfMap (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) t⟫_ℂ := by
  rw [weightedFullAnnihilationForm_apply,pekarProductFormInput_numberMap,
    ←freeFormNumberMap_ambient,pekarProductFormInput_numberMap,
    configurationWeightedTranslatedAnnihilation_product_pairing]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [unitConfigurationAnnihilationHalfMap_apply]
  rfl

theorem pekarCoherentProductFormInput_field_pairing (α : ℝ) (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1)
    (η g : OneBoson) :
    weightedFullAnnihilationForm unitConfigurationWeight unitConfigurationWeight_measurable
      (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation g
      (pekarCoherentProductFormInput α ψ η) (pekarCoherentProductFormInput α ψ η)=
      ∫ x, (star (ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x)*ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x)*
        ((α:ℂ)*⟪StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g,η⟫_ℂ) := by
  rw [pekarCoherentProductFormInput,pekarProductFormInput_field_pairing]
  apply integral_congr_ae
  filter_upwards [] with x
  simp only [pekarCoherentNumberInput_annihilation,inner_smul_right,inner_self_eq_norm_sq_to_K,
    pekarCoherentNumberInput_norm,map_one,one_pow,mul_one]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

theorem pekarCutoffSmearing_fourier (c Λ : ℝ) (hΛ : 0 < Λ) (x : Spatial.EuclideanSpace3) :
    physicalFourierUnitary (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (physicalInverseNormCutoffSmearing c Λ hΛ))=
      (c:ℂ) • momentumCubeCutoffPacket Λ hΛ x := by
  rw [physicalFourier_lpTranslation_phaseAt,physicalInverseNormCutoffSmearing,
    LinearIsometryEquiv.apply_symm_apply,cutoffFormFactorL2_eq_real_smul_model]
  apply Lp.ext
  filter_upwards [phaseAt_ae ((c:ℂ) • SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ) x,
    Lp.coeFn_smul (c:ℂ) (SpatialInteraction.Model.cutoffL2 1 Λ (by norm_num) hΛ),
    Lp.coeFn_smul (c:ℂ) (momentumCubeCutoffPacket Λ hΛ x),
    momentumCubeCutoffPacket_ae Λ hΛ x,
    SpatialInteraction.Model.cutoffL2_ae 1 Λ (by norm_num) hΛ] with k hp hs ht hk hc
  rw [hp,ht,Pi.smul_apply,hk,hs,Pi.smul_apply,hc]
  change physicalPhase k x*((c:ℂ)*(SpatialInteraction.Model.cutoff 1 Λ k:ℂ))=
    (c:ℂ)*(physicalPhase k x*(SpatialInteraction.Model.cutoff 1 Λ k:ℂ))
  ring

theorem pekarCutoffSmearing_inner (Λ : ℝ) (hΛ : 0 < Λ) (x : Spatial.EuclideanSpace3)
    (η : Spatial.OnePhonon) :
    ⟪StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (physicalInverseNormCutoffSmearing (dilationAmplitude (2*Real.pi)) Λ hΛ),η⟫_ℂ=
      cutoffPacketPotential Λ hΛ (physicalFourierUnitary η) x := by
  rw [←(physicalFourierUnitary (H := ℂ)).inner_map_map,pekarCutoffSmearing_fourier,
    inner_smul_left]
  simp only [starRingEnd_apply]
  rfl

theorem pekarDensityField_cutoff_pairing (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (η : Spatial.OnePhonon)
    (Λ : ℝ) (hΛ : 0 < Λ)
    (hη : ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3),
      ((‖k‖⁻¹:ℝ):ℂ)*physicalFourierUnitary η k=
        (SpatialInteraction.Model.cutoff 1 Λ k:ℂ)*physicalFourierUnitary η k) :
    ⟪StrongCoupling.Pekar.optimalField ψ,η⟫_ℂ=
      ∫ x, (StrongCoupling.Pekar.electronDensity ψ x:ℂ)*
        ⟪StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (physicalInverseNormCutoffSmearing (dilationAmplitude (2*Real.pi)) Λ hΛ),η⟫_ℂ := by
  rw [StrongCoupling.Pekar.optimalField_eq_densityValue]
  have h := rieszRealDensity_inner_eq_cutoffPacketPotential (StrongCoupling.Pekar.electronDensity ψ)
    (StrongCoupling.Pekar.memLp_electronDensity_one ψ) (StrongCoupling.Pekar.memLp_electronDensity_three ψ)
    Λ hΛ (physicalFourierUnitary η) hη
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  exact h.trans (integral_congr_ae (Filter.Eventually.of_forall (fun x => by
    dsimp only
    rw [pekarCutoffSmearing_inner])))

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace Topology
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators

theorem pekarCoherentProductFormInput_cutoff_pairing (α : ℝ) (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1)
    (η : Spatial.OnePhonon) (Λ : ℝ) (hΛ : 0 < Λ)
    (hη : ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3),
      ((‖k‖⁻¹:ℝ):ℂ)*physicalFourierUnitary η k=
        (SpatialInteraction.Model.cutoff 1 Λ k:ℂ)*physicalFourierUnitary η k) :
    weightedFullAnnihilationForm unitConfigurationWeight unitConfigurationWeight_measurable
      (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation
      (physicalInverseNormCutoffSmearing (dilationAmplitude (2*Real.pi)) Λ hΛ)
      (pekarCoherentProductFormInput α ψ η) (pekarCoherentProductFormInput α ψ η)=
      (α:ℂ)*⟪StrongCoupling.Pekar.optimalField ψ,η⟫_ℂ := by
  rw [pekarCoherentProductFormInput_field_pairing,pekarDensityField_cutoff_pairing ψ η Λ hΛ hη,
    ←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  have hd : star (ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x)*ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x=
      (StrongCoupling.Pekar.electronDensity ψ x:ℂ) := by
    change (starRingEnd ℂ) (ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x)*
      ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x=Complex.ofReal (‖ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) x‖^2)
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [hd]
  ring

theorem pekarCoherentProductFormInput_band_singular (α : ℝ) (hα : 1 ≤ α)
    (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (η : Spatial.OnePhonon)
    (L : ℝ) (hL : 0 < L)
    (hη : ∀ Λ : ℝ, L ≤ Λ → ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3),
      ((‖k‖⁻¹:ℝ):ℂ)*physicalFourierUnitary η k=
        (SpatialInteraction.Model.cutoff 1 Λ k:ℂ)*physicalFourierUnitary η k) :
    weightedFullAlphaSingularAnnihilationForm unitConfigurationWeight unitConfigurationWeight_measurable
      (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation
      α hα (dilationAmplitude (2*Real.pi))
      (alphaFullFormGraphMap α (by linarith) (pekarCoherentProductFormInput α ψ η))
      (alphaFullFormGraphMap α (by linarith) (pekarCoherentProductFormInput α ψ η))=
      ⟪StrongCoupling.Pekar.optimalField ψ,η⟫_ℂ := by
  have ht := weightedFullAlphaSingularAnnihilationForm_value_tendsto unitConfigurationWeight
    unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
    unitConfigurationWeight_bound unitConfigurationWeight_permutation α hα
    (dilationAmplitude (2*Real.pi)) (pekarCoherentProductFormInput α ψ η)
  have he : ∀ᶠ ℓ : PositiveCutoff in atTop,
      weightedFullAlphaAnnihilationForm unitConfigurationWeight unitConfigurationWeight_measurable
        (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation
        α hα (physicalInverseNormCutoffSmearing (dilationAmplitude (2*Real.pi)) ℓ.val ℓ.property)
        (alphaFullFormGraphMap α (by linarith) (pekarCoherentProductFormInput α ψ η))
        (alphaFullFormGraphMap α (by linarith) (pekarCoherentProductFormInput α ψ η))=
        ⟪StrongCoupling.Pekar.optimalField ψ,η⟫_ℂ := by
    filter_upwards [eventually_ge_atTop (⟨L,hL⟩ : PositiveCutoff)] with ℓ hℓ
    rw [weightedFullAlphaAnnihilationForm_original,
      pekarCoherentProductFormInput_cutoff_pairing α ψ η ℓ.val ℓ.property (hη ℓ.val hℓ),
      ←mul_assoc,←Complex.ofReal_mul,inv_mul_cancel₀ (by linarith : α ≠ 0),Complex.ofReal_one,one_mul]
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm he))

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem residualElectronBasisLift_sub_fock (ξ ζ : BosonicFockSpace) (γ : Spatial.OnePhonon) :
    residualElectronBasisLift (ξ-ζ) γ=residualElectronBasisLift ξ γ-residualElectronBasisLift ζ γ := by
  apply Lp.ext
  filter_upwards [residualElectronBasisLift_ae (ξ-ζ) γ,residualElectronBasisLift_ae ξ γ,
    residualElectronBasisLift_ae ζ γ,Lp.coeFn_sub (residualElectronBasisLift ξ γ) (residualElectronBasisLift ζ γ)] with x h0 h1 h2 hs
  rw [h0,hs,Pi.sub_apply,h1,h2,smul_sub]

theorem pekarProductFormInput_sub (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (t s : PhononNumberFormGraph) :
    pekarProductFormInput ψ (t-s)=pekarProductFormInput ψ t-pekarProductFormInput ψ s := by
  apply Subtype.ext
  change residualElectronBasisLift (numberDomainEmbedding (1/2) (by norm_num) (t-s)) (ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))=_
  rw [map_sub,residualElectronBasisLift_sub_fock]
  rfl

theorem pekarProductFormInput_bound (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (t : PhononNumberFormGraph) :
    ‖pekarProductFormInput ψ t‖ ≤
      Real.sqrt (2*‖ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2+StrongCoupling.Analysis.Sobolev.gradientNorm ψ^2)*‖t‖ := by
  have hC : 0 ≤ 2*‖ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2+StrongCoupling.Analysis.Sobolev.gradientNorm ψ^2 := by positivity
  have hE := pow_le_pow_left₀ (norm_nonneg _) (numberDomainEmbedding_norm (1/2) (by norm_num) t) 2
  have hN := pow_le_pow_left₀ (norm_nonneg _) (numberHalfMap_norm t) 2
  have h1 := mul_le_mul_of_nonneg_right hE
    (add_nonneg (sq_nonneg ‖ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖) (sq_nonneg (StrongCoupling.Analysis.Sobolev.gradientNorm ψ)))
  have h2 := mul_le_mul_of_nonneg_right hN (sq_nonneg ‖ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg t))).mp
  rw [mul_pow,Real.sq_sqrt hC,pekarProductFormInput_graph_norm_sq]
  exact (add_le_add h1 h2).trans_eq (by ring)

theorem pekarProductFormInput_lipschitz (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) :
    LipschitzWith ⟨Real.sqrt (2*‖ψ.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖^2+StrongCoupling.Analysis.Sobolev.gradientNorm ψ^2),Real.sqrt_nonneg _⟩
      (pekarProductFormInput ψ) := by
  apply LipschitzWith.of_dist_le_mul
  intro t s
  rw [dist_eq_norm,dist_eq_norm,←pekarProductFormInput_sub]
  exact pekarProductFormInput_bound ψ (t-s)

theorem continuous_pekarProductFormInput (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) : Continuous (pekarProductFormInput ψ) :=
  (pekarProductFormInput_lipschitz ψ).continuous

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons

theorem continuous_pekarCoherentNumberInput : Continuous pekarCoherentNumberInput :=
  weylWeightedMap_strong_continuous (1/2) (by norm_num) (by norm_num) pekarVacuumNumberInput

theorem continuous_pekarCoherentProductFormInput (α : ℝ) (ψ : StrongCoupling.Analysis.Sobolev.WeakSpace 1) :
    Continuous (pekarCoherentProductFormInput α ψ) := by
  have hm : Continuous (fun η : OneBoson => (α:ℂ) • η) := continuous_id.const_smul (α:ℂ)
  exact (continuous_pekarProductFormInput ψ).comp
    (continuous_pekarCoherentNumberInput.comp hm)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis

theorem weakCutoffL2_eventually_inverseNorm (R : ℝ) (hR : 0 < R) (χ : Spatial.OnePhonon) :
    ∃ L : ℝ, 0 < L ∧ ∀ Λ : ℝ, L ≤ Λ → ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3),
      ((‖k‖⁻¹:ℝ):ℂ)*weakCutoffL2 R χ k=
        (SpatialInteraction.Model.cutoff 1 Λ k:ℂ)*weakCutoffL2 R χ k := by
  have hc : IsCompact (tsupport (weakPlateauScaled R)) := weakPlateauScaled_hasCompactSupport R hR
  obtain ⟨b,hb⟩ := hc.isBounded.subset_ball (0 : Spatial.EuclideanSpace3)
  refine ⟨max 1 b,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro Λ hΛ
  filter_upwards [weakCutoffL2_ae R χ] with k hk
  by_cases hp : weakPlateauScaled R k=0
  · rw [hk,hp,Complex.ofReal_zero,zero_smul,mul_zero,mul_zero]
  · have hmem : k ∈ tsupport (weakPlateauScaled R) := subset_tsupport _ hp
    have hnorm : ‖k‖ ≤ Λ := by
      have hkb := hb hmem
      rw [Metric.mem_ball,dist_zero_right] at hkb
      exact hkb.le.trans ((le_max_right _ _).trans hΛ)
    simp only [SpatialInteraction.Model.cutoff,ite_eq_left hnorm,SpatialInteraction.Model.v,Real.sqrt_one,one_div]

end Spatial.Analysis

end
end
