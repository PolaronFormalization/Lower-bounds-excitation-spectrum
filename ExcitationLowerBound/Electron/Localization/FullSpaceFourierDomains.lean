import ExcitationLowerBound.Electron.Localization.ElectronLocalizationCutoffInteractionIntegral
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Spatial.Analysis.PhaseDerivative
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Energy.BoundedFormEvaluation
import StrongCoupling.Spatial.Fourier.RealMultiplierPhase
import StrongCoupling.Spatial.Fourier.SecondQuantizationNaturality
import StrongCoupling.Spatial.Interaction.GrossTransform.TransformedForm
import StrongCoupling.Spatial.Interaction.GrossTransform.UniformFormBound
import StrongCoupling.Spatial.Interaction.Model.FormFactorBounds

/-!
# Full Space Fourier Domains
-/

section

/-! Exact spatial/Fourier compatibility of the physical finite-cutoff field.
These identities retain the original Fock carrier, number domain and Fourier
amplitude; the unit-amplitude cutoff is explicitly scaled. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Analysis

/-- Spatial translation becomes precisely the existing phase convention. -/
theorem physicalFourier_lpTranslation_phaseAt (x : Spatial.EuclideanSpace3)
    (g : Spatial.Bosons.OneBoson) :
    physicalFourierUnitary (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) = phaseAt (physicalFourierUnitary g) x := by
  change physicalFourierUnitary (translation x g) = _
  rw [physicalFourier_translation]
  apply Lp.ext
  filter_upwards [modulation_ae x (physicalFourierUnitary g),
    phaseAt_ae (physicalFourierUnitary g) x] with k hm hp
  rw [hm,hp]
  change physicalPhase x k * physicalFourierUnitary g k =
    physicalPhase k x * physicalFourierUnitary g k
  rw [physicalPhase_comm x k]

end Spatial.Analysis
namespace Spatial.Bosons
open Spatial.Analysis
variable {J : Type*}
local notation "a" => configurationWeightedAnnihilationHalfMap unitConfigurationWeight
  unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation

/-- The actual unit-weight annihilator intertwines with the existing Fock
Fourier unitary on its whole original number-form domain. -/
theorem unitConfigurationAnnihilation_fourier (b : HilbertBasis J ℂ OneBoson)
    (g : OneBoson) (u : PhononNumberFormGraph) :
    fockPhysicalFourier b (a g u) =
      ordinaryAnnihilation (physicalFourierUnitary g)
        (ordinaryAnnihilationRootInput (physicalFourierUnitary g)
          (numberHalfWeightedInput (secondQuantizationNumberGraph b physicalFourierUnitary u))) := by
  rw [unitConfigurationAnnihilationHalfMap_apply]
  exact secondQuantization_annihilation b physicalFourierUnitary g u

/-- Exact finite-cutoff spatial-to-phase covariance with the actual smearing
coefficient, rather than a silent unit-amplitude replacement. -/
theorem unitConfigurationCutoffAnnihilation_fourier (b : HilbertBasis J ℂ OneBoson)
    (c L : ℝ) (hL : 0 < L) (x : Spatial.EuclideanSpace3) (u : PhononNumberFormGraph) :
    fockPhysicalFourier b (a (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (physicalInverseNormCutoffSmearing c L hL)) u) =
      ordinaryAnnihilation (phaseAt (SpatialInteraction.cutoffFormFactorL2 c L hL) x)
        (ordinaryAnnihilationRootInput (phaseAt (SpatialInteraction.cutoffFormFactorL2 c L hL) x)
          (numberHalfWeightedInput (secondQuantizationNumberGraph b physicalFourierUnitary u))) := by
  have hf : physicalFourierUnitary (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (physicalInverseNormCutoffSmearing c L hL)) =
      phaseAt (SpatialInteraction.cutoffFormFactorL2 c L hL) x := by
    rw [physicalFourier_lpTranslation_phaseAt,physicalInverseNormCutoffSmearing,
      LinearIsometryEquiv.apply_symm_apply]
  have h := unitConfigurationAnnihilation_fourier b
    (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x (physicalInverseNormCutoffSmearing c L hL)) u
  rw [hf] at h
  exact h

/-- The unscaled cutoff has amplitude one. The physical Fourier cutoff carries
exactly the real scalar c; at c_v this keeps the manuscript normalization. -/
theorem cutoffFormFactorL2_eq_real_smul_model (c L : ℝ) (hL : 0 < L) :
    SpatialInteraction.cutoffFormFactorL2 c L hL =
      (c : ℂ) • SpatialInteraction.Model.cutoffL2 1 L (by norm_num) hL := by
  apply Lp.ext
  filter_upwards [SpatialInteraction.cutoffFormFactorL2_ae c L hL,
    SpatialInteraction.Model.cutoffL2_ae 1 L (by norm_num) hL,
    Lp.coeFn_smul (c : ℂ) (SpatialInteraction.Model.cutoffL2 1 L (by norm_num) hL)] with k hf hm hs
  rw [hf,hs]
  simp only [Pi.smul_apply,smul_eq_mul,hm]
  by_cases hk : ‖k‖ ≤ L
  · simp [SpatialInteraction.cutoffFormFactor,SpatialInteraction.fiberFormFactor,
      SpatialInteraction.Model.cutoff,SpatialInteraction.Model.v,hk,div_eq_mul_inv]
  · simp [SpatialInteraction.cutoffFormFactor,SpatialInteraction.Model.cutoff,hk]

end Spatial.Bosons

end
end

section

/-! The actual Fock Fourier transform lifted to electron-dependent states
and their original number graph, with finite-smearing annihilator covariance. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
open Spatial.Analysis SpatialInteraction.GrossTransform
variable {J : Type*}

private theorem amplifiedFourier_inverse (b : HilbertBasis J ℂ OneBoson) (u : ElectronPhononSpace) :
    amplify volume (fockPhysicalFourier b).symm.toContinuousLinearEquiv.toContinuousLinearMap
      (amplify volume (fockPhysicalFourier b).toContinuousLinearEquiv.toContinuousLinearMap u) = u := by
  apply Lp.ext
  filter_upwards [amplify_ae volume (fockPhysicalFourier b).symm.toContinuousLinearEquiv.toContinuousLinearMap
      (amplify volume (fockPhysicalFourier b).toContinuousLinearEquiv.toContinuousLinearMap u),
    amplify_ae volume (fockPhysicalFourier b).toContinuousLinearEquiv.toContinuousLinearMap u] with x hi hf
  rw [hi,hf]
  exact (fockPhysicalFourier b).symm_apply_apply (u x)

private theorem amplifiedFourier_right_inverse (b : HilbertBasis J ℂ OneBoson) (u : ElectronPhononSpace) :
    amplify volume (fockPhysicalFourier b).toContinuousLinearEquiv.toContinuousLinearMap
      (amplify volume (fockPhysicalFourier b).symm.toContinuousLinearEquiv.toContinuousLinearMap u) = u := by
  apply Lp.ext
  filter_upwards [amplify_ae volume (fockPhysicalFourier b).toContinuousLinearEquiv.toContinuousLinearMap
      (amplify volume (fockPhysicalFourier b).symm.toContinuousLinearEquiv.toContinuousLinearMap u),
    amplify_ae volume (fockPhysicalFourier b).symm.toContinuousLinearEquiv.toContinuousLinearMap u] with x hf hi
  rw [hf,hi]
  exact (fockPhysicalFourier b).apply_symm_apply (u x)

/-- Pointwise original Fock Fourier, keeping the electron variable fixed. -/
def fullSpaceFockFourier (b : HilbertBasis J ℂ OneBoson) : ElectronPhononSpace ≃ₗᵢ[ℂ] ElectronPhononSpace where
  toLinearEquiv := {
    toLinearMap := (amplify volume (fockPhysicalFourier b).toContinuousLinearEquiv.toContinuousLinearMap).toLinearMap
    invFun := amplify volume (fockPhysicalFourier b).symm.toContinuousLinearEquiv.toContinuousLinearMap
    left_inv := amplifiedFourier_inverse b
    right_inv := amplifiedFourier_right_inverse b }
  norm_map' u := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [l2_norm_sq (𝕜 := ℂ),l2_norm_sq (𝕜 := ℂ)]
    apply integral_congr_ae
    filter_upwards [amplify_ae volume (fockPhysicalFourier b).toContinuousLinearEquiv.toContinuousLinearMap u] with x hx
    change ‖(amplify volume (fockPhysicalFourier b).toContinuousLinearEquiv.toContinuousLinearMap u) x‖^2 = ‖u x‖^2
    rw [hx]
    exact congrArg (fun r : ℝ => r^2) ((fockPhysicalFourier b).norm_map (u x))

theorem fullSpaceFockFourier_ae (b : HilbertBasis J ℂ OneBoson) (u : ElectronPhononSpace) :
    fullSpaceFockFourier b u =ᵐ[volume] fun x => fockPhysicalFourier b (u x) :=
  amplify_ae volume (fockPhysicalFourier b).toContinuousLinearEquiv.toContinuousLinearMap u

/-- Existing number graph Fourier applied pointwise through the existing
Bochner graph unitary. No additional number-domain assumption is imposed. -/
def fullSpaceFockFourierNumberMap (b : HilbertBasis J ℂ OneBoson) :
    FiberPhysicalRoot →L[ℂ] FiberPhysicalRoot :=
  (physicalNumberGraphBochnerUnitary (1/2) (by norm_num)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((amplify volume (secondQuantizationNumberGraph b physicalFourierUnitary).toContinuousLinearEquiv.toContinuousLinearMap).comp
      (physicalNumberGraphBochnerUnitary (1/2) (by norm_num)).symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem fullSpaceFockFourierNumberMap_representative (b : HilbertBasis J ℂ OneBoson) (u : FiberPhysicalRoot) :
    fiberRootRepresentative (fullSpaceFockFourierNumberMap b u) =
      amplify volume (secondQuantizationNumberGraph b physicalFourierUnitary).toContinuousLinearEquiv.toContinuousLinearMap
        (fiberRootRepresentative u) :=
  (physicalNumberGraphBochnerUnitary (1/2) (by norm_num)).symm_apply_apply _

private theorem fourierNumberGraph_inclusion (b : HilbertBasis J ℂ OneBoson) (v : FiberRootDomain) :
    numberDomainInclusion Sector (1/2) (by norm_num) (secondQuantizationNumberGraph b physicalFourierUnitary v) =
      fockPhysicalFourier b (numberDomainInclusion Sector (1/2) (by norm_num) v) := by
  rw [← grossFormRoot_ordinary_ambient,secondQuantizationNumberGraph_embedding,
    grossFormRoot_ordinary_ambient]
  rfl

/-- The graph map is the actual Fourier map on ambient electron/Fock vectors. -/
theorem fullSpaceFockFourierNumberMap_ambient (b : HilbertBasis J ℂ OneBoson) (u : FiberPhysicalRoot) :
    (fiberPhysicalRootInput (fullSpaceFockFourierNumberMap b u)).val =
      fullSpaceFockFourier b (fiberPhysicalRootInput u).val := by
  have hr : fiberRootRepresentative (fullSpaceFockFourierNumberMap b u) =ᵐ[volume]
      fun x => secondQuantizationNumberGraph b physicalFourierUnitary (fiberRootRepresentative u x) := by
    rw [fullSpaceFockFourierNumberMap_representative]
    exact amplify_ae volume _ _
  apply Lp.ext
  filter_upwards [fiberRootRepresentative_ambient (fullSpaceFockFourierNumberMap b u),
    fiberRootRepresentative_ambient u,hr,fullSpaceFockFourier_ae b (fiberPhysicalRootInput u).val] with x hn ho ht hf
  rw [← hn,ht,fourierNumberGraph_inclusion,hf,ho]

private theorem unitTranslatedAnnihilation_fourier (b : HilbertBasis J ℂ OneBoson)
    (g : OneBoson) (x : Spatial.EuclideanSpace3) (v : FiberRootDomain) :
    fockPhysicalFourier b (configurationWeightedAnnihilationHalfMap unitConfigurationWeight
      unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
      unitConfigurationWeight_bound unitConfigurationWeight_permutation (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) v) =
      fiberOrdinaryAnnihilator (phaseAt (physicalFourierUnitary g) x)
        (secondQuantizationNumberGraph b physicalFourierUnitary v) := by
  have h := unitConfigurationAnnihilation_fourier b (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) v
  rw [physicalFourier_lpTranslation_phaseAt] at h
  have he : ordinaryAnnihilationRootInput (phaseAt (physicalFourierUnitary g) x)
      (numberHalfWeightedInput (secondQuantizationNumberGraph b physicalFourierUnitary v)) =
      ordinaryAnnihilationRootInput (phaseAt (physicalFourierUnitary g) x)
        (fiberOrdinaryRootInputUnshifted (secondQuantizationNumberGraph b physicalFourierUnitary v)) := by
    apply Subtype.ext
    exact numberDomainEmbedding_apply (1/2) (by norm_num) _
  rw [he] at h
  exact h

/-- Whole physical number-domain covariance of the actual spatial annihilator
with the phase-field annihilator. The smearing is Fourier transformed,
not replaced by the unit cutoff. -/
theorem fullSpaceFockFourier_translatedAnnihilation (b : HilbertBasis J ℂ OneBoson)
    (g : OneBoson) (u : FiberPhysicalRoot) :
    fullSpaceFockFourier b (configurationWeightedTranslatedAnnihilation unitConfigurationWeight
      unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
      unitConfigurationWeight_bound unitConfigurationWeight_permutation g u) =
      commutatorPhaseAnnihilatorMap (physicalFourierUnitary g) (fullSpaceFockFourierNumberMap b u) := by
  have ha : configurationWeightedTranslatedAnnihilation unitConfigurationWeight
      unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
      unitConfigurationWeight_bound unitConfigurationWeight_permutation g u =ᵐ[volume]
      fun x => configurationWeightedAnnihilationHalfMap unitConfigurationWeight
        unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
        unitConfigurationWeight_bound unitConfigurationWeight_permutation (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g)
        (fiberRootRepresentative u x) := by
    unfold configurationWeightedTranslatedAnnihilation
    exact configurationWeightedFullAnnihilation_ae _ _ _ _ _ _ _ _ _
  have hr : fiberRootRepresentative (fullSpaceFockFourierNumberMap b u) =ᵐ[volume]
      fun x => secondQuantizationNumberGraph b physicalFourierUnitary (fiberRootRepresentative u x) := by
    rw [fullSpaceFockFourierNumberMap_representative]
    exact amplify_ae volume _ _
  apply Lp.ext
  filter_upwards [fullSpaceFockFourier_ae b _,ha,hr,
    grossFormAnnihilator_ae (physicalFourierUnitary g) (fullSpaceFockFourierNumberMap b u)] with x hf ha hr hg
  rw [hf,ha,hg,hr]
  exact unitTranslatedAnnihilation_fourier b g x (fiberRootRepresentative u x)

end Spatial.Bosons

end
end

section

/-! Original unscaled number and electron momentum graphs under the actual
pointwise Fock Fourier unitary. These are the concrete domain transports
needed to reuse the existing phase-field projection estimates. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
open Spatial.Analysis SpatialInteraction.GrossTransform
variable {J : Type*}

/-- The unscaled physical number-half domain is invariant in this direction. -/
theorem fullSpaceFockFourier_numberHalf_mem (b : HilbertBasis J ℂ OneBoson)
    (u : (physicalNumberPower (1/2 : ℝ)).domain) :
    fullSpaceFockFourier b u.val ∈ (physicalNumberPower (1/2 : ℝ)).domain := by
  apply (bochnerDiagonal_domain_iff_coordinates volume Sector (numberPowerCoefficient (1/2)) _).mpr
  refine ⟨fullSpaceFockFourier b (physicalNumberPower (1/2) u),?_⟩
  filter_upwards [fullSpaceFockFourier_ae b u.val,
    fullSpaceFockFourier_ae b (physicalNumberPower (1/2) u),
    bochnerDiagonal_coordinates volume Sector (numberPowerCoefficient (1/2)) u] with x hu hv hn
  change ∀ n, physicalNumberPower (1/2) u x n =
    (numberPowerCoefficient (1/2) n : ℂ) • u.val x n at hn
  intro n
  rw [hv,hu]
  change secondQuantization b physicalFourierUnitary (physicalNumberPower (1/2) u x) n = _
  rw [secondQuantization_sector,hn n]
  change _ = (numberPowerCoefficient (1/2) n : ℂ) •
    secondQuantization b physicalFourierUnitary (u.val x) n
  rw [secondQuantization_sector,map_smul]

def fullSpaceFockFourierNumberHalfInput (b : HilbertBasis J ℂ OneBoson)
    (u : (physicalNumberPower (1/2 : ℝ)).domain) : (physicalNumberPower (1/2 : ℝ)).domain :=
  ⟨fullSpaceFockFourier b u.val,fullSpaceFockFourier_numberHalf_mem b u⟩

/-- Exact original Nhalf action, with no rescaling of the number operator. -/
theorem fullSpaceFockFourier_numberHalf_action (b : HilbertBasis J ℂ OneBoson)
    (u : (physicalNumberPower (1/2 : ℝ)).domain) :
    physicalNumberPower (1/2) (fullSpaceFockFourierNumberHalfInput b u) =
      fullSpaceFockFourier b (physicalNumberPower (1/2) u) := by
  apply Lp.ext
  filter_upwards [bochnerDiagonal_coordinates volume Sector (numberPowerCoefficient (1/2))
      (fullSpaceFockFourierNumberHalfInput b u),
    bochnerDiagonal_coordinates volume Sector (numberPowerCoefficient (1/2)) u,
    fullSpaceFockFourier_ae b u.val,
    fullSpaceFockFourier_ae b (physicalNumberPower (1/2) u)] with x ht hn hu hv
  change ∀ n, physicalNumberPower (1/2) (fullSpaceFockFourierNumberHalfInput b u) x n =
    (numberPowerCoefficient (1/2) n : ℂ) • fullSpaceFockFourier b u.val x n at ht
  change ∀ n, physicalNumberPower (1/2) u x n =
    (numberPowerCoefficient (1/2) n : ℂ) • u.val x n at hn
  apply lp.ext
  funext n
  rw [ht n,hv]
  change (numberPowerCoefficient (1/2) n : ℂ) •
    (fullSpaceFockFourier b u.val x n) = secondQuantization b physicalFourierUnitary
      (physicalNumberPower (1/2) u x) n
  rw [hu]
  change (numberPowerCoefficient (1/2) n : ℂ) •
    secondQuantization b physicalFourierUnitary (u.val x) n =
    secondQuantization b physicalFourierUnitary (physicalNumberPower (1/2) u x) n
  rw [secondQuantization_sector,secondQuantization_sector,hn n,map_smul]

private theorem fullSpaceFockFourier_electronFourier (b : HilbertBasis J ℂ OneBoson)
    (u : ElectronPhononSpace) :
    physicalFourierUnitary (fullSpaceFockFourier b u) =
      fullSpaceFockFourier b (physicalFourierUnitary u) :=
  smoothProduct_fourier_postcomp (fockPhysicalFourier b).toContinuousLinearEquiv.toContinuousLinearMap u

/-- Electron radial momentum commutes with Fock Fourier on its actual graph. -/
theorem fullSpaceFockFourier_radial_graph (b : HilbertBasis J ℂ OneBoson)
    (u : freeMomentumModulus.domain) :
    (fullSpaceFockFourier b u.val,fullSpaceFockFourier b (freeMomentumModulus u)) ∈ freeMomentumModulus.graph := by
  have hs := freeMomentumModulus.mem_graph u
  have he := congrArg (fun A : ElectronPhononSpace →ₗ.[ℂ] ElectronPhononSpace => A.graph)
    freeMomentumModulus_eq_absoluteMomentumPower
  rw [he] at hs ⊢
  apply (fourierMultiplier_graph_iff_ae (fun p => ‖p‖^(1:ℝ)) _ _).mpr
  have h := (fourierMultiplier_graph_iff_ae (fun p => ‖p‖^(1:ℝ)) _ _).mp hs
  rw [fullSpaceFockFourier_electronFourier,fullSpaceFockFourier_electronFourier]
  filter_upwards [h,fullSpaceFockFourier_ae b (physicalFourierUnitary u.val),
    fullSpaceFockFourier_ae b (physicalFourierUnitary (freeMomentumModulus u))] with p hp hu hv
  rw [hu,hv,← hp,map_smul]

/-- The transported vector lies in the original fixed physical form domain. -/
def fullSpaceFockFourierFormInput (b : HilbertBasis J ℂ OneBoson) (u : FreeFormDomain) : FreeFormDomain :=
  ⟨fullSpaceFockFourier b u.val,by
    change fullSpaceFockFourier b u.val ∈ freeFormOperator.domain
    rw [freeForm_domain_intersection]
    exact ⟨freeMomentumModulus.mem_domain_of_mem_graph
      (fullSpaceFockFourier_radial_graph b ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩),
      fullSpaceFockFourier_numberHalf_mem b (uniformRootInput u)⟩⟩

/-- Original kinetic output under this exact form-domain transport. -/
theorem fullSpaceFockFourierFormInput_momentum (b : HilbertBasis J ℂ OneBoson) (u : FreeFormDomain) :
    freeMomentumModulus ⟨(fullSpaceFockFourierFormInput b u).val,
      freeForm_momentum_mem (show freeFormOperator.domain from fullSpaceFockFourierFormInput b u)⟩ =
      fullSpaceFockFourier b (freeMomentumModulus ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩) :=
  freeMomentumModulus.mem_graph_snd_inj
    (freeMomentumModulus.mem_graph _) (fullSpaceFockFourier_radial_graph b _) rfl

/-- Original number output under this exact form-domain transport. -/
theorem fullSpaceFockFourierFormInput_number (b : HilbertBasis J ℂ OneBoson) (u : FreeFormDomain) :
    physicalNumberPower (1/2) (uniformRootInput (fullSpaceFockFourierFormInput b u)) =
      fullSpaceFockFourier b (physicalNumberPower (1/2) (uniformRootInput u)) := by
  have he : uniformRootInput (fullSpaceFockFourierFormInput b u) =
      fullSpaceFockFourierNumberHalfInput b (uniformRootInput u) := Subtype.ext rfl
  rw [he,fullSpaceFockFourier_numberHalf_action]

/-- The verified original form-graph norm is preserved as well as the ambient
norm. This norm is used for continuity estimates, never min-max normalization. -/
theorem fullSpaceFockFourierFormInput_norm (b : HilbertBasis J ℂ OneBoson) (u : FreeFormDomain) :
    ‖fullSpaceFockFourierFormInput b u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hv := uniformFreeEnergy_norm (fullSpaceFockFourierFormInput b u)
  have hu := uniformFreeEnergy_norm u
  rw [uniformFreeEnergy,freeFormDomainInclusion_apply,
    fullSpaceFockFourierFormInput_momentum,fullSpaceFockFourierFormInput_number] at hv
  have hp : ‖fullSpaceFockFourier b
      (freeMomentumModulus ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩)‖ =
      ‖freeMomentumModulus ⟨u.val,freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖ :=
    (fullSpaceFockFourier b).norm_map _
  have hn : ‖fullSpaceFockFourier b (physicalNumberPower (1/2) (uniformRootInput u))‖ =
      ‖physicalNumberPower (1/2) (uniformRootInput u)‖ := (fullSpaceFockFourier b).norm_map _
  rw [hp,hn] at hv
  have ha : ‖(fullSpaceFockFourierFormInput b u).val‖ = ‖u.val‖ :=
    (fullSpaceFockFourier b).norm_map u.val
  rw [ha] at hv
  rw [uniformFreeEnergy,freeFormDomainInclusion_apply] at hu
  linarith

end Spatial.Bosons

end
end
