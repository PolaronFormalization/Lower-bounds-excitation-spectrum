import ExcitationLowerBound.Electron.Localization.ElectronLocalizationKineticCoreL2
import ExcitationLowerBound.Electron.Localization.ElectronLocalizationProjectedEnergy
import ExcitationLowerBound.Electron.Localization.ElectronLocalizationProjectedPairing
import ExcitationLowerBound.Electron.Localization.FullSpaceFourierDomains
import ExcitationLowerBound.Electron.Localization.PhysicalFullSpaceLocalization
import StrongCoupling.Spatial.Analysis.SmoothTestDensity

/-!
# Electron Localization Crude Tail
-/

section

/-! Exact finite and singular form comparison under Fock Fourier. The
unit-amplitude field is multiplied explicitly by the physical coefficient. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
open Spatial.Analysis Spatial.Operators SpatialInteraction.GrossTransform
variable {J : Type*}
local notation "q" => weightedFullAlphaAnnihilationForm unitConfigurationWeight
  unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation
local notation "S" => weightedFullAlphaSingularAnnihilationForm unitConfigurationWeight
  unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
  unitConfigurationWeight_bound unitConfigurationWeight_permutation

private theorem phaseCreator_diagonal_pairing (f : OneBoson) (R : FiberPhysicalRoot) :
    ⟪commutatorPhaseCreatorMap f R,(fiberPhysicalRootInput R).val⟫_ℂ =
      ⟪(fiberPhysicalRootInput R).val,commutatorPhaseAnnihilatorMap f R⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [grossFormCreator_ae f R,grossFormAnnihilator_ae f R,
    fiberRootRepresentative_ambient R] with x hc ha hr
  rw [hc,ha,← hr]
  exact fiberOrdinary_pairing (phaseAt f x) (fiberRootRepresentative R x) (fiberRootRepresentative R x)

private theorem uvFieldForm_diagonal_annihilation (f : OneBoson) (u : FreeFormDomain) :
    (uvFieldForm f u u).re =
      2*(⟪u.val,commutatorPhaseAnnihilatorMap f (grossFormRootMap u)⟫_ℂ).re := by
  have hp := phaseCreator_diagonal_pairing f (grossFormRootMap u)
  rw [grossFormRootMap_value,freeFormDomainInclusion_apply] at hp
  have hr : (⟪u.val,commutatorPhaseCreatorMap f (grossFormRootMap u)⟫_ℂ).re =
      (⟪u.val,commutatorPhaseAnnihilatorMap f (grossFormRootMap u)⟫_ℂ).re :=
    (inner_re_symm (𝕜 := ℂ) u.val (commutatorPhaseCreatorMap f (grossFormRootMap u))).trans (congrArg Complex.re hp)
  rw [uvFieldForm_apply,freeFormDomainInclusion_apply,grossFormFieldMap,
    add_apply,inner_add_right,Complex.add_re,hr]
  ring

private theorem uvFieldForm_real_smul (c : ℝ) (f : OneBoson) (u : FreeFormDomain) :
    uvFieldForm ((c : ℂ) • f) u u = (c : ℂ)*uvFieldForm f u u := by
  rw [uvFieldForm_apply,uvFieldForm_apply,grossFormFieldMap_real_smul,inner_smul_right]

private theorem fourierRoot_form_compatibility (b : HilbertBasis J ℂ OneBoson) (u : FreeFormDomain) :
    fullSpaceFockFourierNumberMap b (freeFormNumberMap u) =
      grossFormRootMap (fullSpaceFockFourierFormInput b u) := by
  apply Subtype.ext
  exact fullSpaceFockFourierNumberMap_ambient b (freeFormNumberMap u)

/-- Finite spatial annihilation pairing equals the Fourier phase pairing
on the actual transformed form-domain vector. -/
theorem weightedFullAnnihilationForm_fourier (b : HilbertBasis J ℂ OneBoson)
    (g : OneBoson) (u : FreeFormDomain) :
    weightedFullAnnihilationForm unitConfigurationWeight unitConfigurationWeight_measurable
      (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation g u u =
      ⟪(fullSpaceFockFourierFormInput b u).val,
        commutatorPhaseAnnihilatorMap (physicalFourierUnitary g)
          (grossFormRootMap (fullSpaceFockFourierFormInput b u))⟫_ℂ := by
  rw [weightedFullAnnihilationForm_apply,freeFormDomainInclusion_apply]
  calc
    _ = ⟪fullSpaceFockFourier b u.val,fullSpaceFockFourier b
        (configurationWeightedTranslatedAnnihilation unitConfigurationWeight
          unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
          unitConfigurationWeight_bound unitConfigurationWeight_permutation g (freeFormNumberMap u))⟫_ℂ :=
      ((fullSpaceFockFourier b).inner_map_map _ _).symm
    _ = _ := by
      rw [fullSpaceFockFourier_translatedAnnihilation,fourierRoot_form_compatibility]
      rfl

/-- Finite cutoff equality with the explicit c Fourier amplitude and alpha
normalization. The number operator and both original domains are unchanged. -/
theorem weightedFullAlphaCutoffForm_fourier_real (b : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (c L : ℝ) (hL : 0 < L) (u : FreeFormDomain) :
    let T := alphaFullFormGraphMap α (by linarith)
    2*(q α hα (physicalInverseNormCutoffSmearing c L hL) (T u) (T u)).re =
      α⁻¹*c*(uvCutoffForm 1 L (by norm_num) hL
        (fullSpaceFockFourierFormInput b u) (fullSpaceFockFourierFormInput b u)).re := by
  let T := alphaFullFormGraphMap α (by linarith)
  let v := fullSpaceFockFourierFormInput b u
  have he : alphaFullToFreeForm α hα (T u) = u :=
    (alphaFullFormGraphEquiv α (by linarith)).symm_apply_apply u
  have hp := uvFieldForm_diagonal_annihilation
    (physicalFourierUnitary (physicalInverseNormCutoffSmearing c L hL)) v
  have hq : q α hα (physicalInverseNormCutoffSmearing c L hL) (T u) (T u) =
      ((α⁻¹ : ℝ) : ℂ)*⟪v.val,
        commutatorPhaseAnnihilatorMap (physicalFourierUnitary (physicalInverseNormCutoffSmearing c L hL))
          (grossFormRootMap v)⟫_ℂ := by
    rw [weightedFullAlphaAnnihilationForm_transport,he,weightedFullAnnihilationForm_fourier]
  have hf : physicalFourierUnitary (physicalInverseNormCutoffSmearing c L hL) =
      (c : ℂ) • SpatialInteraction.Model.cutoffL2 1 L (by norm_num) hL := by
    rw [physicalInverseNormCutoffSmearing,LinearIsometryEquiv.apply_symm_apply,
      cutoffFormFactorL2_eq_real_smul_model]
  rw [hf,uvFieldForm_real_smul] at hp
  have hqr := congrArg Complex.re hq
  rw [hf] at hqr
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hp hqr
  change 2*(q α hα (physicalInverseNormCutoffSmearing c L hL) (T u) (T u)).re =
    α⁻¹*c*(uvFieldForm (SpatialInteraction.Model.cutoffL2 1 L (by norm_num) hL) v v).re
  linear_combination 2*hqr - α⁻¹*hp

private theorem real_limit_eq_of_pointwise_eq
    {I : Type*} {l : Filter I} [l.NeBot] {F G : I → ℝ} {a b : ℝ}
    (hF : Tendsto F l (𝓝 a)) (hG : Tendsto G l (𝓝 b)) :
    (∀ i, F i = G i) → a = b := by
  intro he
  exact tendsto_nhds_unique (hF.congr' (Eventually.of_forall he)) hG

/-- Exact singular-limit normalization. The unscaled interaction is scaled by
c explicitly; this is not an equality with its unit-amplitude energy. -/
theorem weightedFullAlphaSingularForm_fourier_real (b : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (c : ℝ) (u : FreeFormDomain) :
    let T := alphaFullFormGraphMap α (by linarith)
    2*(S α hα c (T u) (T u)).re =
      α⁻¹*c*(constructionLimitForm 1 (by norm_num)
        (fullSpaceFockFourierFormInput b u) (fullSpaceFockFourierFormInput b u)).re := by
  let T := alphaFullFormGraphMap α (by linarith)
  have hlc := weightedFullAlphaSingularAnnihilationForm_apply_tendsto unitConfigurationWeight
    unitConfigurationWeight_measurable (by norm_num : (0:ℝ) ≤ 1)
    unitConfigurationWeight_bound unitConfigurationWeight_permutation α hα c (T u) (T u)
  have hl := ((Complex.continuous_re.tendsto _).comp hlc).const_mul (2 : ℝ)
  have hrc := constructionCutoff_pairing_tendsto 1 (by norm_num)
    (fullSpaceFockFourierFormInput b u) (fullSpaceFockFourierFormInput b u)
  have hr := ((Complex.continuous_re.tendsto _).comp hrc).const_mul (α⁻¹*c)
  have hpartial := real_limit_eq_of_pointwise_eq hl hr
  have he := hpartial (fun ℓ =>
    weightedFullAlphaCutoffForm_fourier_real b α hα c ℓ.val ℓ.property u)
  exact he

/-- In Fourier coordinates the number term has coefficient α⁻².
The field of unit amplitude has coefficient −α⁻¹ times the Fourier
normalization (2π)^(−3/2). -/
theorem fullSpacePhysicalForm_fourier (b : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (u : FreeFormDomain) :
    let v := fullSpaceFockFourierFormInput b u
    (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
      (show freeFormOperator.domain from u)).re =
      ‖freeMomentumModulus ⟨v.val,freeForm_momentum_mem (show freeFormOperator.domain from v)⟩‖^2 +
        α⁻¹^2*‖physicalNumberPower (1/2) (uniformRootInput v)‖^2 -
        α⁻¹*dilationAmplitude (2*Real.pi)*(constructionLimitForm 1 (by norm_num) v v).re := by
  let v := fullSpaceFockFourierFormInput b u
  have hn : ‖physicalNumberPower (1/2) (uniformRootInput v)‖ =
      ‖physicalNumberPower (1/2) (uniformRootInput u)‖ :=
    (congrArg norm (fullSpaceFockFourierFormInput_number b u)).trans
      ((fullSpaceFockFourier b).norm_map _)
  have ha : ‖v.val‖ = ‖u.val‖ := (fullSpaceFockFourier b).norm_map _
  have hg : ‖v‖ = ‖u‖ := fullSpaceFockFourierFormInput_norm b u
  have hv := uniformFreeEnergy_norm v
  rw [uniformFreeEnergy,freeFormDomainInclusion_apply,hg,hn,ha] at hv
  have hq := fullSpacePhysicalForm_diagonal_graph α hα u
  have hs := weightedFullAlphaSingularForm_fourier_real b α hα (dilationAmplitude (2*Real.pi)) u
  rw [hs] at hq
  change (fullSpacePhysicalForm α hα (show freeFormOperator.domain from u)
    (show freeFormOperator.domain from u)).re =
      ‖freeMomentumModulus ⟨v.val,freeForm_momentum_mem (show freeFormOperator.domain from v)⟩‖^2 +
        α⁻¹^2*‖physicalNumberPower (1/2) (uniformRootInput v)‖^2 -
        α⁻¹*dilationAmplitude (2*Real.pi)*(constructionLimitForm 1 (by norm_num) v v).re
  rw [hn]
  nlinarith only [hq,hv]

end Spatial.Bosons

end
end

section

/-! Original-space Lieb–Yamazaki shell bound with its precise mixed
momentum/number-root dependence. This exposes the estimate already proved
inside `uvShell_diagonal_graph_bound` before its final graph-norm weakening;
it is the source's weighted step for normalized full-space coercivity. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace BigOperators Topology
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform SpatialInteraction.Model

theorem electronLocalization_uvShell_graph_mixed
    (L₁ L₂ : ℝ) (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    (u : FreeGraphDomain) :
    ‖⟪freeGraphDomainInclusion u,
      grossFormFieldMap (uvShellCoefficient 1 L₁ L₂ (by norm_num) h₁ h₂)
        (commutatorGraphRootMap u)⟫_ℂ‖ ≤
      4 * Real.sqrt |coefficientDTail 1 L₁ - coefficientDTail 1 L₂| *
        Real.sqrt (∑ j : Fin 3,
          ‖electronMomentumCoordinate j (commutatorMomentumInput u j)‖ ^ 2) *
        ‖commutatorGraphRootMap u‖ := by
  let p := fun j : Fin 3 => electronMomentumCoordinate j (commutatorMomentumInput u j)
  let A := uvShellA 1 L₁ L₂ (by norm_num) h₁ h₂
  let R := ‖commutatorGraphRootMap u‖
  let P := Real.sqrt (∑ j : Fin 3, ‖p j‖ ^ 2)
  let rho := Real.sqrt |coefficientDTail 1 L₁ - coefficientDTail 1 L₂|
  let z := ⟪freeGraphDomainInclusion u,
    commutatorPhaseAnnihilatorMap (uvShellCoefficient 1 L₁ L₂ (by norm_num) h₁ h₂)
      (commutatorGraphRootMap u)⟫_ℂ
  have hz : ‖z‖ ≤ 2 * P * rho * R := by
    dsimp only [z]
    rw [uvShell_commutator_inner]
    have h := uvFinite_inner_commutator_bound p
      (fun j => commutatorPhaseAnnihilatorMap (A j) (commutatorGraphRootMap u))
      (fun j => commutatorPhaseCreatorMap (A j) (commutatorGraphRootMap u))
      (fun j => ‖A j‖) R (norm_nonneg _) (fun j => norm_nonneg _)
      (fun j => commutatorPhaseAnnihilatorMap_bound (A j) (commutatorGraphRootMap u))
      (fun j => commutatorPhaseCreatorMap_bound (A j) (commutatorGraphRootMap u))
    rw [uvShellA_norm_sq] at h
    exact h
  have hphi := uvPhase_field_diagonal
    (uvShellCoefficient 1 L₁ L₂ (by norm_num) h₁ h₂) (commutatorGraphRootMap u)
  rw [commutatorGraphRootMap_value] at hphi
  rw [hphi]
  change ‖z + star z‖ ≤ 4 * rho * P * R
  have hs := norm_add_le z (star z)
  rw [norm_star] at hs
  exact hs.trans ((add_le_add hz hz).trans_eq (by ring))

/-- The exact mixed shell estimate on the accepted finite form core,
using the original radial momentum and shifted physical number root. -/
theorem electronLocalization_uvShell_core_mixed
    (L₁ L₂ : ℝ) (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    (u : FreeFormDomain) (hu : u ∈ smoothFiniteFormCore) :
    ‖uvFieldForm (uvShellCoefficient 1 L₁ L₂ (by norm_num) h₁ h₂) u u‖ ≤
      4 * Real.sqrt |coefficientDTail 1 L₁ - coefficientDTail 1 L₂| *
        ‖freeMomentumModulus
          ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖ *
        ‖grossFormRootMap u‖ := by
  have hs : freeFormDomainInclusion u ∈ smoothFiniteProductCore := hu
  let x : freeHamiltonian.domain :=
    ⟨freeFormDomainInclusion u, smoothFiniteProductCore_le_H0 hs⟩
  let v := commutatorSourceGraphInput x
  have hv : smoothProductGraphToFormMap v = u := by
    apply grossFormDomainInclusion_injective
    exact (smoothProductGraphToForm_inclusion v).trans
      (commutatorSourceGraphInput_value x)
  have he : uvFieldForm (uvShellCoefficient 1 L₁ L₂ (by norm_num) h₁ h₂)
      (smoothProductGraphToFormMap v) (smoothProductGraphToFormMap v) =
      ⟪freeGraphDomainInclusion v,
        grossFormFieldMap (uvShellCoefficient 1 L₁ L₂ (by norm_num) h₁ h₂)
          (commutatorGraphRootMap v)⟫_ℂ := by
    rw [uvFieldForm_apply, smoothProductGraphToForm_inclusion,
      grossGraph_to_form_root]
  have hb := electronLocalization_uvShell_graph_mixed L₁ L₂ h₁ h₂ v
  rw [← he] at hb
  have hP : Real.sqrt (∑ j : Fin 3,
      ‖electronMomentumCoordinate j (commutatorMomentumInput v j)‖ ^ 2) =
      ‖freeMomentumModulus
        ⟨(smoothProductGraphToFormMap v).val,
          freeForm_momentum_mem (show freeFormOperator.domain from
            smoothProductGraphToFormMap v)⟩‖ := by
    have h := grossFormMomentum_norm_sq (smoothProductGraphToFormMap v)
    simp_rw [grossGraph_to_form_momentum] at h
    rw [← h, Real.sqrt_sq (norm_nonneg _)]
  rw [hP, ← grossGraph_to_form_root, hv] at hb
  exact hb

/-- Exact full-domain mixed high-frequency form estimate on the original
electron-phonon carrier. Density uses the accepted finite form core and
continuity of the actual coordinate momentum and shifted-root maps. -/
theorem electronLocalization_uvShell_form_mixed
    (L₁ L₂ : ℝ) (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    (u : FreeFormDomain) :
    ‖uvFieldForm (uvShellCoefficient 1 L₁ L₂ (by norm_num) h₁ h₂) u u‖ ≤
      4 * Real.sqrt |coefficientDTail 1 L₁ - coefficientDTail 1 L₂| *
        ‖freeMomentumModulus
          ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖ *
        ‖grossFormRootMap u‖ := by
  let rho := Real.sqrt |coefficientDTail 1 L₁ - coefficientDTail 1 L₂|
  let T : FreeFormDomain → ℝ := fun v =>
    Real.sqrt (∑ j : Fin 3, ‖grossFormMomentumMap j v‖ ^ 2)
  have hT : Continuous T := by
    exact Real.continuous_sqrt.comp (continuous_finsetSum _ (fun j _ =>
      ((grossFormMomentumMap j).continuous.norm).pow 2))
  have hright : Continuous (fun v : FreeFormDomain =>
      4 * rho * T v * ‖grossFormRootMap v‖) :=
    (continuous_const.mul hT).mul (grossFormRootMap.continuous.norm)
  obtain ⟨cs, hcs, ht⟩ := smoothFiniteFormCore_sequence u
  have hl := ((uvFieldForm_diagonal_continuous
    (uvShellCoefficient 1 L₁ L₂ (by norm_num) h₁ h₂)).tendsto u).comp ht
  have hr := (hright.tendsto u).comp ht
  have hcore (n : ℕ) :
      ‖uvFieldForm (uvShellCoefficient 1 L₁ L₂ (by norm_num) h₁ h₂)
        (cs n) (cs n)‖ ≤
        4 * rho * T (cs n) * ‖grossFormRootMap (cs n)‖ := by
    have hb := electronLocalization_uvShell_core_mixed L₁ L₂ h₁ h₂
      (cs n) (hcs n)
    have hp := grossFormMomentum_norm_sq (cs n)
    have hpn : T (cs n) =
        ‖freeMomentumModulus
          ⟨(cs n).val,
            freeForm_momentum_mem (show freeFormOperator.domain from cs n)⟩‖ := by
      change Real.sqrt (∑ j : Fin 3, ‖grossFormMomentumMap j (cs n)‖ ^ 2) = _
      rw [← hp, Real.sqrt_sq (norm_nonneg _)]
    rw [hpn]
    exact hb
  have hlim := le_of_tendsto_of_tendsto hl hr
    (Eventually.of_forall hcore)
  have hp := grossFormMomentum_norm_sq u
  have hpn : T u =
      ‖freeMomentumModulus
        ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖ := by
    change Real.sqrt (∑ j : Fin 3, ‖grossFormMomentumMap j u‖ ^ 2) = _
    rw [← hp, Real.sqrt_sq (norm_nonneg _)]
  simpa only [rho, T, hpn] using hlim

/-- The shifted root used by the commutator estimate has exactly the
ambient mass plus the unscaled physical number energy. -/
theorem electronLocalization_shiftedRoot_norm_sq (u : FreeFormDomain) :
    ‖grossFormRootMap u‖ ^ 2 = ‖u.val‖ ^ 2 +
      ‖physicalNumberPower (1/2 : ℝ) (uniformRootInput u)‖ ^ 2 := by
  have hg := grossForm_norm_coordinates u
  have hp := grossFormMomentum_norm_sq u
  have hf := uniformFreeEnergy_norm u
  unfold uniformFreeEnergy at hf
  rw [freeFormDomainInclusion_apply] at hf
  linarith

end Spatial.Analysis

end
end
