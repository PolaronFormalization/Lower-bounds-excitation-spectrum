import ExcitationLowerBound.Coherent.Measure.CoherentBudgetNumberEnergy
import ExcitationLowerBound.Envelope.ConfigurationFullFieldSlices
import ExcitationLowerBound.Ground.Preparation.BochnerWeylCutoffNumberGraphs
import ExcitationLowerBound.Ground.Preparation.BoundedDensityKernels
import ExcitationLowerBound.Ground.Preparation.NumberCutoffFormLift
import ExcitationLowerBound.Ground.Preparation.NumberHalfGraphNorm
import StrongCoupling.Spatial.Fock.FiberWeyl

/-!
# Physical Singular Interaction Decay
-/

section

noncomputable section
open MeasureTheory
namespace Spatial.Bosons
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

theorem bochnerWeylCutoff_second_moment (f : OneBoson) (N : ℕ)
    (U : BochnerFock μ Sector) :
    ‖amplify μ (cutoffWeylStrongNumberOutput f N) U‖ ^ 2 ≤
      (Real.sqrt (N + 1 : ℕ) + ‖f‖) ^ 2 *
        ‖amplify μ (cutoffWeylNumberRoot f (N + 1)) U‖ ^ 2 := by
  have h : ‖amplify μ (cutoffWeylStrongNumberOutput f N) U‖ ≤
      (Real.sqrt (N + 1 : ℕ) + ‖f‖) *
        ‖amplify μ (cutoffWeylNumberRoot f (N + 1)) U‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [amplify_ae μ (cutoffWeylStrongNumberOutput f N) U,
      amplify_ae μ (cutoffWeylNumberRoot f (N + 1)) U] with x hx hy
    rw [hx, hy]
    change ‖weylUnitary f (cutoffWeylNumberCompression f (N + 1) (U x))‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    simpa only [mul_pow] using cutoffWeylNumberCompression_square_bound f (N + 1) (U x)
  have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h
  simpa only [mul_pow] using hs

/-- Strong-domain and exact no-additive-constant moment bound on the original
    Bochner Fock space, for any electron/residual measure space. -/
theorem bochnerDisplacedNumberSecondMoment (C₀ α : ℝ) (hC : 0 < C₀) (ha : 1 ≤ α)
    (b : OneBoson) (U : BochnerFock μ Sector)
    (hU : amplify μ (cutoff Sector ⌊C₀ * α ^ 2⌋₊) U = U) :
    let W := amplify μ (weylUnitary ((α : ℂ) • b)).symm.toContinuousLinearEquiv.toContinuousLinearMap U
    ∃ V H : BochnerFock μ Sector,
      (W, V) ∈ (bochnerDiagonal μ Sector (fun n => (n : ℝ))).graph ∧
      (W, H) ∈ (bochnerNumberPower μ Sector (1 / 2)).graph ∧
      α⁻¹ ^ 4 * ‖V‖ ^ 2 ≤ displacedNumberMomentConstant C₀ b * α⁻¹ ^ 2 * ‖H‖ ^ 2 := by
  let f := -((α : ℂ) • b)
  let N := ⌊C₀ * α ^ 2⌋₊
  have hg := bochnerWeylCutoff_number_graphs μ f N U hU
  have he : (weylUnitary ((α : ℂ) • b)).symm.toContinuousLinearEquiv.toContinuousLinearMap =
      (weylUnitary f).toContinuousLinearEquiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    exact weylUnitary_symm ((α : ℂ) • b) v
  refine ⟨amplify μ (cutoffWeylStrongNumberOutput f N) U,
    amplify μ (cutoffWeylNumberRoot f (N + 1)) U, ?_, ?_, ?_⟩
  · change (amplify μ (weylUnitary ((α : ℂ) • b)).symm.toContinuousLinearEquiv.toContinuousLinearMap U, _) ∈ _
    rw [he]
    exact hg.1
  · change (amplify μ (weylUnitary ((α : ℂ) • b)).symm.toContinuousLinearEquiv.toContinuousLinearMap U, _) ∈ _
    rw [he]
    exact hg.2
  · have hc := displacedNumberMomentConstant_bound C₀ α hC ha b N
      (Nat.floor_le (mul_nonneg hC.le (sq_nonneg α)))
    have hm := bochnerWeylCutoff_second_moment μ f N U
    have h₁ := mul_le_mul_of_nonneg_left hm (pow_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ α)) 4)
    have h₂ := mul_le_mul_of_nonneg_right hc
      (mul_nonneg (sq_nonneg α⁻¹) (sq_nonneg ‖amplify μ (cutoffWeylNumberRoot f (N + 1)) U‖))
    nlinarith only [h₁, h₂]

end Spatial.Bosons

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem constantWeyl_amplify (f : OneBoson) (U : ElectronPhononSpace) :
    amplify volume (weylUnitary f).toContinuousLinearEquiv.toContinuousLinearMap U =
      fiberWeylUnitary (fun _ => f) stronglyMeasurable_const U := by
  apply Lp.ext
  filter_upwards [amplify_ae volume (weylUnitary f).toContinuousLinearEquiv.toContinuousLinearMap U,
    fiberWeylUnitary_ae (fun _ => f) stronglyMeasurable_const U] with x hx hy
  exact hx.trans hy.symm

/-- Second moment of the displaced number operator on the original physical Hilbert
space. Both maximal number domains and their literal Weyl-displaced value are
constructed from the original hard cutoff. -/
theorem displacedNumberSecondMoment (C₀ α : ℝ) (hC : 0 < C₀) (ha : 1 ≤ α)
    (b : OneBoson) (U : ElectronPhononSpace)
    (hU : (cutoff Sector ⌊C₀ * α ^ 2⌋₊).compLp U = U) :
    ∃ w : physicalNumberOperator.domain,
      w.val = (fiberWeylUnitary (fun _ => (α : ℂ) • b) stronglyMeasurable_const).symm U ∧
      ∃ h : (physicalNumberPower (1 / 2)).domain, h.val = w.val ∧
        α⁻¹ ^ 4 * ‖physicalNumberOperator w‖ ^ 2 ≤
          displacedNumberMomentConstant C₀ b * α⁻¹ ^ 2 *
            ‖physicalNumberPower (1 / 2) h‖ ^ 2 := by
  obtain ⟨V, H, hV, hH, hm⟩ := bochnerDisplacedNumberSecondMoment volume C₀ α hC ha b U hU
  obtain ⟨w, hw, hwV⟩ := physicalNumberOperator.mem_graph_iff.mp hV
  obtain ⟨h, hh, hhH⟩ := (physicalNumberPower (1 / 2)).mem_graph_iff.mp hH
  refine ⟨w, ?_, h, hh.trans hw.symm, ?_⟩
  · calc
      w.val = amplify volume
          (weylUnitary ((α : ℂ) • b)).symm.toContinuousLinearEquiv.toContinuousLinearMap U := hw
      _ = fiberWeylUnitary (fun _ => -((α : ℂ) • b)) stronglyMeasurable_const U := by
        have he : (weylUnitary ((α : ℂ) • b)).symm.toContinuousLinearEquiv.toContinuousLinearMap =
            (weylUnitary (-((α : ℂ) • b))).toContinuousLinearEquiv.toContinuousLinearMap := by
          apply ContinuousLinearMap.ext
          intro v
          exact weylUnitary_symm ((α : ℂ) • b) v
        rw [he]
        exact constantWeyl_amplify _ _
      _ = _ := (fiberWeylUnitary_symm_apply (fun _ => (α : ℂ) • b) stronglyMeasurable_const U).symm
  · rw [hwV, hhH]
    exact hm

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- The source second moment for an already specified actual displaced state.
The moment is DERIVED from the original Weyl image's same hard cutoff. -/
theorem displacedStateNumberSecondMoment (C₀ α : ℝ) (hC : 0 < C₀) (ha : 1 ≤ α)
    (φ : OneBoson) (U : physicalNumberOperator.domain)
    (hcut : (cutoff Sector ⌊C₀ * α ^ 2⌋₊).compLp (constantWeylNumberInput ((α : ℂ) • φ) U).val =
      (constantWeylNumberInput ((α : ℂ) • φ) U).val) :
    α⁻¹ ^ 4 * ‖physicalNumberOperator U‖ ^ 2 ≤
      displacedNumberMomentConstant C₀ φ * α⁻¹ ^ 2 *
        ‖physicalNumberPower (1 / 2) (fiberPhysicalNumberRootInput U)‖ ^ 2 := by
  let V := constantWeylNumberInput ((α : ℂ) • φ) U
  let W := fiberWeylUnitary (fun _ => (α : ℂ) • φ) stronglyMeasurable_const
  obtain ⟨w, hw, h, hh, hm⟩ := displacedNumberSecondMoment C₀ α hC ha φ V.val hcut
  have hV : V.val = W U.val := rfl
  rw [hV, LinearIsometryEquiv.symm_apply_apply] at hw
  have hn : physicalNumberOperator w = physicalNumberOperator U :=
    physicalNumberOperator.mem_graph_snd_inj (physicalNumberOperator.mem_graph w)
      (physicalNumberOperator.mem_graph U) hw
  have hv : h.val = (fiberPhysicalNumberRootInput U).val :=
    hh.trans (hw.trans (fiberPhysicalNumberRootInput_value U).symm)
  have hhN : physicalNumberPower (1 / 2) h = physicalNumberPower (1 / 2) (fiberPhysicalNumberRootInput U) :=
    (physicalNumberPower (1 / 2)).mem_graph_snd_inj ((physicalNumberPower (1 / 2)).mem_graph h)
      ((physicalNumberPower (1 / 2)).mem_graph (fiberPhysicalNumberRootInput U)) hv
  rw [hn, hhN] at hm
  exact hm

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

def densityObservableRate (α : ℝ) : ℝ := α ^ (-(2 : ℝ) / 29)

def densityCondensationVarianceConstant (C₀ C₁ : ℝ) (φ : OneBoson) : ℝ :=
  2 * displacedNumberMomentConstant C₀ φ * C₁ + 8 * ‖φ‖ ^ 2 * (C₁ + 1)

theorem inv_sq_le_densityObservableRate (α : ℝ) (ha : 1 ≤ α) : α⁻¹ ^ 2 ≤ densityObservableRate α := by
  have he : α⁻¹ ^ 2 = α ^ (-(2 : ℝ)) := by
    rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_two]
  exact he.le.trans (Real.rpow_le_rpow_of_exponent_le ha (by norm_num))

/-- Source alpha^(-2/29) variance from the actual half-number moment and
original hard cutoff. The strong second moment is proved, not assumed. -/
theorem unshiftedDensity_condensation_variance (C₀ C₁ : ℝ) (hC : 0 < C₀) (hC₁ : 0 ≤ C₁)
    (φ : OneBoson) (α : ℝ) (ha : 1 ≤ α) (U : physicalNumberOperator.domain)
    (hunit : ‖U.val‖ ^ 2 = 1)
    (hcut : (cutoff Sector ⌊C₀ * α ^ 2⌋₊).compLp (constantWeylNumberInput ((α : ℂ) • φ) U).val =
      (constantWeylNumberInput ((α : ℂ) • φ) U).val)
    (hmean : α⁻¹ ^ 2 * ‖physicalNumberPower (1 / 2) (fiberPhysicalNumberRootInput U)‖ ^ 2 ≤
      C₁ * densityObservableRate α)
    (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ y, |g y| ≤ B) :
    Integrable (fun cfg : JointConfiguration =>
      |(∫ y, g y ∂scaledEmpiricalConfigurationMeasure α cfg.2) -
        (∫ y, g y ∂fieldDensityMeasure φ)| ^ 2)
      (jointConfigurationMeasure (constantWeylNumberInput ((α : ℂ) • φ) U).val) ∧
    (∫ cfg : JointConfiguration,
      |(∫ y, g y ∂scaledEmpiricalConfigurationMeasure α cfg.2) -
        (∫ y, g y ∂fieldDensityMeasure φ)| ^ 2
      ∂jointConfigurationMeasure (constantWeylNumberInput ((α : ℂ) • φ) U).val) ≤
      B ^ 2 * densityCondensationVarianceConstant C₀ C₁ φ * densityObservableRate α := by
  have hα : α ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one ha)
  obtain ⟨hi, hv⟩ := empiricalDensity_weyl_variance_bound g hg B hB hb α hα φ U ⌊C₀ * α ^ 2⌋₊ hcut
  refine ⟨hi, ?_⟩
  let K := displacedNumberMomentConstant C₀ φ
  let ε := densityObservableRate α
  have hK : 0 ≤ K := by
    dsimp only [K, displacedNumberMomentConstant]
    positivity
  have hs := displacedStateNumberSecondMoment C₀ α hC ha φ U hcut
  have hN : α⁻¹ ^ 4 * ‖physicalNumberOperator U‖ ^ 2 ≤ K * (C₁ * ε) := by
    calc
      _ ≤ K * (α⁻¹ ^ 2 * ‖physicalNumberPower (1 / 2) (fiberPhysicalNumberRootInput U)‖ ^ 2) := by
        simpa only [mul_assoc] using hs
      _ ≤ _ := mul_le_mul_of_nonneg_left hmean hK
  have hZ : α⁻¹ ^ 2 * (‖U.val‖ ^ 2 +
      ‖physicalNumberPower (1 / 2) (fiberPhysicalNumberRootInput U)‖ ^ 2) ≤ (C₁ + 1) * ε := by
    rw [hunit, mul_add, mul_one]
    calc
      _ ≤ ε + C₁ * ε := add_le_add (inv_sq_le_densityObservableRate α ha) hmean
      _ = _ := by ring
  have hbudget := add_le_add (mul_le_mul_of_nonneg_left hN (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hZ (by positivity : 0 ≤ 8 * ‖φ‖ ^ 2))
  have hbudget' : 2 * α⁻¹ ^ 4 * ‖physicalNumberOperator U‖ ^ 2 +
      8 * ‖φ‖ ^ 2 * α⁻¹ ^ 2 * (‖U.val‖ ^ 2 +
        ‖physicalNumberPower (1 / 2) (fiberPhysicalNumberRootInput U)‖ ^ 2) ≤
      2 * (K * (C₁ * ε)) + 8 * ‖φ‖ ^ 2 * ((C₁ + 1) * ε) := by
    simpa only [mul_assoc] using hbudget
  calc
    _ ≤ B ^ 2 * (2 * α⁻¹ ^ 4 * ‖physicalNumberOperator U‖ ^ 2 +
      8 * ‖φ‖ ^ 2 * α⁻¹ ^ 2 * (‖U.val‖ ^ 2 +
        ‖physicalNumberPower (1 / 2) (fiberPhysicalNumberRootInput U)‖ ^ 2)) := hv
    _ ≤ B ^ 2 * (2 * (K * (C₁ * ε)) + 8 * ‖φ‖ ^ 2 * ((C₁ + 1) * ε)) :=
      mul_le_mul_of_nonneg_left hbudget' (sq_nonneg B)
    _ = _ := by dsimp only [densityCondensationVarianceConstant, K, ε]; ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- Exact original shifted half-number energy on every actual form state. -/
theorem freeFormNumberMap_norm_sq (u : FreeFormDomain) :
    ‖freeFormNumberMap u‖ ^ 2 = ‖u.val‖ ^ 2 +
      ‖physicalNumberPower (1 / 2) (uniformRootInput u)‖ ^ 2 := by
  have he : (numberDomainEmbedding (1 / 2) (by norm_num)).compLpL 2 volume
      (unshiftedNumberGraphFamily u) = u.val := by
    apply Lp.ext
    filter_upwards [(numberDomainEmbedding (1 / 2) (by norm_num)).coeFn_compLpL
      (unshiftedNumberGraphFamily u), unshiftedNumberGraphFamily_embedding_ae u] with x hx hu
    exact hx.trans hu
  have hn := electronNumberGraph_numberHalf_physical (unshiftedNumberGraphFamily u) (uniformRootInput u) he
  have h := electronNumberGraph_norm_energy (unshiftedNumberGraphFamily u)
  have hg : ‖unshiftedNumberGraphFamily u‖ = ‖freeFormNumberMap u‖ :=
    LinearIsometryEquiv.norm_map _ _
  rw [hg, he, hn] at h
  exact h

/-- The exact square-root decay rate used by the source interaction bound. -/
theorem physicalNumberGraph_decay (C₁ α : ℝ) (hC : 0 ≤ C₁) (ha : 1 ≤ α)
    (u : FreeFormDomain) (hunit : ‖u.val‖ ^ 2 = 1)
    (hmean : α⁻¹ ^ 2 * ‖physicalNumberPower (1 / 2) (uniformRootInput u)‖ ^ 2 ≤
      C₁ * densityObservableRate α) :
    α⁻¹ * ‖freeFormNumberMap u‖ ≤ Real.sqrt (C₁ + 1) * α ^ (-(1 : ℝ) / 29) := by
  have hp : 0 < α := by linarith
  have hn := freeFormNumberMap_norm_sq u
  rw [hunit] at hn
  have hi := inv_sq_le_densityObservableRate α ha
  have hr : (α ^ (-(1 : ℝ) / 29)) ^ 2 = densityObservableRate α := by
    rw [← Real.rpow_mul_natCast hp.le]
    unfold densityObservableRate
    congr 1
    norm_num
  have hs := Real.sq_sqrt (by linarith : 0 ≤ C₁ + 1)
  have hsq : (α⁻¹ * ‖freeFormNumberMap u‖) ^ 2 ≤
      (Real.sqrt (C₁ + 1) * α ^ (-(1 : ℝ) / 29)) ^ 2 := by
    rw [mul_pow, mul_pow, hs, hr, hn]
    nlinarith only [hmean, hi]
  exact (sq_le_sq₀ (mul_nonneg (inv_nonneg.mpr hp.le) (norm_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hp.le _))).mp hsq

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- Uniform coefficient before coupling and state for the original singular
interaction, with its original physical smearing normalization. -/
def physicalSingularInteractionDecayConstant (c K C₁ : ℝ) : ℝ :=
  (‖physicalInverseNormCutoffSmearing c 1 (by norm_num)‖ +
    6 * (Real.sqrt (14 * unitBallVolume) * |c|) * K) * Real.sqrt (C₁ + 1)

/-- Actual singular interaction decay from original kinetic and number-half
bounds. No shifted Hamiltonian energy identity is assumed in this lemma. -/
theorem physicalSingularInteraction_decay (c K C₁ α : ℝ) (hK : 0 ≤ K) (hC : 0 ≤ C₁)
    (ha : 1 ≤ α) (u : FreeFormDomain) (hunit : ‖u.val‖ ^ 2 = 1)
    (hkin : ‖freeMomentumModulus (freeFormMomentumModulusInput u)‖ ≤ K)
    (hmean : α⁻¹ ^ 2 * ‖physicalNumberPower (1 / 2) (uniformRootInput u)‖ ^ 2 ≤
      C₁ * densityObservableRate α) :
    ‖weightedFullAlphaSingularAnnihilationForm unitConfigurationWeight unitConfigurationWeight_measurable
      (r := 1) (by norm_num) unitConfigurationWeight_bound unitConfigurationWeight_permutation α ha c
      (alphaFullFormGraphMap α (by linarith) u) (alphaFullFormGraphMap α (by linarith) u)‖ ≤
      physicalSingularInteractionDecayConstant c K C₁ * α ^ (-(1 : ℝ) / 29) := by
  have hnorm : ‖u.val‖ = 1 := by nlinarith [norm_nonneg u.val]
  have hs := weightedFullAlphaSingularAnnihilationForm_product_bound unitConfigurationWeight
    unitConfigurationWeight_measurable (r := 1) (by norm_num) unitConfigurationWeight_bound
    unitConfigurationWeight_permutation c α ha u
  rw [hnorm] at hs
  simp only [one_mul, mul_one] at hs
  have hn := physicalNumberGraph_decay C₁ α hC ha u hunit hmean
  let B := ‖physicalInverseNormCutoffSmearing c 1 (by norm_num)‖ +
    6 * (Real.sqrt (14 * unitBallVolume) * |c|) * K
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hk : ‖physicalInverseNormCutoffSmearing c 1 (by norm_num)‖ +
      6 * (Real.sqrt (14 * unitBallVolume) * |c|) *
        ‖freeMomentumModulus (freeFormMomentumModulusInput u)‖ ≤ B :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hkin (by positivity))
  calc
    _ ≤ _ := hs
    _ ≤ α⁻¹ * B * ‖freeFormNumberMap u‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr (by linarith))) (norm_nonneg _)
    _ = B * (α⁻¹ * ‖freeFormNumberMap u‖) := by ring
    _ ≤ B * (Real.sqrt (C₁ + 1) * α ^ (-(1 : ℝ) / 29)) := mul_le_mul_of_nonneg_left hn hB
    _ = _ := by unfold physicalSingularInteractionDecayConstant; dsimp only [B]; ring

end Spatial.Analysis

end
end
