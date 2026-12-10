import ExcitationLowerBound.Ground.Displacement.FreeFormRadialNumberGraph
import ExcitationLowerBound.Ground.Displacement.PhysicalElectronExcitationDecay
import ExcitationLowerBound.Ground.Preparation.BoundedDensityCoherentAction
import ExcitationLowerBound.Ground.Preparation.BoundedDensityKernels
import ExcitationLowerBound.Ground.Preparation.NumberCutoffFormLift
import ExcitationLowerBound.Ground.Preparation.PhysicalSingularInteractionDecay
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Classical.Electron.Gap
import StrongCoupling.Classical.Electron.GroundState
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Basic

/-!
# Linf Density Condensation Variance
-/

section

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- Fix the actual positive electron gap before all states, alpha, and
number/energy constants, using the single original centered minimizer. -/
theorem exists_pekarCenteredPhysicalElectron_gap :
    ∃ γ : ℝ, 0 < γ ∧ ∀ {I : Type*} [Countable I]
      (b : HilbertBasis I ℂ BosonicFockSpace) (G : ResidualElectronSobolevSpace BosonicFockSpace),
      γ * ‖physicalElectronExcitationProjection (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
        (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))‖ ^ 2 ≤
        pekarPhysicalElectronForm b StrongCoupling.Pekar.centeredMinimizer G := by
  let r := fun x => (StrongCoupling.Pekar.centeredRepresentative x).re
  have hr : ContDiff ℝ ∞ r := Complex.reCLM.contDiff.comp StrongCoupling.Pekar.centeredRepresentative_contDiff
  have hu : StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) =ᵐ[volume]
      (fun x => (r x : ℂ)) := by
    filter_upwards [StrongCoupling.Pekar.centeredRepresentative_ae] with x hx
    rw [hx]
    apply Complex.ext
    · rfl
    · exact StrongCoupling.Pekar.centeredRepresentative_im x
  obtain ⟨γ, hγ, hg⟩ := exists_pekarPhysicalElectronExcitation_gap StrongCoupling.Pekar.centeredMinimizer
    StrongCoupling.Pekar.centeredMinimizer_mass StrongCoupling.Pekar.centeredMinimizer_energy r hr StrongCoupling.Pekar.centeredRepresentative_pos hu
  exact ⟨γ, hγ, fun b G => hg b G⟩

private theorem exists_centered_scalar_gap :
    ∃ γ : ℝ, 0 < γ ∧ ∀ h : StrongCoupling.Analysis.Sobolev.WeakSpace 1,
      inner ℂ (h.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = 0 →
      γ * ‖h.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖ ^ 2 ≤ StrongCoupling.Pekar.electronForm StrongCoupling.Pekar.centeredMinimizer h := by
  let r := fun x => (StrongCoupling.Pekar.centeredRepresentative x).re
  have hr : ContDiff ℝ ∞ r := Complex.reCLM.contDiff.comp StrongCoupling.Pekar.centeredRepresentative_contDiff
  have hu : StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) =ᵐ[volume]
      (fun x => (r x : ℂ)) := by
    filter_upwards [StrongCoupling.Pekar.centeredRepresentative_ae] with x hx
    rw [hx]
    apply Complex.ext
    · rfl
    · exact StrongCoupling.Pekar.centeredRepresentative_im x
  exact StrongCoupling.Pekar.exists_electronForm_l2_gap StrongCoupling.Pekar.centeredMinimizer StrongCoupling.Pekar.centeredMinimizer_mass
    StrongCoupling.Pekar.centeredMinimizer_energy r hr StrongCoupling.Pekar.centeredRepresentative_pos hu

def pekarPhysicalElectronGap : ℝ := exists_centered_scalar_gap.choose

theorem pekarPhysicalElectronGap_pos : 0 < pekarPhysicalElectronGap :=
  exists_centered_scalar_gap.choose_spec.1

theorem pekarPhysicalElectronGap_bound {I : Type*} [Countable I]
    (b : HilbertBasis I ℂ BosonicFockSpace) (G : ResidualElectronSobolevSpace BosonicFockSpace) :
    pekarPhysicalElectronGap *
      ‖physicalElectronExcitationProjection (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
        (G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))‖ ^ 2 ≤ pekarPhysicalElectronForm b StrongCoupling.Pekar.centeredMinimizer G := by
  let H := pekarPhysicalElectronProjectedGraph b StrongCoupling.Pekar.centeredMinimizer G
  let v := residualElectronGraphCoordinates b H
  have ho (z : BosonicFockSpace) : inner ℂ
      (residualElectronBasisLift z (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)))
      (H.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = 0 := by
    rw [pekarPhysicalElectronProjectedGraph_value]
    exact physicalElectronExcitationProjection_orthogonal _ StrongCoupling.Pekar.centeredMinimizer_mass _ z
  have hv (i : I) : inner ℂ ((v i).val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))
      (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) = 0 :=
    residualElectronGraphCoordinates_ground_orthogonal b StrongCoupling.Pekar.centeredMinimizer H ho i
  have hg := hasSum_le
    (fun i => exists_centered_scalar_gap.choose_spec.2 (v i) (hv i))
    ((pekarResidualMass_summable v).hasSum.mul_left pekarPhysicalElectronGap)
    (pekarResidualElectronForm_hasSum StrongCoupling.Pekar.centeredMinimizer v)
  have hm := pekarResidualGraphComponent_mass b.orthonormal v
  change ‖pekarResidualGraphComponent b.orthonormal (residualElectronGraphCoordinates b H)
    (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖ ^ 2 = pekarResidualMassSq v at hm
  rw [residualElectronGraphCoordinates_component] at hm
  change ‖(pekarPhysicalElectronProjectedGraph b StrongCoupling.Pekar.centeredMinimizer G).val
    (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖ ^ 2 = pekarResidualMassSq v at hm
  rw [pekarPhysicalElectronProjectedGraph_value] at hm
  have hf := pekarPhysicalElectronForm_eq_coordinates b StrongCoupling.Pekar.centeredMinimizer H
  change pekarPhysicalElectronForm b StrongCoupling.Pekar.centeredMinimizer
    (pekarPhysicalElectronProjectedGraph b StrongCoupling.Pekar.centeredMinimizer G) =
    pekarResidualElectronForm StrongCoupling.Pekar.centeredMinimizer v at hf
  rw [pekarPhysicalElectronProjectedGraph_form b StrongCoupling.Pekar.centeredMinimizer
    StrongCoupling.Pekar.centeredMinimizer_mass StrongCoupling.Pekar.centeredMinimizer_energy G] at hf
  rw [← hf] at hg
  rw [hm]
  exact hg

def physicalElectronProjectionDecayConstant (D C₁ : ℝ) : ℝ :=
  Real.sqrt (physicalElectronExcitationDecayConstant D C₁ / pekarPhysicalElectronGap)

/-- The source alpha^-1/58 bound for the actual original electron projection. -/
theorem physicalElectronProjection_decay {I : Type*} [Countable I]
    (b : HilbertBasis I ℂ BosonicFockSpace) (D C₁ α : ℝ) (hC : 0 ≤ C₁) (ha : 1 ≤ α)
    (u : FreeFormDomain) (hunit : ‖u.val‖ ^ 2 = 1)
    (G : ResidualElectronSobolevSpace BosonicFockSpace)
    (hG : G.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1) = u.val)
    (hgrad : residualElectronGradientNorm G =
      ‖freeMomentumModulus ⟨u.val, freeForm_momentum_mem (show freeFormOperator.domain from u)⟩‖)
    (henergy : (fullSpacePhysicalForm α ha
      (show freeFormOperator.domain from constantWeylFormInput ((α : ℂ) • StrongCoupling.Pekar.centeredField) u)
      (show freeFormOperator.domain from constantWeylFormInput ((α : ℂ) • StrongCoupling.Pekar.centeredField) u)).re ≤
      StrongCoupling.Pekar.massEnergy 1 + D * α⁻¹ ^ 2)
    (hmean : α⁻¹ ^ 2 * ‖physicalNumberPower (1 / 2) (uniformRootInput u)‖ ^ 2 ≤
      C₁ * densityObservableRate α) :
    ‖physicalElectronExcitationProjection (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) u.val‖ ≤
      physicalElectronProjectionDecayConstant D C₁ * α ^ (-(1 : ℝ) / 58) := by
  have he := physicalElectronExcitation_decay b D C₁ α hC ha u hunit G hG hgrad henergy hmean
  have hg := pekarPhysicalElectronGap_bound b G
  rw [hG] at hg
  have hbound := hg.trans he
  have hsq : ‖physicalElectronExcitationProjection
      (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) u.val‖ ^ 2 ≤
      (physicalElectronExcitationDecayConstant D C₁ / pekarPhysicalElectronGap) * α ^ (-(1 : ℝ) / 29) := by
    calc
      _ ≤ (physicalElectronExcitationDecayConstant D C₁ * α ^ (-(1 : ℝ) / 29)) /
          pekarPhysicalElectronGap :=
        (le_div_iff₀ pekarPhysicalElectronGap_pos).mpr (by nlinarith only [hbound])
      _ = _ := by ring
  have hnon : 0 ≤ physicalElectronExcitationDecayConstant D C₁ / pekarPhysicalElectronGap :=
    div_nonneg (physicalElectronExcitationDecayConstant_pos D C₁ hC).le pekarPhysicalElectronGap_pos.le
  have hr : (α ^ (-(1 : ℝ) / 58)) ^ 2 = α ^ (-(1 : ℝ) / 29) := by
    rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ α)]
    congr 1
    norm_num
  unfold physicalElectronProjectionDecayConstant
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
    (Real.rpow_nonneg (by linarith) _))).mp
  rw [mul_pow, Real.sq_sqrt hnon, hr]
  exact hsq

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- The source hard cutoff constructs the actual displaced strong-number
domain; no strong-number or second-moment packet is assumed. -/
theorem densityObservable_exists_numberInput (C₀ C₁ α : ℝ) (hC₀ : 0 < C₀) (ha : 1 ≤ α)
    (φ : OneBoson) (u : FreeFormDomain)
    (hcut : (cutoff Sector ⌊C₀ * α ^ 2⌋₊).compLp (constantWeylFormInput ((α : ℂ) • φ) u).val =
      (constantWeylFormInput ((α : ℂ) • φ) u).val)
    (hmean : α⁻¹ ^ 2 * ‖physicalNumberPower (1 / 2) (uniformRootInput u)‖ ^ 2 ≤
      C₁ * densityObservableRate α) :
    ∃ U : physicalNumberOperator.domain, U.val = u.val ∧
      α⁻¹ ^ 4 * ‖physicalNumberOperator U‖ ^ 2 ≤
        (displacedNumberMomentConstant C₀ φ * C₁) * densityObservableRate α := by
  obtain ⟨U, hU, H, hH, hm⟩ := displacedNumberSecondMoment C₀ α hC₀ ha φ
    (constantWeylFormInput ((α : ℂ) • φ) u).val hcut
  change U.val = (fiberWeylUnitary (fun _ => (α : ℂ) • φ) stronglyMeasurable_const).symm
    (fiberWeylUnitary (fun _ => (α : ℂ) • φ) stronglyMeasurable_const u.val) at hU
  rw [LinearIsometryEquiv.symm_apply_apply] at hU
  have he : physicalNumberPower (1 / 2) H = physicalNumberPower (1 / 2) (uniformRootInput u) :=
    (physicalNumberPower (1 / 2)).mem_graph_snd_inj ((physicalNumberPower (1 / 2)).mem_graph H)
      ((physicalNumberPower (1 / 2)).mem_graph (uniformRootInput u)) (hH.trans hU)
  rw [he] at hm
  have hc : 0 ≤ displacedNumberMomentConstant C₀ φ := by
    unfold displacedNumberMomentConstant
    positivity
  refine ⟨U, hU, hm.trans ?_⟩
  calc
    _ = displacedNumberMomentConstant C₀ φ *
        (α⁻¹ ^ 2 * ‖physicalNumberPower (1 / 2) (uniformRootInput u)‖ ^ 2) := by ring
    _ ≤ displacedNumberMomentConstant C₀ φ * (C₁ * densityObservableRate α) :=
      mul_le_mul_of_nonneg_left hmean hc
    _ = _ := by ring

theorem densityObservable_numberRoot_value (u : FreeFormDomain) (U : physicalNumberOperator.domain)
    (hU : U.val = u.val) :
    physicalNumberPower (1 / 2) (fiberPhysicalNumberRootInput U) =
      physicalNumberPower (1 / 2) (uniformRootInput u) :=
  (physicalNumberPower (1 / 2)).mem_graph_snd_inj
    ((physicalNumberPower (1 / 2)).mem_graph (fiberPhysicalNumberRootInput U))
    ((physicalNumberPower (1 / 2)).mem_graph (uniformRootInput u))
    ((fiberPhysicalNumberRootInput_value U).trans hU)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Spatial.Analysis
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- Borel/measurable representative bounded EVERYWHERE by the exact essential
norm, obtained by zeroing only its exceptional null set. -/
def boundedRealLinfRepresentative (G : Lp ℝ ∞ μ) : X → ℝ :=
  {x | ‖G x‖ ≤ ‖G‖}.indicator G

theorem boundedRealLinfRepresentative_measurable (G : Lp ℝ ∞ μ) :
    Measurable (boundedRealLinfRepresentative μ G) := by
  have hg : Measurable (fun x => G x) := (Lp.stronglyMeasurable G).measurable
  exact hg.indicator (measurableSet_le hg.norm measurable_const)

theorem boundedRealLinfRepresentative_norm_le (G : Lp ℝ ∞ μ) (x : X) :
    ‖boundedRealLinfRepresentative μ G x‖ ≤ ‖G‖ := by
  by_cases hx : ‖G x‖ ≤ ‖G‖
  · rw [boundedRealLinfRepresentative, Set.indicator_of_mem hx]
    exact hx
  · rw [boundedRealLinfRepresentative, Set.indicator_of_notMem hx, norm_zero]
    exact norm_nonneg G

theorem boundedRealLinfRepresentative_ae (G : Lp ℝ ∞ μ) :
    boundedRealLinfRepresentative μ G =ᵐ[μ] G := by
  have hb : ∀ᵐ x ∂μ, ‖G x‖ ≤ ‖G‖ := by
    simpa only [lpNorm, Lp.norm_def] using ae_le_lpNorm_exponent_top (Lp.memLp G)
  filter_upwards [hb] with x hx
  rw [boundedRealLinfRepresentative, Set.indicator_of_mem hx]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Bosons

theorem boundedDensitySectorMean_congr {g h : Spatial.EuclideanSpace3 → ℝ}
    (he : g =ᵐ[volume] h) (n : ℕ) :
    boundedDensitySectorMean g n =ᵐ[sectorMeasure n] boundedDensitySectorMean h n := by
  have hi (i : Fin n) := (Measure.quasiMeasurePreserving_eval
    (fun _ : Fin n => (volume : Measure Spatial.EuclideanSpace3)) i).ae he
  filter_upwards [ae_all_iff.mpr hi] with Y hY
  unfold boundedDensitySectorMean
  congr 1
  exact Finset.sum_congr rfl (fun i _ => hY i)

/-- Independence of the bounded measurable representative, across all actual
original sectors. The finite unions of coordinate null sets are explicit. -/
theorem boundedDensityMean_congr {g h : Spatial.EuclideanSpace3 → ℝ}
    (hg : Measurable g) (hh : Measurable h) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hgb : ∀ y, |g y| ≤ C) (hhb : ∀ y, |h y| ≤ D) (he : g =ᵐ[volume] h) :
    boundedDensityMean g hg C hC hgb = boundedDensityMean h hh D hD hhb := by
  apply ContinuousLinearMap.ext
  intro u
  apply lp.ext
  funext n
  apply (SpatialInteraction.physicalSector n).injective
  apply Lp.ext
  filter_upwards [boundedDensityMean_kernel g hg C hC hgb u n,
    boundedDensityMean_kernel h hh D hD hhb u n, boundedDensitySectorMean_congr he n] with Y hgY hhY heY
  rw [hgY, hhY, heY]

theorem boundedDensityOnNumber_congr {g h : Spatial.EuclideanSpace3 → ℝ}
    (hg : Measurable g) (hh : Measurable h) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hgb : ∀ y, |g y| ≤ C) (hhb : ∀ y, |h y| ≤ D) (he : g =ᵐ[volume] h)
    (u : numberOperator.domain) :
    boundedDensityOnNumber g hg C hC hgb u = boundedDensityOnNumber h hh D hD hhb u :=
  congrArg (fun M : BosonicFockSpace →L[ℂ] BosonicFockSpace => M (numberOperator u))
    (boundedDensityMean_congr hg hh C D hC hD hgb hhb he)

theorem boundedDensityTest_congr {g h : Spatial.EuclideanSpace3 → ℝ}
    (hg : Measurable g) (hh : Measurable h) (C D : ℝ)
    (hgb : ∀ y, |g y| ≤ C) (hhb : ∀ y, |h y| ≤ D) (he : g =ᵐ[volume] h) :
    boundedDensityTest g hg C hgb = boundedDensityTest h hh D hhb := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [boundedDensityTest_ae g hg C hgb f,
    boundedDensityTest_ae h hh D hhb f, he] with y hgy hhy hey
  rw [hgy, hhy, hey]

end Spatial.Bosons

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

theorem boundedDensity_reference_integral_congr {g h : Spatial.EuclideanSpace3 → ℝ}
    (hg : Measurable g) (hh : Measurable h) (B D : ℝ)
    (hb : ∀ y, |g y| ≤ B) (hd : ∀ y, |h y| ≤ D) (he : g =ᵐ[volume] h) (φ : OneBoson) :
    (∫ y, g y ∂fieldDensityMeasure φ) = ∫ y, h y ∂fieldDensityMeasure φ := by
  have hT := boundedDensityTest_congr hg hh B D hb hd he
  have hp : inner ℂ φ (boundedDensityTest g hg B hb φ) = inner ℂ φ (boundedDensityTest h hh D hd φ) :=
    congrArg (fun T : OneBoson →L[ℂ] OneBoson => inner ℂ φ (T φ)) hT
  exact Complex.ofReal_injective
    ((boundedDensityTest_pairing_reference g hg B hb φ).symm.trans
      (hp.trans (boundedDensityTest_pairing_reference h hh D hd φ)))

theorem physicalBoundedDensityOnNumber_representative_congr {g h : Spatial.EuclideanSpace3 → ℝ}
    (hg : Measurable g) (hh : Measurable h) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hb : ∀ y, |g y| ≤ B) (hd : ∀ y, |h y| ≤ D) (he : g =ᵐ[volume] h)
    (U : physicalNumberOperator.domain) :
    physicalBoundedDensityOnNumber g hg B hB hb U = physicalBoundedDensityOnNumber h hh D hD hd U :=
  congrArg (fun T : BosonicFockSpace →L[ℂ] BosonicFockSpace => amplify volume T (physicalNumberOperator U))
    (boundedDensityMean_congr hg hh B D hB hD hb hd he)

/-- Independence of the original empirical variance from any bounded
measurable representative, including values at repeated photon indices. -/
theorem empiricalDensity_variance_congr {g h : Spatial.EuclideanSpace3 → ℝ}
    (hg : Measurable g) (hh : Measurable h) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hb : ∀ y, |g y| ≤ B) (hd : ∀ y, |h y| ≤ D) (he : g =ᵐ[volume] h)
    (α : ℝ) (φ : OneBoson) (N : ℕ) (U : physicalNumberOperator.domain)
    (hcut : (cutoff Sector N).compLp U.val = U.val) :
    (∫ cfg : JointConfiguration,
      |(∫ y, g y ∂scaledEmpiricalConfigurationMeasure α cfg.2) - (∫ y, g y ∂fieldDensityMeasure φ)| ^ 2
      ∂jointConfigurationMeasure U.val) =
    (∫ cfg : JointConfiguration,
      |(∫ y, h y ∂scaledEmpiricalConfigurationMeasure α cfg.2) - (∫ y, h y ∂fieldDensityMeasure φ)| ^ 2
      ∂jointConfigurationMeasure U.val) := by
  have hΓ := physicalBoundedDensityOnNumber_representative_congr hg hh B D hB hD hb hd he U
  have hρ := boundedDensity_reference_integral_congr hg hh B D hb hd he φ
  have hv : ((α⁻¹ ^ 2 : ℝ) : ℂ) • physicalBoundedDensityOnNumber g hg B hB hb U -
      ((∫ y, g y ∂fieldDensityMeasure φ : ℝ) : ℂ) • U.val =
      ((α⁻¹ ^ 2 : ℝ) : ℂ) • physicalBoundedDensityOnNumber h hh D hD hd U -
        ((∫ y, h y ∂fieldDensityMeasure φ : ℝ) : ℂ) • U.val := by rw [hΓ, hρ]
  exact (empiricalDensity_variance_norm g hg B hB hb α
    (∫ y, g y ∂fieldDensityMeasure φ) N U hcut).2.trans
      ((congrArg (fun v : ElectronPhononSpace => ‖v‖ ^ 2) hv).trans
        (empiricalDensity_variance_norm h hh D hD hd α
          (∫ y, h y ∂fieldDensityMeasure φ) N U hcut).2.symm)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Spatial.Analysis
open Spatial.Bosons

/-- Source L-infinity assertion with the exact essential norm, for every
bounded Borel representative of the class. No field-density normalization. -/
theorem unshiftedDensity_condensation_variance_linf (C₀ C₁ : ℝ) (hC : 0 < C₀) (hC₁ : 0 ≤ C₁)
    (φ : OneBoson) (α : ℝ) (ha : 1 ≤ α) (U : physicalNumberOperator.domain)
    (hunit : ‖U.val‖ ^ 2 = 1)
    (hcut : (cutoff Sector ⌊C₀ * α ^ 2⌋₊).compLp (constantWeylNumberInput ((α : ℂ) • φ) U).val =
      (constantWeylNumberInput ((α : ℂ) • φ) U).val)
    (hmean : α⁻¹ ^ 2 * ‖physicalNumberPower (1 / 2) (fiberPhysicalNumberRootInput U)‖ ^ 2 ≤
      C₁ * densityObservableRate α)
    (G : Lp ℝ ∞ (volume : Measure Spatial.EuclideanSpace3))
    (g : Spatial.EuclideanSpace3 → ℝ) (hg : Measurable g) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ y, |g y| ≤ B) (hclass : g =ᵐ[volume] G) :
    Integrable (fun cfg : JointConfiguration =>
      |(∫ y, g y ∂scaledEmpiricalConfigurationMeasure α cfg.2) - (∫ y, g y ∂fieldDensityMeasure φ)| ^ 2)
      (jointConfigurationMeasure (constantWeylNumberInput ((α : ℂ) • φ) U).val) ∧
    (∫ cfg : JointConfiguration,
      |(∫ y, g y ∂scaledEmpiricalConfigurationMeasure α cfg.2) - (∫ y, g y ∂fieldDensityMeasure φ)| ^ 2
      ∂jointConfigurationMeasure (constantWeylNumberInput ((α : ℂ) • φ) U).val) ≤
      ‖G‖ ^ 2 * densityCondensationVarianceConstant C₀ C₁ φ * densityObservableRate α := by
  let f := boundedRealLinfRepresentative volume G
  have hf : Measurable f := boundedRealLinfRepresentative_measurable volume G
  have hfB : ∀ y, |f y| ≤ ‖G‖ := by
    intro y
    simpa only [Real.norm_eq_abs] using boundedRealLinfRepresentative_norm_le volume G y
  have he : g =ᵐ[volume] f := hclass.trans
    (Filter.EventuallyEq.symm (boundedRealLinfRepresentative_ae volume G))
  obtain ⟨hi, hr⟩ := unshiftedDensity_condensation_variance C₀ C₁ hC hC₁ φ α ha U hunit hcut hmean
    f hf ‖G‖ (norm_nonneg G) hfB
  have hEq := empiricalDensity_variance_congr hg hf B ‖G‖ hB (norm_nonneg G) hb hfB he
    α φ ⌊C₀ * α ^ 2⌋₊ (constantWeylNumberInput ((α : ℂ) • φ) U) hcut
  have hig := (empiricalDensity_variance_norm g hg B hB hb α
    (∫ y, g y ∂fieldDensityMeasure φ) ⌊C₀ * α ^ 2⌋₊
      (constantWeylNumberInput ((α : ℂ) • φ) U) hcut).1
  exact ⟨hig, hEq.trans_le hr⟩

end Spatial.Analysis

end
end
