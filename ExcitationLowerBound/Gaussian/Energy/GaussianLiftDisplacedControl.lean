import ExcitationLowerBound.Center.Measure.BochnerDiagonalGraphs
import ExcitationLowerBound.Center.Measure.CenterResponseCovariance
import ExcitationLowerBound.Gaussian.Energy.ExpNegativeQuadraticRemainder
import ExcitationLowerBound.Gaussian.Energy.GaussianLiftCenterMoment
import ExcitationLowerBound.Gaussian.Energy.GaussianLiftPairOverlap
import ExcitationLowerBound.Gaussian.Energy.GaussianLiftSingularLimit
import ExcitationLowerBound.Gaussian.Energy.FiberPolynomialGaussianBound
import ExcitationLowerBound.Ground.Displacement.UnshiftedCenteredSupport
import ExcitationLowerBound.Ground.Displacement.PhysicalEnergyWindowKinetic
import ExcitationLowerBound.Ground.Displacement.PhysicalNumberProfileGraphs
import ExcitationLowerBound.Ground.Preparation.PhysicalSingularInteractionDecay
import ExcitationLowerBound.Tube.Partition.PhysicalFiberGraphWindowBound
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.BoundedMultiplierCongruence
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Energy.ConfigurationWeightedFieldTranslations
import StrongCoupling.Spatial.Energy.WeightedFiberCutoffForms

/-!
# Gaussian Lift Displaced Control
-/

section

noncomputable section
open MeasureTheory
universe u
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators

/-- Source interaction identity for the actual original full/zero-momentum
 Hamiltonians, with the original sign and alpha factor already in the native form. -/
theorem gaussianLift_physical_interaction_difference {J : Type u} (B : HilbertBasis J ℂ OneBoson)
    (α δ : ℝ) (ha : 1 ≤ α) (hδ : δ ≤ centerLiftTubeRadius)
    (hsmall : (α ^ 2)⁻¹ < collectiveCenterWorkingRadius / 4)
    (u : centerTubeFockSpace α δ) (hu : u.val ∈ (jointMomentumNumber B).domain) :
    let hα : 0 < α := lt_of_lt_of_le zero_lt_one ha
    let w := gaussianLiftFormInput B α δ hα hδ u hu
    let U := fiberPhysicalGraphLift B α ha ⟨u.val, hu⟩
    (fullSpacePhysicalForm α ha (show freeFormOperator.domain from w)
        (show freeFormOperator.domain from w)).re -
      (zeroMomentumPhysicalForm B α ha ⟨u.val, hu⟩ ⟨u.val, hu⟩).re =
      2 * (weightedFiberSingularAnnihilationForm (gaussianLiftOverlapFieldWeight α)
        (gaussianLiftOverlapFieldWeight_measurable α) (by norm_num : (0 : ℝ) ≤ 1)
        (fun n => ae_of_all _ (gaussianLiftOverlapFieldWeight_unit_bound α n))
        (gaussianLiftOverlapFieldWeight_permutation α) B
        (gaussianLiftOverlapFieldWeight_translation α hsmall) α ha (dilationAmplitude (2 * Real.pi)) U U).re := by
  let hα : 0 < α := lt_of_lt_of_le zero_lt_one ha
  let w := gaussianLiftFormInput B α δ hα hδ u hu
  have hg := gaussianLift_alphaGraph_norm_sq B α δ ha hδ u hu
  have hm := (gaussianLift.{u, u} α δ hα hδ u).1
  have hs := congrArg Complex.re (gaussianLiftSingularLimit B α δ ha hδ hsmall u hu
    (dilationAmplitude (2 * Real.pi)))
  simp only [Complex.sub_re] at hs
  dsimp only
  rw [fullSpacePhysicalForm_diagonal_alphaGraph, zeroMomentumPhysicalForm_diagonal_graph]
  change ‖w.val‖ ^ 2 = ‖u.val‖ ^ 2 at hm
  rw [hg, hm, hs]
  ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
namespace Spatial.Bosons
open Spatial.Analysis
variable (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
    {r s : ℝ} (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
    (hc : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ s)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
      m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)

lemma configurationWeightedContraction_bound_independent (g : OneBoson) (n : ℕ) :
    configurationWeightedContraction m hm hb g n = configurationWeightedContraction m hm hc g n := by
  unfold configurationWeightedContraction
  rw [boundedMultiplier_congr (hm n) (hm n) (hb n) (hc n) (Filter.EventuallyEq.refl _ _)]

lemma configurationWeightedKernel_bound_independent (g : OneBoson) (n : ℕ) :
    configurationWeightedKernelAnnihilation m hm hb hp g n =
      configurationWeightedKernelAnnihilation m hm hc hp g n := by
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  change (Real.sqrt (n+1 : ℕ) : ℂ) • configurationWeightedContraction m hm hb g n u =
    (Real.sqrt (n+1 : ℕ) : ℂ) • configurationWeightedContraction m hm hc g n u
  rw [configurationWeightedContraction_bound_independent m hm hb hc]

lemma configurationWeightedSector_bound_independent (g : OneBoson) (n : ℕ) :
    configurationWeightedSectorAnnihilation m hm hb hp g n =
      configurationWeightedSectorAnnihilation m hm hc hp g n := by
  unfold configurationWeightedSectorAnnihilation
  rw [configurationWeightedKernel_bound_independent m hm hb hc hp]

/-- The bound is proof data; the actual original annihilation map is unchanged. -/
theorem configurationWeightedHalfMap_bound_independent (hr : 0 ≤ r) (hs : 0 ≤ s)
    (g : OneBoson) :
    configurationWeightedAnnihilationHalfMap m hm hr hb hp g =
      configurationWeightedAnnihilationHalfMap m hm hs hc hp g := by
  apply ContinuousLinearMap.ext
  intro u
  apply lp.ext
  funext n
  rw [configurationWeightedAnnihilationHalfMap_sector, configurationWeightedAnnihilationHalfMap_sector,
    configurationWeightedSector_bound_independent m hm hb hc hp]

end Spatial.Bosons

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Bosons
open Spatial.Analysis Spatial.Operators
variable {J : Type*}
variable (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
    (hc : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ s)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
      m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)
    (B : HilbertBasis J ℂ OneBoson) (α : ℝ) (ha : 1 ≤ α)

lemma weightedFiberAnnihilationForm_bound_independent (g : OneBoson) :
    weightedFiberAnnihilationForm m hm hr hb hp B α ha g =
      weightedFiberAnnihilationForm m hm hs hc hp B α ha g := by
  ext u v
  rw [weightedFiberAnnihilationForm_apply, weightedFiberAnnihilationForm_apply,
    configurationWeightedHalfMap_bound_independent m hm hb hc hp hr hs]

/-- The actual native singular form is independent of the estimate used to define it. -/
theorem weightedFiberSingularAnnihilationForm_bound_independent
    (ht : ∀ n x K, m n (configurationShift (n+1) x K) = m n K) (c : ℝ) :
    weightedFiberSingularAnnihilationForm m hm hr hb hp B ht α ha c =
      weightedFiberSingularAnnihilationForm m hm hs hc hp B ht α ha c := by
  have h1 := weightedFiberSingularAnnihilationForm_nat_tendsto m hm hr hb hp B ht α ha c
  have h2 := weightedFiberSingularAnnihilationForm_nat_tendsto m hm hs hc hp B ht α ha c
  have he (n : ℕ) : weightedFiberCutoffForm m hm hr hb hp B α ha c (positiveNatCutoff n) =
      weightedFiberCutoffForm m hm hs hc hp B α ha c (positiveNatCutoff n) :=
    weightedFiberAnnihilationForm_bound_independent m hm hr hs hb hc hp B α ha _
  exact tendsto_nhds_unique (h1.congr' (Eventually.of_forall he)) h2

end Spatial.Bosons

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Source coarse lift cost, uniform over the actual normalized physical
 energy window and every smaller allowed tube. -/
theorem liftInteractionDifference_coarse_bound {J : Type*} (B : HilbertBasis J ℂ OneBoson) (D : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α δ : ℝ) (ha : 1 ≤ α)
      (hδ : δ ≤ centerLiftTubeRadius)
      (hsmall : (α ^ 2)⁻¹ < collectiveCenterWorkingRadius / 4)
      (u : centerTubeFockSpace α δ) (hu : u.val ∈ (jointMomentumNumber B).domain),
      ‖u.val‖ = 1 → (zeroMomentumPhysicalForm B α ha ⟨u.val, hu⟩ ⟨u.val, hu⟩).re ≤ D →
      |(fullSpacePhysicalForm α ha
          (show freeFormOperator.domain from gaussianLiftFormInput B α δ (lt_of_lt_of_le zero_lt_one ha) hδ u hu)
          (show freeFormOperator.domain from gaussianLiftFormInput B α δ (lt_of_lt_of_le zero_lt_one ha) hδ u hu)).re -
        (zeroMomentumPhysicalForm B α ha ⟨u.val, hu⟩ ⟨u.val, hu⟩).re| ≤ C * α⁻¹ ^ 2 := by
  obtain ⟨R, hR, hbR⟩ := exists_gaussianLiftOverlapFieldWeight_bound
  let cv := dilationAmplitude (2 * Real.pi)
  let F := weightedPhysicalFieldConstant cv
  let M := physicalFiberGraphWindowConstant B D
  have hF : 0 < F := weightedPhysicalFieldConstant_pos cv
  have hM : 0 < M := physicalFiberGraphWindowConstant_pos B D
  refine ⟨4 * F * R * M, by positivity, ?_⟩
  intro α δ ha hδ hsmall u hu hnorm henergy
  have hsmall' : α⁻¹ ^ 2 < collectiveCenterWorkingRadius / 4 := by simpa only [inv_pow] using hsmall
  let U := fiberPhysicalGraphLift B α ha ⟨u.val, hu⟩
  let r := R * α⁻¹ ^ 2
  have hr : 0 ≤ r := mul_nonneg hR.le (sq_nonneg _)
  have hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖gaussianLiftOverlapFieldWeight α n K‖ ≤ r :=
    fun n => ae_of_all _ (hbR α ha hsmall' n)
  let hb1 := fun n => ae_of_all (sectorMeasure (n+1)) (gaussianLiftOverlapFieldWeight_unit_bound α n)
  have heq := weightedFiberSingularAnnihilationForm_bound_independent
    (gaussianLiftOverlapFieldWeight α) (gaussianLiftOverlapFieldWeight_measurable α)
    (by norm_num : (0 : ℝ) ≤ 1) hr hb1 hb (gaussianLiftOverlapFieldWeight_permutation α) B α ha
    (gaussianLiftOverlapFieldWeight_translation α hsmall) cv
  let z := weightedFiberSingularAnnihilationForm (gaussianLiftOverlapFieldWeight α)
    (gaussianLiftOverlapFieldWeight_measurable α) (by norm_num : (0 : ℝ) ≤ 1) hb1
    (gaussianLiftOverlapFieldWeight_permutation α) B
    (gaussianLiftOverlapFieldWeight_translation α hsmall) α ha cv U U
  have hz : ‖z‖ ≤ 2 * F * r * ‖U‖ ^ 2 := by
    change ‖weightedFiberSingularAnnihilationForm (gaussianLiftOverlapFieldWeight α)
      (gaussianLiftOverlapFieldWeight_measurable α) (by norm_num : (0 : ℝ) ≤ 1) hb1
      (gaussianLiftOverlapFieldWeight_permutation α) B
      (gaussianLiftOverlapFieldWeight_translation α hsmall) α ha cv U U‖ ≤ _
    rw [heq]
    exact weightedFiberSingularAnnihilationForm_alphaGraph_bound (gaussianLiftOverlapFieldWeight α)
      (gaussianLiftOverlapFieldWeight_measurable α) hr hb (gaussianLiftOverlapFieldWeight_permutation α) B
      (gaussianLiftOverlapFieldWeight_translation α hsmall) α ha cv U
  have hU : ‖U‖ ^ 2 ≤ M := physicalFiberGraph_window_bound B D α ha ⟨u.val, hu⟩ hnorm henergy
  have hz' : ‖z‖ ≤ 2 * F * r * M := hz.trans
    (mul_le_mul_of_nonneg_left hU (by positivity))
  rw [gaussianLift_physical_interaction_difference B α δ ha hδ hsmall u hu]
  change |2 * z.re| ≤ _
  calc
    _ ≤ 2 * ‖z‖ := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) (by norm_num)
    _ ≤ 2 * (2 * F * r * M) := mul_le_mul_of_nonneg_left hz' (by norm_num)
    _ = _ := by dsimp only [r]; ring

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons

/-- The actual source tube yields the uniform original hard number window. -/
theorem centerTubeFockSpace_fixed_cutoff (α δ : ℝ) (hα : 0 < α)
    (hδ : δ ≤ centerLiftTubeRadius) (u : centerTubeFockSpace α δ) :
    cutoff Sector ⌊(‖StrongCoupling.Pekar.centeredField‖^2+centerLiftTubeRadius)*α^2⌋₊ u.val = u.val := by
  let K : ℝ := (‖StrongCoupling.Pekar.centeredField‖^2+centerLiftTubeRadius)*α^2
  have hK : 0 ≤ K := mul_nonneg (add_nonneg (sq_nonneg _) centerLiftTubeRadius_pos.le) (sq_nonneg _)
  apply lp.ext
  funext n
  rw [cutoff_apply]
  by_cases hn : n ≤ ⌊K⌋₊
  · rw [ite_eq_left hn]
  · rw [ite_eq_right hn]
    symm
    apply centerTubeFockSpace_coordinate_zero α δ hα u.val u.property n
    intro hwindow
    have hlarge : K < (n:ℝ) := (Nat.floor_lt hK).mp (Nat.lt_of_not_ge hn)
    have hb : (‖StrongCoupling.Pekar.centeredField‖^2+δ)*α^2 ≤ K :=
      mul_le_mul_of_nonneg_right (by linarith only [hδ]) (sq_nonneg _)
    linarith only [hlarge,hb,hwindow.2]

/-- The physical lift retains that same original number cutoff. -/
theorem centerGaussianLiftAlpha_fixed_cutoff (α δ : ℝ) (hα : 0 < α)
    (hδ : δ ≤ centerLiftTubeRadius) (u : centerTubeFockSpace α δ) :
    (cutoff Sector ⌊(‖StrongCoupling.Pekar.centeredField‖^2+centerLiftTubeRadius)*α^2⌋₊).compLp
      (centerGaussianLiftAlpha α hα δ u) = centerGaussianLiftAlpha α hα δ u :=
  centerLiftExtension_cutoff (centerLiftWidthSquared α) (centerLiftWidthSquared_pos α hα)
    α _ u.val (centerTubeFockSpace_fixed_cutoff α δ hα hδ u)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- The actual physical lift has the original hard number cutoff and the
source energy bound required by centered condensation. Constants precede
coupling, smaller tubes and all unit vectors in the original fiber graph. -/
theorem exists_gaussianLift_condensation_energy {J : Type*}
    (B : HilbertBasis J ℂ OneBoson) (D₀ : ℝ) :
    ∃ C₀ D : ℝ, 0 < C₀ ∧ 0 < D ∧ ∀ (α δ : ℝ) (ha : 1 ≤ α)
      (hδ : δ ≤ centerLiftTubeRadius)
      (hsmall : (α^2)⁻¹ < collectiveCenterWorkingRadius/4)
      (u : centerTubeFockSpace α δ) (hu : u.val ∈ (jointMomentumNumber B).domain),
      ‖u.val‖=1 →
      (zeroMomentumPhysicalForm B α ha ⟨u.val,hu⟩ ⟨u.val,hu⟩).re ≤ StrongCoupling.Pekar.massEnergy 1+D₀*α⁻¹^2 →
      let Ψ := gaussianLiftFormInput B α δ (lt_of_lt_of_le zero_lt_one ha) hδ u hu
      ‖Ψ.val‖=1 ∧ (cutoff Sector ⌊C₀*α^2⌋₊).compLp Ψ.val=Ψ.val ∧
      (fullSpacePhysicalForm α ha (show freeFormOperator.domain from Ψ)
        (show freeFormOperator.domain from Ψ)).re ≤ StrongCoupling.Pekar.massEnergy 1+D*α⁻¹^2 := by
  obtain ⟨K,hK,hcost⟩ := liftInteractionDifference_coarse_bound B (StrongCoupling.Pekar.massEnergy 1+|D₀|)
  let C₀ : ℝ := ‖StrongCoupling.Pekar.centeredField‖^2+centerLiftTubeRadius
  let D : ℝ := |D₀|+K+1
  have hC₀ : 0 < C₀ := add_pos_of_nonneg_of_pos (sq_nonneg _) centerLiftTubeRadius_pos
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨C₀,D,hC₀,hD,?_⟩
  intro α δ ha hδ hsmall u hu hunit henergy
  have hinv : α⁻¹^2 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr (by linarith)) (inv_le_one_of_one_le₀ ha)
  have hD₀ : D₀*α⁻¹^2 ≤ |D₀| := by
    calc
      _ ≤ |D₀| *α⁻¹^2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ |D₀| *1 := mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
      _ = _ := mul_one _
  have hwindow : (zeroMomentumPhysicalForm B α ha ⟨u.val,hu⟩ ⟨u.val,hu⟩).re ≤
      StrongCoupling.Pekar.massEnergy 1+|D₀| := by linarith only [henergy,hD₀]
  have herror := hcost α δ ha hδ hsmall u hu hunit hwindow
  dsimp only
  refine ⟨?_,centerGaussianLiftAlpha_fixed_cutoff α δ (lt_of_lt_of_le zero_lt_one ha) hδ u,?_⟩
  · change ‖centerGaussianLiftAlpha α (lt_of_lt_of_le zero_lt_one ha) δ u‖=1
    rw [LinearIsometry.norm_map]
    exact hunit
  · have he := (le_abs_self _).trans herror
    have hmono := mul_le_mul_of_nonneg_right (le_abs_self D₀) (sq_nonneg α⁻¹)
    dsimp only [D]
    nlinarith only [he,henergy,hmono,sq_nonneg α⁻¹]

end Spatial.Analysis

end
end

section

noncomputable section
open Filter
open scoped Topology
namespace Spatial.Analysis

/-- A coupling threshold supplies the source's center-insertion smallness,
independently of every tube vector. -/
theorem exists_centerLift_largeCoupling :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ α : ℝ, A ≤ α →
      1 ≤ α ∧ (α^2)⁻¹ < collectiveCenterWorkingRadius/4 := by
  have ht : Tendsto (fun α : ℝ => α⁻¹^2) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
  have hr : 0 < collectiveCenterWorkingRadius/4 := div_pos collectiveCenterWorkingRadius_pos (by norm_num)
  obtain ⟨A,hA⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hr))
  refine ⟨max 1 A,le_max_left _ _,?_⟩
  intro α hα
  refine ⟨(le_max_left 1 A).trans hα,?_⟩
  simpa only [inv_pow] using hA α ((le_max_right 1 A).trans hα)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- LiftedDensityControl: the actual original lifted state satisfies the
source normalization, hard number window, energy and P4 hypotheses.
All constants and the sufficiently small tube precede coupling and state. -/
theorem liftedDensityControl_condensationInputs {J : Type*}
    (B : HilbertBasis J ℂ OneBoson) (D₀ lam γ : ℝ) (hlam : 0 ≤ lam) (hγ : 0 < γ) :
    ∃ ε A C₀ D : ℝ, 0 < ε ∧ ε ≤ centerLiftTubeRadius ∧ 1 ≤ A ∧ 0 < C₀ ∧ 0 < D ∧
      ∀ (α δ : ℝ) (ha : 1 ≤ α), A ≤ α → (hδ : δ ≤ centerLiftTubeRadius) → δ ≤ ε →
      ∀ (u : centerTubeFockSpace α δ) (hu : u.val ∈ (jointMomentumNumber B).domain),
      ‖u.val‖=1 →
      (zeroMomentumPhysicalForm B α ha ⟨u.val,hu⟩ ⟨u.val,hu⟩).re ≤ StrongCoupling.Pekar.massEnergy 1+D₀*α⁻¹^2 →
      let Ψ := gaussianLiftFormInput B α δ (lt_of_lt_of_le zero_lt_one ha) hδ u hu
      ‖Ψ.val‖=1 ∧ (cutoff Sector ⌊C₀*α^2⌋₊).compLp Ψ.val=Ψ.val ∧
      (fullSpacePhysicalForm α ha (show freeFormOperator.domain from Ψ)
        (show freeFormOperator.domain from Ψ)).re ≤ StrongCoupling.Pekar.massEnergy 1+D*α⁻¹^2 ∧
      Integrable (fun c : JointConfiguration => centeringDensityObservable lam γ
        (scaledEmpiricalConfigurationMeasure α c.2)) (jointConfigurationMeasure Ψ.val) ∧
      (∫ c : JointConfiguration, centeringDensityObservable lam γ
        (scaledEmpiricalConfigurationMeasure α c.2) ∂jointConfigurationMeasure Ψ.val) ≤ D*α⁻¹^2 := by
  obtain ⟨ε,P,hε,hεtube,hP,hpoly⟩ := exists_gaussianLift_polynomial_bound lam γ hlam hγ
  obtain ⟨C₀,E,hC₀,hE,henergy⟩ := exists_gaussianLift_condensation_energy B D₀
  obtain ⟨A,hA,hsmall⟩ := exists_centerLift_largeCoupling
  let D : ℝ := E+P+1
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨ε,A,C₀,D,hε,hεtube,hA,hC₀,hD,?_⟩
  intro α δ ha hα hδ hδε u hu hunit huenergy
  have he := henergy α δ ha hδ (hsmall α hα).2 u hu hunit huenergy
  have hp := hpoly α δ ha hδε u hunit
  dsimp only at he ⊢
  have hED : E ≤ D := by dsimp only [D]; linarith only [hP]
  have hPD : P ≤ D := by dsimp only [D]; linarith only [hE]
  refine ⟨he.1,he.2.1,?_,hp.1,?_⟩
  · exact he.2.2.trans (by nlinarith only [mul_le_mul_of_nonneg_right hED (sq_nonneg α⁻¹)])
  · exact hp.2.trans (mul_le_mul_of_nonneg_right hPD (sq_nonneg α⁻¹))

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- Actual displaced-state bounds used in the source weighted evaluation.
The countable basis is constructed on the original Fock space, not assumed. -/
theorem exists_gaussianLift_displacedControl {J : Type*} (B : HilbertBasis J ℂ OneBoson) (D₀ : ℝ) :
    ∃ ε A C : ℝ, 0 < ε ∧ ε ≤ centerLiftTubeRadius ∧ 1 ≤ A ∧ 0 < C ∧
      ∀ (α δ : ℝ) (ha : 1 ≤ α), A ≤ α → (hδ : δ ≤ centerLiftTubeRadius) → δ ≤ ε →
      ∀ (u : centerTubeFockSpace α δ) (hu : u.val ∈ (jointMomentumNumber B).domain),
      ‖u.val‖=1 →
      (zeroMomentumPhysicalForm B α ha ⟨u.val,hu⟩ ⟨u.val,hu⟩).re ≤ StrongCoupling.Pekar.massEnergy 1+D₀*α⁻¹^2 →
      let Ψ := gaussianLiftFormInput B α δ (lt_of_lt_of_le zero_lt_one ha) hδ u hu
      let w := pekarDisplacedFormInput α Ψ
      ‖w.val‖=1 ∧ α⁻¹*‖freeFormNumberMap w‖ ≤ C*α^(-(1:ℝ)/29) ∧
      ‖freeMomentumModulus ⟨w.val,freeForm_momentum_mem (show freeFormOperator.domain from w)⟩‖ ≤ C ∧
      ‖physicalElectronExcitationProjection (StrongCoupling.Pekar.centeredMinimizer.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)) w.val‖ ≤ C*α^(-(1:ℝ)/58) := by
  let lam := condensationPolynomialLambdaThreshold
  have hlam : 0 < lam := condensationPolynomialLambdaThreshold_pos
  obtain ⟨ε,A,C₀,D,hε,hεtube,hA,hC₀,hD,hinputs⟩ :=
    liftedDensityControl_condensationInputs B D₀ lam condensationPolynomialGamma hlam.le condensationPolynomialGamma_pos
  obtain ⟨Q,hQ,hcondensation⟩ := centeredCondensation C₀ D lam hC₀ hD hlam (le_refl _)
  let K := physicalEnergyWindowKineticConstant (StrongCoupling.Pekar.massEnergy 1) D
  have hK : 0 < K := physicalEnergyWindowKineticConstant_pos _ _
  let C := Q+Real.sqrt (Q+1)+K+1
  have hC : 0 < C := by dsimp only [C]; positivity
  have hQC : Q ≤ C := by dsimp only [C]; linarith only [Real.sqrt_nonneg (Q+1),hK]
  have hNC : Real.sqrt (Q+1) ≤ C := by dsimp only [C]; linarith only [hQ,hK]
  have hKC : K ≤ C := by dsimp only [C]; linarith only [hQ,Real.sqrt_nonneg (Q+1)]
  refine ⟨ε,A,C,hε,hεtube,hA,hC,?_⟩
  intro α δ ha hα hδ hδε u hu hunit henergy
  let Ψ := gaussianLiftFormInput B α δ (lt_of_lt_of_le zero_lt_one ha) hδ u hu
  let w := pekarDisplacedFormInput α Ψ
  have hi := hinputs α δ ha hα hδ hδε u hu hunit henergy
  have hc := (hcondensation unshiftedFockHilbertBasis α ha Ψ hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.2).1
  have hw : ‖w.val‖=1 := (pekarDisplacedFormInput_norm α Ψ).trans hi.1
  have hw2 : ‖w.val‖^2=1 := by rw [hw,one_pow]
  have hnumber := physicalNumberGraph_decay Q α hQ.le ha w hw2 hc.1
  have hunit2 : ‖Ψ.val‖^2=1 := by rw [hi.1,one_pow]
  have hkinetic := physicalEnergyWindow_kinetic (StrongCoupling.Pekar.massEnergy 1) D α ha Ψ hunit2 hi.2.2.1
  have hmoment := constantWeylFreeInput_momentum_norm (-((α:ℂ) • StrongCoupling.Pekar.centeredField)) Ψ
  obtain ⟨G,hG,hgrad,hphys,hprojection,U,hU,hNU⟩ := hc.2.1
  refine ⟨hw,?_,?_,?_⟩
  · exact hnumber.trans (mul_le_mul_of_nonneg_right hNC (Real.rpow_nonneg (by linarith) _))
  · exact (hmoment.trans_le hkinetic).trans hKC
  · exact hprojection.trans (mul_le_mul_of_nonneg_right hQC (Real.rpow_nonneg (by linarith) _))

end Spatial.Analysis

end
end
