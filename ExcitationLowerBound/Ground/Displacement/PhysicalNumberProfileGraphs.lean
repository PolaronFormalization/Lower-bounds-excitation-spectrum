import ExcitationLowerBound.Center.Measure.BochnerDiagonalGraphs
import ExcitationLowerBound.Ground.Displacement.CenteredCondensationFirstMoment
import ExcitationLowerBound.Ground.Displacement.LinfDensityCondensationVariance
import ExcitationLowerBound.Ground.Displacement.NumberProfileMultiplier
import ExcitationLowerBound.Ground.Displacement.UnshiftedBornMomentTransfer
import ExcitationLowerBound.Ground.Preparation.BochnerWeylCutoffNumberGraphs
import ExcitationLowerBound.Ground.Preparation.BoundedDensityKernels
import ExcitationLowerBound.Ground.Preparation.NumberHalfGraphNorm
import ExcitationLowerBound.Ground.Preparation.PhysicalSingularInteractionDecay
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Fock.FiberWeyl
import StrongCoupling.Spatial.Fock.NumberCore

/-!
# Physical Number Profile Graphs
-/

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem densityObservableQuantumConclusion_mono {I : Type*} [Countable I]
    (b : HilbertBasis I ℂ BosonicFockSpace) (C D α : ℝ) (ha : 1 ≤ α) (hCD : C ≤ D)
    (Ψ : FreeFormDomain) (h : DensityObservableQuantumConclusion b C α Ψ) :
    DensityObservableQuantumConclusion b D α Ψ := by
  obtain ⟨G, hG, hg, hA, hQ, U, hU, hN⟩ := h
  refine ⟨G, hG, hg.trans hCD, hA.trans ?_, hQ.trans ?_, U, hU, hN.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg (by linarith) _)
  · exact mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg (by linarith) _)
  · exact mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg (by linarith) _)

theorem densityObservableVarianceConclusion_mono (C D α : ℝ) (ha : 1 ≤ α) (hCD : C ≤ D)
    (Ψ : FreeFormDomain) (h : DensityObservableVarianceConclusion C α Ψ) :
    DensityObservableVarianceConclusion D α Ψ := by
  intro g hg B hB hb
  obtain ⟨hi, hv⟩ := h g hg B hB hb
  refine ⟨hi, hv.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCD (sq_nonneg _))
    (Real.rpow_nonneg (by linarith) _)

theorem densityObservableLinfConclusion_mono (C D α : ℝ) (ha : 1 ≤ α) (hCD : C ≤ D)
    (Ψ : FreeFormDomain) (h : DensityObservableLinfConclusion C α Ψ) :
    DensityObservableLinfConclusion D α Ψ := by
  intro F g hg B hB hb hc
  obtain ⟨hi, hv⟩ := h F g hg B hB hb hc
  refine ⟨hi, hv.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCD (sq_nonneg _))
    (Real.rpow_nonneg (by linarith) _)

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons

/-- Source's in-particular bound on the actual strong-number domain. -/
theorem scaledNumberPlusOne_bound (α L : ℝ) (ha : 1 ≤ α) (hL : 0 ≤ L)
    (U : physicalNumberOperator.domain) (hunit : ‖U.val‖ = 1)
    (hmoment : α⁻¹ ^ 4 * ‖physicalNumberOperator U‖ ^ 2 ≤ L * densityObservableRate α) :
    ‖((α⁻¹ ^ 2 : ℝ) : ℂ) • physicalNumberOperator U + U.val‖ ≤ Real.sqrt L + 1 := by
  have hr : densityObservableRate α ≤ 1 := by
    exact (Real.rpow_le_rpow_of_exponent_le ha (show -(2 : ℝ) / 29 ≤ 0 by norm_num)).trans_eq (Real.rpow_zero _)
  have hs : (α⁻¹ ^ 2 * ‖physicalNumberOperator U‖) ^ 2 ≤ L := by
    calc
      _ = α⁻¹ ^ 4 * ‖physicalNumberOperator U‖ ^ 2 := by ring
      _ ≤ L * densityObservableRate α := hmoment
      _ ≤ L * 1 := mul_le_mul_of_nonneg_left hr hL
      _ = L := mul_one _
  have hn : α⁻¹ ^ 2 * ‖physicalNumberOperator U‖ ≤ Real.sqrt L := by
    apply (sq_le_sq₀ (mul_nonneg (sq_nonneg _) (norm_nonneg _)) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hL]
    exact hs
  calc
    _ ≤ ‖((α⁻¹ ^ 2 : ℝ) : ℂ) • physicalNumberOperator U‖ + ‖U.val‖ := norm_add_le _ _
    _ = α⁻¹ ^ 2 * ‖physicalNumberOperator U‖ + 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), hunit]
    _ ≤ _ := add_le_add hn le_rfl

end Spatial.Analysis

end
end

section

noncomputable section
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- Exact original number pairing, by native scalar-diagonal coordinates. -/
theorem pointwiseNumberHalf_pairing (u v h : BosonicFockSpace)
    (hn : (u, v) ∈ numberOperator.graph)
    (hh : (u, h) ∈ (numberPower Sector (1 / 2)).graph) :
    (inner ℂ u v).re = ‖h‖ ^ 2 := by
  have hn' := (scalarDiagonal_graph_iff Sector (fun n => (n : ℝ)) (u, v)).mp hn
  have hh' := (scalarDiagonal_graph_iff Sector (numberPowerCoefficient (1 / 2)) (u, h)).mp hh
  have hp : inner ℂ h h = inner ℂ u v := by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    apply tsum_congr
    intro n
    rw [hh' n, hn' n]
    simp only [numberPowerCoefficient, show (1 / 2 : ℝ) ≠ 0 by norm_num, ite_false,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    have hr : ((n : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (n : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (Nat.cast_nonneg n)]
    have hc : (((n : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ^ 2 = ((n : ℝ) : ℂ) := by
      exact_mod_cast hr
    calc
      _ = (((n : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ^ 2 * inner ℂ (u n) (u n) := by ring
      _ = _ := by rw [hc]
  exact (congrArg Complex.re hp).symm.trans (norm_sq_eq_re_inner (𝕜 := ℂ) h).symm

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- Integration of the native pointwise number pairing. -/
theorem bochnerNumberHalf_pairing_of_pointwise {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (U V H : BochnerFock μ Sector)
    (he : (fun x => (inner ℂ (U x) (V x)).re) =ᵐ[μ] (fun x => ‖H x‖ ^ 2)) :
    (inner ℂ U V).re = ‖H‖ ^ 2 := by
  calc
    _ = ∫ x, (inner ℂ (U x) (V x)).re ∂μ := by
      rw [L2.inner_def]
      exact (integral_re (L2.integrable_inner (𝕜 := ℂ) U V)).symm
    _ = ∫ x, ‖H x‖ ^ 2 ∂μ := integral_congr_ae he
    _ = ‖H‖ ^ 2 := (l2_norm_sq (𝕜 := ℂ) H).symm

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- Exact source <w,Nw>=||Nhalf w||² on the original physical strong-number
domain, from actual pointwise number graphs and the original sector pairing. -/
theorem physicalNumberHalf_pairing (U : physicalNumberOperator.domain) :
    (inner ℂ U.val (physicalNumberOperator U)).re =
      ‖physicalNumberPower (1 / 2) (fiberPhysicalNumberRootInput U)‖ ^ 2 := by
  have hG := (physicalNumberPower (1 / 2)).mem_graph (fiberPhysicalNumberRootInput U)
  rw [fiberPhysicalNumberRootInput_value] at hG
  have hH := (bochnerDiagonal_graph_iff_ae volume Sector (numberPowerCoefficient (1 / 2)) _ _).mp hG
  apply bochnerNumberHalf_pairing_of_pointwise volume U.val (physicalNumberOperator U)
    (physicalNumberPower (1 / 2) (fiberPhysicalNumberRootInput U))
  filter_upwards [physicalNumberOperator_graph_ae U, hH] with x hn hh
  exact pointwiseNumberHalf_pairing _ _ _ hn hh

/-- Same actual number expectation, in the original full form domain. -/
theorem physicalNumberHalf_pairing_of_form (u : FreeFormDomain) (U : physicalNumberOperator.domain)
    (hU : U.val = u.val) :
    (inner ℂ U.val (physicalNumberOperator U)).re =
      ‖physicalNumberPower (1 / 2) (SpatialInteraction.GrossTransform.uniformRootInput u)‖ ^ 2 := by
  rw [physicalNumberHalf_pairing, densityObservable_numberRoot_value u U hU]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- The source quantum conclusion, including the relative strong second
moment and the actual norm of (alpha^-2 N+1)w on the original N domain. -/
def CenteredCondensationQuantumConclusion {I : Type*} [Countable I]
    (b : HilbertBasis I ℂ BosonicFockSpace) (C₀ C α : ℝ) (Ψ : FreeFormDomain) : Prop :=
  α⁻¹ ^ 2 * ‖physicalNumberPower (1 / 2) (uniformRootInput (pekarDisplacedFormInput α Ψ))‖ ^ 2 ≤
    C * densityObservableRate α ∧
  DensityObservableQuantumConclusion b C α Ψ ∧
  ∃ U : physicalNumberOperator.domain, U.val = (pekarDisplacedFormInput α Ψ).val ∧
    α⁻¹ ^ 2 * (inner ℂ U.val (physicalNumberOperator U)).re ≤ C * densityObservableRate α ∧
    α⁻¹ ^ 4 * ‖physicalNumberOperator U‖ ^ 2 ≤ displacedNumberMomentConstant C₀ StrongCoupling.Pekar.centeredField *
      (α⁻¹ ^ 2 * (inner ℂ U.val (physicalNumberOperator U)).re) ∧
    α⁻¹ ^ 4 * ‖physicalNumberOperator U‖ ^ 2 ≤ C * densityObservableRate α ∧
    ‖((α⁻¹ ^ 2 : ℝ) : ℂ) • physicalNumberOperator U + U.val‖ ≤ C

/-- Centered condensation uses only the orbit coercivity of P₄. The estimate on
arbitrary empirical measures is one-sided. The Born law of Ψ also gives
the density variance estimate. -/
theorem centeredCondensation (C₀ D lam : ℝ) (hC₀ : 0 < C₀) (hD : 0 < D)
    (hlam : 0 < lam) (hcap : lam ≤ condensationPolynomialLambdaThreshold) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Type*} [Countable I]
      (b : HilbertBasis I ℂ BosonicFockSpace) (α : ℝ) (ha : 1 ≤ α) (Ψ : FreeFormDomain),
      ‖Ψ.val‖ = 1 → (cutoff Sector ⌊C₀ * α ^ 2⌋₊).compLp Ψ.val = Ψ.val →
      (fullSpacePhysicalForm α ha (show freeFormOperator.domain from Ψ)
        (show freeFormOperator.domain from Ψ)).re ≤ StrongCoupling.Pekar.massEnergy 1 + D * α⁻¹ ^ 2 →
      (∫ cfg : JointConfiguration, centeringDensityObservable lam condensationPolynomialGamma
          (scaledEmpiricalConfigurationMeasure α cfg.2) ∂jointConfigurationMeasure Ψ.val) ≤ D * α⁻¹ ^ 2 →
      CenteredCondensationQuantumConclusion b C₀ C α Ψ ∧
        DensityObservableVarianceConclusion C α Ψ ∧ DensityObservableLinfConclusion C α Ψ := by
  obtain ⟨C₁, hC₁, hfirst⟩ := centeredCondensation_firstMoment C₀ D lam hC₀ hD hlam hcap
  obtain ⟨Cq, hCq, hbase⟩ := densityObservableBounds C₀ C₁ D hC₀ hC₁.le
  let Cb := displacedNumberMomentConstant C₀ StrongCoupling.Pekar.centeredField
  have hCb : 0 ≤ Cb := by dsimp only [Cb, displacedNumberMomentConstant]; positivity
  let C := 2 + C₁ + Cq + Cb + Real.sqrt Cq
  have hC : 0 < C := by dsimp only [C]; positivity
  have hC₁C : C₁ ≤ C := by dsimp only [C]; linarith only [hCq, hCb, Real.sqrt_nonneg Cq]
  have hCqC : Cq ≤ C := by dsimp only [C]; linarith only [hC₁, hCb, Real.sqrt_nonneg Cq]
  have hnormC : Real.sqrt Cq + 1 ≤ C := by dsimp only [C]; linarith only [hC₁, hCq, hCb]
  refine ⟨C, hC, ?_⟩
  intro I _ b α ha Ψ hunit hcut henergy hP4
  have hmean := hfirst α ha Ψ hunit hcut henergy hP4
  have hu2 : ‖Ψ.val‖ ^ 2 = 1 := by rw [hunit]; norm_num
  obtain ⟨hq, hv, hl⟩ := hbase b α ha Ψ hu2 hcut henergy hmean
  have hqC := densityObservableQuantumConclusion_mono b Cq C α ha hCqC Ψ hq
  have hvC := densityObservableVarianceConclusion_mono Cq C α ha hCqC Ψ hv
  have hlC := densityObservableLinfConclusion_mono Cq C α ha hCqC Ψ hl
  obtain ⟨G, hG, hg, hA, hQ, U, hU, hNu⟩ := hq
  have hImage : (constantWeylNumberInput ((α : ℂ) • StrongCoupling.Pekar.centeredField) U).val = Ψ.val := by
    change fiberWeylUnitary (fun _ => (α : ℂ) • StrongCoupling.Pekar.centeredField) stronglyMeasurable_const U.val = Ψ.val
    rw [hU]
    change (constantWeylFormInput ((α : ℂ) • StrongCoupling.Pekar.centeredField) (pekarDisplacedFormInput α Ψ)).val = Ψ.val
    rw [pekarDisplacedFormInput_inverse]
  have hcutU : (cutoff Sector ⌊C₀ * α ^ 2⌋₊).compLp (constantWeylNumberInput ((α : ℂ) • StrongCoupling.Pekar.centeredField) U).val =
      (constantWeylNumberInput ((α : ℂ) • StrongCoupling.Pekar.centeredField) U).val := by rw [hImage]; exact hcut
  have hrel := displacedStateNumberSecondMoment C₀ α hC₀ ha StrongCoupling.Pekar.centeredField U hcutU
  rw [densityObservable_numberRoot_value (pekarDisplacedFormInput α Ψ) U hU] at hrel
  have hpair := physicalNumberHalf_pairing_of_form (pekarDisplacedFormInput α Ψ) U hU
  have hmeanC : α⁻¹ ^ 2 * (inner ℂ U.val (physicalNumberOperator U)).re ≤ C * densityObservableRate α := by
    rw [hpair]
    exact hmean.trans (mul_le_mul_of_nonneg_right hC₁C (Real.rpow_nonneg (by linarith) _))
  have hrel' : α⁻¹ ^ 4 * ‖physicalNumberOperator U‖ ^ 2 ≤
      displacedNumberMomentConstant C₀ StrongCoupling.Pekar.centeredField * (α⁻¹ ^ 2 * (inner ℂ U.val (physicalNumberOperator U)).re) := by
    rw [hpair]
    exact hrel.trans_eq (by ring)
  have hu : ‖U.val‖ = 1 := by rw [hU, pekarDisplacedFormInput_norm, hunit]
  have hscaled := scaledNumberPlusOne_bound α Cq ha hCq.le U hu hNu
  have hr : 0 ≤ densityObservableRate α := Real.rpow_nonneg (by linarith) _
  refine ⟨⟨hmean.trans (mul_le_mul_of_nonneg_right hC₁C hr), hqC,
    U, hU, hmeanC, hrel', hNu.trans (mul_le_mul_of_nonneg_right hCqC hr),
    hscaled.trans hnormC⟩, hvC, hlC⟩

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons SpatialInteraction.GrossTransform

/-- Source centered condensation on the same actual normalized relative-bottom
state. The polynomial premise is proved by preparation; no ground-energy
lower bound or presumed condensed-state packet is supplied. -/
theorem exists_centeredCondensedApproximateBottom :
    ∃ C0 D C A : ℝ, 0 < C0 ∧ 0 < D ∧ 0 < C ∧ 1 ≤ A ∧
      ∀ {I : Type*} [Countable I] (b : HilbertBasis I ℂ BosonicFockSpace)
        (α : ℝ) (ha : 1 ≤ α), A ≤ α → ∃ Ψ : FreeFormDomain,
        ‖Ψ.val‖=1 ∧ (cutoff Sector ⌊C0*α^2⌋₊).compLp Ψ.val=Ψ.val ∧
        (fullSpacePhysicalForm α ha (show freeFormOperator.domain from Ψ)
          (show freeFormOperator.domain from Ψ)).re ≤ fullSpacePhysicalBottom α ha+D*α⁻¹^2 ∧
        (∫ c, jointConfigurationScoreSquared α c ∂jointConfigurationMeasure Ψ.val) ≤ D*α⁻¹^2 ∧
        CenteredCondensationQuantumConclusion b C0 C α Ψ := by
  let lam := condensationPolynomialLambdaThreshold/2
  have hlam : 0 < lam := div_pos condensationPolynomialLambdaThreshold_pos (by norm_num)
  have hcap : lam ≤ condensationPolynomialLambdaThreshold := by
    dsimp only [lam]
    linarith only [condensationPolynomialLambdaThreshold_pos]
  obtain ⟨C0,D,A,hC0,hD,hA,hprep⟩ := exists_centeredApproximateBottom_moments lam hlam.le
  obtain ⟨C,hC,hcond⟩ := centeredCondensation C0 D lam hC0 hD hlam hcap
  refine ⟨C0,D,C,A,hC0,hD,hC,hA,?_⟩
  intro I _ b α ha hlarge
  obtain ⟨Ψ,hΨ,hcut,hE,hscore,hP⟩ := hprep α ha hlarge
  have hcapE : (fullSpacePhysicalForm α ha (show freeFormOperator.domain from Ψ)
      (show freeFormOperator.domain from Ψ)).re ≤ StrongCoupling.Pekar.massEnergy 1+D*α⁻¹^2 :=
    hE.trans (add_le_add (fullSpacePhysicalBottom_le_ePek α ha) le_rfl)
  exact ⟨Ψ,hΨ,hcut,hE,hscore,(hcond b α ha Ψ hΨ hcut hcapE hP).1⟩

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Bosons
variable (χ : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1) (M : ℝ)

/-- The source cutoff on the original maximal strong number domain. -/
def numberProfileStrongInput (u : numberOperator.domain) : numberOperator.domain :=
  ⟨numberProfileMultiplier χ hχ M u.val,
    (numberProfileMultiplier_scalarDiagonal χ hχ M (fun n => (n:ℝ)) u).choose⟩

theorem numberProfileStrongInput_number (u : numberOperator.domain) :
    numberOperator (numberProfileStrongInput χ hχ M u)=
      numberProfileMultiplier χ hχ M (numberOperator u) :=
  (numberProfileMultiplier_scalarDiagonal χ hχ M (fun n => (n:ℝ)) u).choose_spec

theorem numberProfileMultiplier_boundedDensityMean (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C)
    (u : BosonicFockSpace) :
    numberProfileMultiplier χ hχ M (boundedDensityMean g hg C hC hb u)=
      boundedDensityMean g hg C hC hb (numberProfileMultiplier χ hχ M u) := by
  apply lp.ext
  funext n
  rw [numberProfileMultiplier_sector]
  change (χ ((n:ℝ)/M):ℂ) • sectorSpatialMultiplier _ _ _ _ n (u n)=
    sectorSpatialMultiplier _ _ _ _ n (numberProfileMultiplier χ hχ M u n)
  rw [numberProfileMultiplier_sector,map_smul]

/-- The original dGamma(g) and chi(N/M) commute on strong D(N).
The density action is the literal sum of g over physical coordinates. -/
theorem numberProfile_boundedDensity_commute (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C)
    (u : numberOperator.domain) :
    boundedDensityOnNumber g hg C hC hb (numberProfileStrongInput χ hχ M u)=
      numberProfileMultiplier χ hχ M (boundedDensityOnNumber g hg C hC hb u) := by
  unfold boundedDensityOnNumber
  rw [numberProfileStrongInput_number,numberProfileMultiplier_boundedDensityMean]

end Spatial.Bosons

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons
variable (χ : ℝ → ℝ) (hχ : ∀ t, |χ t| ≤ 1) (M : ℝ)

/-- The same original scalar cutoff preserves the maximal physical strong
number graph, with its actual output; no electron regularity is required. -/
theorem physicalNumberProfile_graph (U : physicalNumberOperator.domain) :
    (amplify volume (numberProfileMultiplier χ hχ M) U.val,
      amplify volume (numberProfileMultiplier χ hχ M) (physicalNumberOperator U)) ∈
      physicalNumberOperator.graph := by
  apply (bochnerDiagonal_graph_iff_ae volume Sector (fun n => (n:ℝ)) _ _).mpr
  filter_upwards [physicalNumberOperator_graph_ae U,
    amplify_ae volume (numberProfileMultiplier χ hχ M) U.val,
    amplify_ae volume (numberProfileMultiplier χ hχ M) (physicalNumberOperator U)] with x hx hu hv
  rw [hu,hv]
  obtain ⟨v,hv₀,hv₁⟩ := numberOperator.mem_graph_iff.mp hx
  have hg := numberOperator.mem_graph (numberProfileStrongInput χ hχ M v)
  rw [numberProfileStrongInput_number] at hg
  change (numberProfileMultiplier χ hχ M v.val,numberProfileMultiplier χ hχ M (numberOperator v)) ∈ _ at hg
  rw [hv₀,hv₁] at hg
  exact hg

/-- original physical chi(N/M) on strong D(N). -/
def physicalNumberProfileInput (U : physicalNumberOperator.domain) : physicalNumberOperator.domain :=
  ⟨amplify volume (numberProfileMultiplier χ hχ M) U.val,
    physicalNumberOperator.mem_domain_of_mem_graph (physicalNumberProfile_graph χ hχ M U)⟩

theorem physicalNumberProfileInput_number (U : physicalNumberOperator.domain) :
    physicalNumberOperator (physicalNumberProfileInput χ hχ M U)=
      amplify volume (numberProfileMultiplier χ hχ M) (physicalNumberOperator U) :=
  physicalNumberOperator.mem_graph_snd_inj (physicalNumberOperator.mem_graph _)
    (physicalNumberProfile_graph χ hχ M U) rfl

/-- The original physical dGamma(g) commutes with the same cutoff on
strong D(N), including every original electron/Fock correlation. -/
theorem physicalNumberProfile_boundedDensity_commute (g : Spatial.EuclideanSpace3 → ℝ)
    (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C) (hb : ∀ y, |g y| ≤ C)
    (U : physicalNumberOperator.domain) :
    physicalBoundedDensityOnNumber g hg C hC hb (physicalNumberProfileInput χ hχ M U)=
      amplify volume (numberProfileMultiplier χ hχ M) (physicalBoundedDensityOnNumber g hg C hC hb U) := by
  unfold physicalBoundedDensityOnNumber
  rw [physicalNumberProfileInput_number]
  let X := numberProfileMultiplier χ hχ M
  let D := boundedDensityMean g hg C hC hb
  apply Lp.ext
  filter_upwards [amplify_ae volume D (amplify volume X (physicalNumberOperator U)),
    amplify_ae volume X (physicalNumberOperator U),
    amplify_ae volume X (amplify volume D (physicalNumberOperator U)),
    amplify_ae volume D (physicalNumberOperator U)] with x hd hx hy hd'
  rw [hd,hx,hy,hd']
  exact (numberProfileMultiplier_boundedDensityMean χ hχ M g hg C hC hb _).symm

end Spatial.Analysis

end
end
