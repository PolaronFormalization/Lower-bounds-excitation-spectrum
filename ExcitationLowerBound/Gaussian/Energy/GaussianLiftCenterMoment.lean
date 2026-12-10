import ExcitationLowerBound.Center.Measure.CenteredEmpiricalMeasure
import ExcitationLowerBound.Center.Partition.PhysicalKernelElectronTranslation
import ExcitationLowerBound.Envelope.CoordinateMultiplierModulus
import ExcitationLowerBound.Gaussian.Energy.FiberPolynomialGaussianBound
import ExcitationLowerBound.Gaussian.Kernel.ProductUnitaryDensityMarginal
import ExcitationLowerBound.Ground.Displacement.CenterLiftGaussianThirdMoment
import ExcitationLowerBound.Ground.Displacement.UnshiftedBornMomentTransfer
import ExcitationLowerBound.Ground.Displacement.RealGaussianMomentRatios
import ExcitationLowerBound.Tube.Partition.FiberConfigurationLaw
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Basic

/-!
# Gaussian Lift Center Moment
-/

section

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Spatial.Analysis
open Spatial.Bosons

/-- Original lifted P4 expectation, on one small tube chosen before every
coupling and every original unit vector. -/
theorem exists_gaussianLift_polynomial_bound (lam γ : ℝ) (hlam : 0 ≤ lam) (hγ : 0 < γ) :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ centerLiftTubeRadius ∧ 0 < C ∧
    ∀ (α δ : ℝ) (hα : 1 ≤ α), δ ≤ ε → ∀ u : centerTubeFockSpace α δ, ‖u.val‖=1 →
      Integrable (fun c : JointConfiguration => centeringDensityObservable lam γ
        (scaledEmpiricalConfigurationMeasure α c.2))
        (jointConfigurationMeasure (centerGaussianLiftAlpha α (lt_of_lt_of_le zero_lt_one hα) δ u)) ∧
      (∫ c : JointConfiguration, centeringDensityObservable lam γ
        (scaledEmpiricalConfigurationMeasure α c.2)
        ∂jointConfigurationMeasure (centerGaussianLiftAlpha α (lt_of_lt_of_le zero_lt_one hα) δ u)) ≤ C*α⁻¹^2 := by
  obtain ⟨ε₁,hε₁,hε₁tube,hinner⟩ := exists_centeredEmpiricalPolynomialGaussian_integrable lam γ hlam hγ
  obtain ⟨ε₂,C,hε₂,hε₂tube,hC,hbound⟩ := exists_fiberPolynomialGaussian_unitSphere lam γ hlam hγ
  refine ⟨min ε₁ ε₂,C,lt_min hε₁ hε₂,(min_le_left _ _).trans hε₁tube,hC,?_⟩
  intro α δ hα hδ u hunit
  have hαpos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  let P : JointConfiguration → ℝ := fun c =>
    centeringDensityObservable lam γ (scaledEmpiricalConfigurationMeasure α c.2)
  let J := centerGaussianLiftAlpha α hαpos δ u
  have hm : Measurable P := measurable_jointConfigurationCenteringPolynomial α lam γ
  have hpoly := hbound α δ u.val hαpos (hδ.trans (min_le_right _ _)) u.property hunit
  have havg : gaussianRecenteredObservable (centerLiftWidthSquared α) α
      (fun c => ENNReal.ofReal (max (P c) 0)) =ᵐ[fiberConfigurationMeasure u.val]
      fun c => ENNReal.ofReal (fiberGaussianPolynomialPositive α lam γ c) := by
    filter_upwards [fiberConfigurationMeasure_ae_centerTube α δ u.val u.property] with c hc
    have hc₁ : c.2 ∈ empiricalCenterTube c.1 (Real.toNNReal ((α^2)⁻¹)) ε₁ :=
      lt_of_lt_of_le hc (hδ.trans (min_le_left _ _))
    have hi := hinner α c.1 c.2 hαpos hc₁
    have he (q : Spatial.EuclideanSpace3) := centerLiftChangeOfVariables_empirical α c.1 (q,c.2)
    simp only [centerLiftChangeOfVariables_inverse] at he
    have hp (q : Spatial.EuclideanSpace3) :
        P ⟨c.1,fun i => c.2 i+(q-collectiveCenter
          (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) c.2))⟩ =
        pekarCenteringPolynomial lam γ
          (centerScoreMap (translatedProbabilityMeasure q (centeredEmpiricalConfigurationMeasure α c.2)) 0)
          (pekarTranslatedOverlap (centeredEmpiricalConfigurationMeasure α c.2) q) := by
      dsimp only [P,centeringDensityObservable,scaledEmpiricalConfigurationMeasure]
      rw [he q]
      rfl
    dsimp only [gaussianRecenteredObservable]
    simp_rw [hp, ← ENNReal.ofReal_mul (le_max_right _ _)]
    exact (ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ (fun q => mul_nonneg (le_max_right _ _) (sq_nonneg _)))).symm
  have htransfer := gaussianLiftBorn_nonnegative_integral (centerLiftWidthSquared α)
    (centerLiftWidthSquared_pos α hαpos) α δ u (fun c => max (P c) 0)
    (hm.max measurable_const) (fun c => le_max_right _ _)
    (fiberGaussianPolynomialPositive α lam γ) hpoly.1
    (ae_of_all _ (fun c => centeredEmpiricalGaussianPolynomialPositive_nonneg _ _ _ _ _)) havg
  have hpos : Integrable (fun c => max (P c) 0) (jointConfigurationMeasure J) := htransfer.1
  have hK : 0 ≤ lam*γ^4 := by positivity
  have hI : Integrable P (jointConfigurationMeasure J) := by
    apply (hpos.add (integrable_const (lam*γ^4))).mono' hm.aestronglyMeasurable
    filter_upwards [] with c
    rw [Real.norm_eq_abs]
    have hlo : -(lam*γ^4) ≤ P c := pekarCenteringPolynomial_lower lam γ hlam _ _
    have hp0 := le_max_left (P c) 0
    have hp1 := le_max_right (P c) 0
    change |P c| ≤ max (P c) 0+lam*γ^4
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨hI,?_⟩
  calc
    _ ≤ ∫ c, max (P c) 0 ∂jointConfigurationMeasure J :=
      integral_mono_ae hI hpos (ae_of_all _ (fun c => le_max_left _ _))
    _ = ∫ c, fiberGaussianPolynomialPositive α lam γ c ∂fiberConfigurationMeasure u.val := htransfer.2
    _ ≤ C*α⁻¹^2 := hpoly.2

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Spatial.Analysis
open Spatial.Bosons

theorem centerLiftExtension_translationSlope_tendsto (s : ℝ) (hs : 0 < s) (α δ : ℝ)
    (hδ : δ ≤ collectiveCenterTubeRadius) {J : Type*} (B : HilbertBasis J ℂ OneBoson)
    (j : Fin 3) (u : (phononMomentum B j).domain) (hu : u.val ∈ centerTubeFockSpace α δ) :
    Tendsto (fun t : ℝ => (t:ℂ)⁻¹ •
      (translation (-(t • EuclideanSpace.single j (1:ℝ))) (centerLiftExtension s hs α u.val)-
        centerLiftExtension s hs α u.val)) (𝓝[≠] 0)
      (𝓝 ((-Complex.I) • centerLiftExtension s hs α (phononMomentum B j u))) := by
  have h := ((centerLiftExtension s hs α).continuous.tendsto
    ((-Complex.I) • phononMomentum B j u)).comp (phononTranslationSlope_tendsto B j u)
  simp only [map_smul] at h
  apply h.congr'
  apply Eventually.of_forall
  intro t
  change centerLiftExtension s hs α ((t:ℂ)⁻¹ •
    (fockTranslation B (t • EuclideanSpace.single j (1:ℝ)) u.val-u.val)) = _
  rw [map_smul,map_sub,centerLiftExtension_translation s hs α δ hδ B _ u.val hu]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis
open Spatial.Bosons

theorem centerLiftExtension_fourier_momentum (s : ℝ) (hs : 0 < s) (α δ : ℝ)
    (hδ : δ ≤ collectiveCenterTubeRadius) {J : Type*} (B : HilbertBasis J ℂ OneBoson)
    (j : Fin 3) (u : (phononMomentum B j).domain) (hu : u.val ∈ centerTubeFockSpace α δ) :
    (fun p : Spatial.EuclideanSpace3 => (-p j:ℂ) •
      physicalFourierUnitary (centerLiftExtension s hs α u.val) p) =ᵐ[volume]
      physicalFourierUnitary (centerLiftExtension s hs α (phononMomentum B j u)) := by
  exact electronTranslationSlope_fourier_product (H := BosonicFockSpace) j
    (centerLiftExtension s hs α u.val) (centerLiftExtension s hs α (phononMomentum B j u))
    (centerLiftExtension_translationSlope_tendsto s hs α δ hδ B j u hu)

theorem centerLiftExtension_momentum_modulus (s : ℝ) (hs : 0 < s) (α δ : ℝ)
    (hδ : δ ≤ collectiveCenterTubeRadius) {J : Type*} (B : HilbertBasis J ℂ OneBoson)
    (u : BosonicFockSpace) (hu : u ∈ centerTubeFockSpace α δ)
    (hP : ∀ j, u ∈ (phononMomentum B j).domain) :
    ∃ hJu : centerLiftExtension s hs α u ∈ freeMomentumModulus.domain,
      ‖freeMomentumModulus ⟨centerLiftExtension s hs α u,hJu⟩‖^2 =
        ∑ j : Fin 3, ‖phononMomentum B j ⟨u,hP j⟩‖^2 := by
  let U := centerLiftExtension s hs α u
  let w : Fin 3 → ElectronPhononSpace := fun j =>
    physicalFourierUnitary (centerLiftExtension s hs α (phononMomentum B j ⟨u,hP j⟩))
  obtain ⟨hFU,hnorm⟩ := coordinateMultiplier_modulus_graph (H := BosonicFockSpace) (physicalFourierUnitary U) w
    (fun j => centerLiftExtension_fourier_momentum s hs α δ hδ B j ⟨u,hP j⟩ hu)
  let M := realMultiplier (H := BosonicFockSpace) (fun p : Spatial.EuclideanSpace3 => ‖p‖) volume ⟨physicalFourierUnitary U,hFU⟩
  let v : ElectronPhononSpace := physicalFourierUnitary.symm M
  have hgraph : (U,v) ∈ freeMomentumModulus.graph := by
    apply physicalSectorMultiplier_graph_of_fullFourier (fun p => ‖p‖) U v
    change (physicalFourierUnitary U,physicalFourierUnitary (physicalFourierUnitary.symm M)) ∈ _
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (realMultiplier (H := BosonicFockSpace) (fun p : Spatial.EuclideanSpace3 => ‖p‖) volume).mem_graph
      ⟨physicalFourierUnitary U,hFU⟩
  have hJu := freeMomentumModulus.mem_domain_of_mem_graph hgraph
  refine ⟨hJu,?_⟩
  have hv : freeMomentumModulus ⟨U,hJu⟩=v :=
    freeMomentumModulus.mem_graph_snd_inj (freeMomentumModulus.mem_graph ⟨U,hJu⟩) hgraph rfl
  rw [hv]
  change ‖physicalFourierUnitary.symm M‖^2 = _
  rw [LinearIsometryEquiv.norm_map]
  calc
    _ = ∑ j : Fin 3, ‖w j‖^2 := hnorm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      change ‖physicalFourierUnitary (centerLiftExtension s hs α (phononMomentum B j ⟨u,hP j⟩))‖^2 = _
      rw [LinearIsometryEquiv.norm_map,LinearIsometry.norm_map]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis
open Spatial.Bosons

theorem centerLiftExtension_fullForm_mem (s : ℝ) (hs : 0 < s) (α δ : ℝ)
    (hδ : δ ≤ collectiveCenterTubeRadius) {J : Type*} (B : HilbertBasis J ℂ OneBoson)
    (u : (jointMomentumNumber B).domain) (hu : u.val ∈ centerTubeFockSpace α δ) :
    centerLiftExtension s hs α u.val ∈ freeFormOperator.domain := by
  have hjoint := (jointMomentumNumber_domain B u.val).mp u.property
  have hP : ∀ j, u.val ∈ (phononMomentum B j).domain :=
    (Submodule.mem_iInf _).mp hjoint.1
  obtain ⟨hJu,_⟩ := centerLiftExtension_momentum_modulus s hs α δ hδ B u.val hu hP
  obtain ⟨hJN,_⟩ := centerLiftExtension_numberPower_graph s hs α (1/2) ⟨u.val,hjoint.2⟩
  rw [freeForm_domain_intersection]
  exact ⟨hJu,hJN⟩

theorem centerGaussianLiftAlpha_fullForm_mem (α δ : ℝ) (hα : 0 < α)
    (hδ : δ ≤ centerLiftTubeRadius) {J : Type*} (B : HilbertBasis J ℂ OneBoson)
    (u : centerTubeFockSpace α δ) (hu : u.val ∈ (jointMomentumNumber B).domain) :
    centerGaussianLiftAlpha α hα δ u ∈ freeFormOperator.domain :=
  centerLiftExtension_fullForm_mem (centerLiftWidthSquared α) (centerLiftWidthSquared_pos α hα)
    α δ (hδ.trans centerLiftTubeRadius_le_full) B ⟨u.val,hu⟩ u.property

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem empirical_centered_shift_center {n : ℕ} (α δ : ℝ) (Y : Coordinates n)
    (hδ : δ ≤ centerLiftTubeRadius)
    (hY : Y ∈ empiricalCenterTube n (Real.toNNReal ((α^2)⁻¹)) δ) (q : Spatial.EuclideanSpace3) :
    collectiveCenter (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹))
      (fun i => Y i+(q-collectiveCenter (scaledEmpiricalConfigurationMeasure α Y)))) = q := by
  let ν := scaledEmpiricalConfigurationMeasure α Y
  have hν : ν ∈ collectiveCenterTube := by
    refine ⟨?_,lt_of_lt_of_le hY (hδ.trans centerLiftTubeRadius_le_full)⟩
    unfold ν scaledEmpiricalConfigurationMeasure
    infer_instance
  change collectiveCenter (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹))
    (fun i => Y i+(q-collectiveCenter ν)))=q
  rw [empiricalConfigurationMeasure_translation]
  change collectiveCenter (translatedProbabilityMeasure (q-collectiveCenter ν) ν)=q
  rw [collectiveCenter_translate ν hν]
  abel

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis
open Spatial.Bosons

theorem fiberKernel_lintegral_norm_sq (u : BosonicFockSpace) (n : ℕ) :
    (∫⁻ Y : Coordinates n, ENNReal.ofReal (‖SpatialInteraction.physicalSector n (u n) Y‖^2) ∂sectorMeasure n) =
      ENNReal.ofReal (‖u n‖^2) := by
  have hi := (Lp.memLp (SpatialInteraction.physicalSector n (u n))).integrable_norm_pow (p := 2) (by norm_num)
  have he := ofReal_integral_eq_lintegral_ofReal hi
    (ae_of_all (sectorMeasure n) (fun Y => sq_nonneg ‖SpatialInteraction.physicalSector n (u n) Y‖))
  rw [← he,← l2_norm_sq (𝕜 := ℂ) (SpatialInteraction.physicalSector n (u n))]
  exact congrArg (fun r : ℝ => ENNReal.ofReal (r^2)) ((SpatialInteraction.physicalSector n).norm_map (u n))

theorem fiberKernel_tsum_lintegral_norm_sq (u : BosonicFockSpace) :
    (∑' n, ∫⁻ Y : Coordinates n, ENNReal.ofReal (‖SpatialInteraction.physicalSector n (u n) Y‖^2) ∂sectorMeasure n) =
      ENNReal.ofReal (‖u‖^2) := by
  simp_rw [fiberKernel_lintegral_norm_sq]
  have hs : Summable (fun n => ‖u n‖^2) := (memℓp_two_iff_sq _).mp u.property
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => sq_nonneg ‖u n‖) hs,← lp_norm_sq u]

theorem centerLiftGaussian_radial_second_lintegral (s : ℝ) (hs : 0 < s) :
    (∫⁻ q : Spatial.EuclideanSpace3, ENNReal.ofReal (‖q‖^2*centerLiftGaussian s q^2)) =
      ENNReal.ofReal (3*s/2) := by
  have he := ofReal_integral_eq_lintegral_ofReal (centerLiftGaussian_radial_second s hs).1
    (ae_of_all (volume : Measure Spatial.EuclideanSpace3)
      (fun q => mul_nonneg (sq_nonneg ‖q‖) (sq_nonneg (centerLiftGaussian s q))))
  rw [(centerLiftGaussian_radial_second s hs).2] at he
  exact he.symm

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators ENNReal
namespace Spatial.Analysis
open Spatial.Bosons

def centerGaussianLiftCenterMomentDensity (s : ℝ) (hs : 0 < s) (α δ : ℝ)
    (u : centerTubeFockSpace α δ) (n : ℕ) (p : Spatial.EuclideanSpace3 × Coordinates n) : ℝ :=
  ‖collectiveCenter (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) p.2)‖^2 *
    ‖(physicalKernelProduct n).symm (jointConfigurationKernel (centerGaussianLift s hs α δ u) n) p‖^2

theorem measurable_centerGaussianLiftCenterMomentDensity (s : ℝ) (hs : 0 < s) (α δ : ℝ)
    (u : centerTubeFockSpace α δ) (n : ℕ) : Measurable (centerGaussianLiftCenterMomentDensity s hs α δ u n) := by
  exact (((measurable_canonicalEmpiricalCenter α n).comp measurable_snd).norm.pow_const 2).mul
    ((Lp.stronglyMeasurable ((physicalKernelProduct n).symm
      (jointConfigurationKernel (centerGaussianLift s hs α δ u) n))).norm.measurable.pow_const 2)

theorem centerGaussianLiftCenterMomentDensity_nonneg (s : ℝ) (hs : 0 < s) (α δ : ℝ)
    (u : centerTubeFockSpace α δ) (n : ℕ) (p : Spatial.EuclideanSpace3 × Coordinates n) :
    0 ≤ centerGaussianLiftCenterMomentDensity s hs α δ u n p := mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem centerGaussianLift_center_moment_lintegral (s : ℝ) (hs : 0 < s) (α δ : ℝ)
    (hδ : δ ≤ centerLiftTubeRadius) (u : centerTubeFockSpace α δ) :
    (∑' n, ∫⁻ p : Spatial.EuclideanSpace3 × Coordinates n,
      ENNReal.ofReal (centerGaussianLiftCenterMomentDensity s hs α δ u n p) ∂(volume.prod (sectorMeasure n))) =
      ENNReal.ofReal ((3*s/2)*‖u.val‖^2) := by
  let c := Real.toNNReal ((α^2)⁻¹)
  let A : Measure Spatial.EuclideanSpace3 → ℝ≥0∞ := fun ν => ENNReal.ofReal (‖collectiveCenter ν‖^2)
  have hA : ∀ n, Measurable (fun Y : Coordinates n => A (empiricalConfigurationMeasure c Y)) := by
    intro n
    exact ((measurable_canonicalEmpiricalCenter α n).norm.pow_const 2).ennreal_ofReal
  have hAvg := centerGaussianLift_nonnegative_observable_tonelli s hs α δ u A hA
  have hSector (n : ℕ) :
      (∫⁻ Z : Coordinates n, ∫⁻ q : Spatial.EuclideanSpace3,
        A (empiricalConfigurationMeasure c
          (fun i => Z i+(q-collectiveCenter (empiricalConfigurationMeasure c Z)))) *
        (ENNReal.ofReal (centerLiftGaussian s q^2)*
          ENNReal.ofReal (‖SpatialInteraction.physicalSector n (u.val n) Z‖^2)) ∂volume ∂sectorMeasure n) =
      ENNReal.ofReal (3*s/2)*(∫⁻ Z : Coordinates n,
        ENNReal.ofReal (‖SpatialInteraction.physicalSector n (u.val n) Z‖^2) ∂sectorMeasure n) := by
    have hAE : ∀ᵐ Z ∂sectorMeasure n,
        (∫⁻ q : Spatial.EuclideanSpace3,
          A (empiricalConfigurationMeasure c
            (fun i => Z i+(q-collectiveCenter (empiricalConfigurationMeasure c Z)))) *
          (ENNReal.ofReal (centerLiftGaussian s q^2)*
            ENNReal.ofReal (‖SpatialInteraction.physicalSector n (u.val n) Z‖^2))) =
        ∫⁻ q : Spatial.EuclideanSpace3, ENNReal.ofReal (‖q‖^2*centerLiftGaussian s q^2)*
          ENNReal.ofReal (‖SpatialInteraction.physicalSector n (u.val n) Z‖^2) := by
      filter_upwards [(mem_centerTubeFockSpace_iff_supported α δ u.val).mp u.property n] with Z hZ
      by_cases hY : Z ∈ empiricalCenterTube n c δ
      · apply lintegral_congr
        intro q
        have hCenter := empirical_centered_shift_center α δ Z hδ hY q
        change collectiveCenter (empiricalConfigurationMeasure c
          (fun i => Z i+(q-collectiveCenter (empiricalConfigurationMeasure c Z))))=q at hCenter
        change ENNReal.ofReal (‖collectiveCenter (empiricalConfigurationMeasure c
          (fun i => Z i+(q-collectiveCenter (empiricalConfigurationMeasure c Z))))‖^2)*
          (ENNReal.ofReal (centerLiftGaussian s q^2)*ENNReal.ofReal (‖SpatialInteraction.physicalSector n (u.val n) Z‖^2)) = _
        rw [hCenter,ENNReal.ofReal_mul (sq_nonneg ‖q‖)]
        simp only [mul_assoc]
      · have hz := hZ hY
        simp only [hz,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),ENNReal.ofReal_zero,mul_zero,lintegral_zero]
    calc
      _ = ∫⁻ Z : Coordinates n, ∫⁻ q : Spatial.EuclideanSpace3,
          ENNReal.ofReal (‖q‖^2*centerLiftGaussian s q^2)*
          ENNReal.ofReal (‖SpatialInteraction.physicalSector n (u.val n) Z‖^2) ∂volume ∂sectorMeasure n :=
        lintegral_congr_ae hAE
      _ = ∫⁻ Z : Coordinates n, ENNReal.ofReal (3*s/2)*
          ENNReal.ofReal (‖SpatialInteraction.physicalSector n (u.val n) Z‖^2) ∂sectorMeasure n := by
        apply lintegral_congr
        intro Z
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,centerLiftGaussian_radial_second_lintegral s hs]
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  calc
    _ = ∑' n, ∫⁻ p : Spatial.EuclideanSpace3 × Coordinates n,
        A (empiricalConfigurationMeasure c p.2)*ENNReal.ofReal
          (‖(physicalKernelProduct n).symm (jointConfigurationKernel (centerGaussianLift s hs α δ u) n) p‖^2)
          ∂(volume.prod (sectorMeasure n)) := by
      apply tsum_congr
      intro n
      apply lintegral_congr
      intro p
      exact ENNReal.ofReal_mul (sq_nonneg _)
    _ = _ := hAvg
    _ = ∑' n, ENNReal.ofReal (3*s/2)*(∫⁻ Z : Coordinates n,
        ENNReal.ofReal (‖SpatialInteraction.physicalSector n (u.val n) Z‖^2) ∂sectorMeasure n) := tsum_congr hSector
    _ = ENNReal.ofReal (3*s/2)*(∑' n, ∫⁻ Z : Coordinates n,
        ENNReal.ofReal (‖SpatialInteraction.physicalSector n (u.val n) Z‖^2) ∂sectorMeasure n) := ENNReal.tsum_mul_left
    _ = _ := by
      rw [fiberKernel_tsum_lintegral_norm_sq,ENNReal.ofReal_mul (by positivity : 0 ≤ 3*s/2)]

end Spatial.Analysis

end
end
