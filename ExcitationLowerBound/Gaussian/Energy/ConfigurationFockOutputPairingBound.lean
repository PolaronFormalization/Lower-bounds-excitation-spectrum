import ExcitationLowerBound.Center.Partition.LpTranslationDifferences
import ExcitationLowerBound.Gaussian.Energy.CenterLiftGaussianOverlap
import ExcitationLowerBound.Gaussian.Energy.GaussianLiftScoreMajorantNorm
import ExcitationLowerBound.Gaussian.Energy.SobolevInverseRadiusIntegrability
import ExcitationLowerBound.Gaussian.Kernel.GaussianAveraging
import ExcitationLowerBound.Ground.Displacement.RealGaussianMomentRatios
import ExcitationLowerBound.Tube.Partition.FiberDensityPartitionCutoff
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Fourier.Multipliers

/-!
# Configuration Fock Output Pairing Bound
-/

section

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Spatial.Analysis
open Spatial.Bosons

/-- The actual lifted Born law remains in the same empirical orbit tube,
proved from original-law averaging and translation covariance. -/
theorem centerGaussianLiftBorn_ae_centerTube (s : ℝ) (hs : 0 < s) (α δ : ℝ)
    (u : centerTubeFockSpace α δ) :
    ∀ᵐ c ∂jointConfigurationMeasure (centerGaussianLift s hs α δ u),
      c.2 ∈ empiricalCenterTube c.1 (Real.toNNReal ((α^2)⁻¹)) δ := by
  let S : Set JointConfiguration := {c | c.2 ∈ empiricalCenterTube c.1 (Real.toNNReal ((α^2)⁻¹)) δ}
  have hS : MeasurableSet S := by
    change MeasurableSet {c : JointConfiguration |
      empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c < δ}
    exact measurableSet_lt (empiricalOrbitDistance_measurable α (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) measurable_const
  let f : JointConfiguration → ℝ≥0∞ := Sᶜ.indicator 1
  have hf : Measurable f := measurable_const.indicator hS.compl
  have hzero : (∫⁻ c, f c ∂jointConfigurationMeasure (centerGaussianLift s hs α δ u))=0 := by
    rw [gaussianLiftBorn_lintegral_average s hs α δ u f hf]
    calc
      _ = ∫⁻ c : JointConfiguration, (0:ℝ≥0∞) ∂fiberConfigurationMeasure u.val := by
        apply lintegral_congr_ae
        filter_upwards [fiberConfigurationMeasure_ae_centerTube α δ u.val u.property] with c hc
        change (∫⁻ q : Spatial.EuclideanSpace3,
          f ⟨c.1,fun i => c.2 i+(q-collectiveCenter
            (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) c.2))⟩ *
            ENNReal.ofReal (centerLiftGaussian s q^2))=0
        calc
          _ = ∫⁻ q : Spatial.EuclideanSpace3, (0:ℝ≥0∞) := by
            apply lintegral_congr
            intro q
            have ht : (⟨c.1,fun i => c.2 i+(q-collectiveCenter
                (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) c.2))⟩ : JointConfiguration) ∈ S :=
              (empiricalCenterTube_translation (Real.toNNReal ((α^2)⁻¹)) δ c.2 _).mpr hc
            have hn : (⟨c.1,fun i => c.2 i+(q-collectiveCenter
                (empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) c.2))⟩ : JointConfiguration) ∉ Sᶜ := fun hnot => hnot ht
            dsimp only [f]
            rw [Set.indicator_of_notMem hn,zero_mul]
          _ = 0 := lintegral_zero
      _ = 0 := lintegral_zero
  rw [ae_iff]
  change jointConfigurationMeasure (centerGaussianLift s hs α δ u) Sᶜ=0
  rw [← lintegral_indicator_one hS.compl]
  exact hzero

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Spatial.Analysis
open Spatial.Bosons

/-- An almost-sure event for the original Born law is support of the actual
original Bochner/physical-sector kernels. The electron null set is derived. -/
theorem unshiftedBorn_ae_physicalSupport (U : ElectronPhononSpace)
    (S : Set JointConfiguration) (hS : MeasurableSet S)
    (hborn : ∀ᵐ c ∂jointConfigurationMeasure U, c ∈ S) :
    ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), ∀ n,
      ∀ᵐ Y ∂sectorMeasure n, (⟨n,Y⟩ : JointConfiguration) ∉ S →
        SpatialInteraction.physicalSector n (U x n) Y=0 := by
  let f : JointConfiguration → ℝ≥0∞ := Sᶜ.indicator 1
  have hf : Measurable f := measurable_const.indicator hS.compl
  have hzero : (∫⁻ c, f c ∂jointConfigurationMeasure U)=0 := by
    calc
      _ = ∫⁻ c : JointConfiguration, (0:ℝ≥0∞) ∂jointConfigurationMeasure U := by
        apply lintegral_congr_ae
        filter_upwards [hborn] with c hc
        have hnot : c ∉ Sᶜ := fun hnot => hnot hc
        exact Set.indicator_of_notMem hnot _
      _ = 0 := lintegral_zero
  rw [jointConfigurationMeasure_lintegral_joint U f hf] at hzero
  apply ae_all_iff.mpr
  intro n
  have hn : (∫⁻ p : Spatial.EuclideanSpace3 × Coordinates n,
      f ⟨n,p.2⟩*ENNReal.ofReal (‖(physicalKernelProduct n).symm (jointConfigurationKernel U n) p‖^2)
      ∂(volume.prod (sectorMeasure n)))=0 := (tsum_eq_zero_iff.mp hzero) n
  have hm : Measurable (fun p : Spatial.EuclideanSpace3 × Coordinates n =>
      f ⟨n,p.2⟩*ENNReal.ofReal (‖(physicalKernelProduct n).symm (jointConfigurationKernel U n) p‖^2)) :=
    ((hf.comp (jointConfiguration_sigmaMk_measurable n)).comp measurable_snd).mul
      (((Lp.stronglyMeasurable ((physicalKernelProduct n).symm (jointConfigurationKernel U n))).norm.measurable.pow_const 2).ennreal_ofReal)
  have ha := (lintegral_eq_zero_iff hm).mp hn
  have hkernel : ∀ᵐ p : Spatial.EuclideanSpace3 × Coordinates n ∂volume.prod (sectorMeasure n),
      (⟨n,p.2⟩ : JointConfiguration) ∉ S →
      (physicalKernelProduct n).symm (jointConfigurationKernel U n) p=0 := by
    filter_upwards [ha] with p hp
    intro hnot
    have hmem : (⟨n,p.2⟩ : JointConfiguration) ∈ Sᶜ := hnot
    dsimp only [f,Pi.zero_apply] at hp
    rw [Set.indicator_of_mem hmem,Pi.one_apply,one_mul] at hp
    have hs : ‖(physicalKernelProduct n).symm (jointConfigurationKernel U n) p‖^2=0 :=
      le_antisymm (ENNReal.ofReal_eq_zero.mp hp) (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hs)
  filter_upwards [Measure.ae_ae_of_ae_prod hkernel,jointConfigurationKernel_sections U n] with x hx hsection
  filter_upwards [hx,hsection] with Y hY hsec
  intro hnot
  exact hsec.symm.trans (hY hnot)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- A bounded original configuration multiplier gives the actual output
majorant for every physical sector, including vacuum and correlated states. -/
theorem unshiftedPhysicalMultiplier_outputMajorant
    (b : ∀ n, Coordinates n → ℝ) (hm : ∀ n, Measurable (b n)) (L : ℝ) (hL : 0 ≤ L)
    (hb : ∀ n Y, |b n Y| ≤ L) (hpos : ∀ n Y, 0 ≤ b n Y)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, b n (fun i => Y (τ i))=b n Y)
    (C : ℝ) (hC : 0 ≤ C) (U : ElectronPhononSpace) (S : Set JointConfiguration)
    (hsupport : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), ∀ n,
      ∀ᵐ Y ∂sectorMeasure n, (⟨n,Y⟩ : JointConfiguration) ∉ S → SpatialInteraction.physicalSector n (U x n) Y=0)
    (m : ∀ n, Coordinates (n+1) → ℂ)
    (hbound : ∀ n Y, (⟨n,Y⟩ : JointConfiguration) ∈ S → ∀ y : Spatial.EuclideanSpace3,
      ‖m n ((splitCoordinates n 0).symm (y,Y))‖ ≤ C*b n Y) :
    let Q := (C:ℂ) • (SpatialInteraction.boundedFockAction b hm L hL hb hp).compLp U
    ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), ∀ n,
      ∀ᵐ p : Coordinates n × Spatial.EuclideanSpace3 ∂(sectorMeasure n).prod volume,
      ‖m n ((splitCoordinates n 0).symm (p.2,p.1))‖*‖SpatialInteraction.physicalSector n (U x n) p.1‖ ≤
        ‖SpatialInteraction.physicalSector n (Q x n) p.1‖ := by
  let T := SpatialInteraction.boundedFockAction b hm L hL hb hp
  let Q := (C:ℂ) • T.compLp U
  filter_upwards [hsupport,T.coeFn_compLp U,Lp.coeFn_smul (C:ℂ) (T.compLp U)] with x hs hT hQ
  have hQx : Q x=(C:ℂ) • T (U x) := by
    change ((C:ℂ) • T.compLp U) x = _
    rw [hQ]
    dsimp only [Pi.smul_apply]
    rw [hT]
  intro n
  have hQclass : SpatialInteraction.physicalSector n (Q x n)=(C:ℂ) • SpatialInteraction.physicalSector n (T (U x) n) := by
    rw [hQx,lp.coeFn_smul,Pi.smul_apply,map_smul]
  have hkernel : ∀ᵐ Y ∂sectorMeasure n,
      ‖SpatialInteraction.physicalSector n (Q x n) Y‖=C*b n Y*‖SpatialInteraction.physicalSector n (U x n) Y‖ := by
    filter_upwards [SpatialInteraction.boundedFockAction_ae b hm L hL hb hp (U x) n,
      Lp.coeFn_smul (C:ℂ) (SpatialInteraction.physicalSector n (T (U x) n))] with Y hB hmul
    rw [hQclass,hmul]
    dsimp only [Pi.smul_apply] at hB ⊢
    rw [← hB,norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg hC,abs_of_nonneg (hpos n Y)]
    ring
  have hsupportPair := (Measure.quasiMeasurePreserving_fst (μ := sectorMeasure n)
    (ν := (volume : Measure Spatial.EuclideanSpace3))).ae (hs n)
  have hkernelPair := (Measure.quasiMeasurePreserving_fst (μ := sectorMeasure n)
    (ν := (volume : Measure Spatial.EuclideanSpace3))).ae hkernel
  filter_upwards [hsupportPair,hkernelPair] with p hsY hqY
  rw [hqY]
  by_cases hmem : (⟨n,p.1⟩ : JointConfiguration) ∈ S
  · exact mul_le_mul_of_nonneg_right (hbound n p.1 hmem p.2) (norm_nonneg _)
  · rw [hsY hmem,norm_zero,mul_zero,mul_zero]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- The literal score-minus-|f|² coefficient is controlled on actual lifted
physical kernels by an original bounded configuration multiplier. -/
theorem exists_gaussianLift_scoreDifference_outputMajorant :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℝ) (hs : 0 < s) (α δ : ℝ), δ ≤ centerLiftTubeRadius →
      ∀ u : centerTubeFockSpace α δ,
      let U := centerGaussianLift s hs α δ u
      let Q := (C:ℂ) • (centerScoreReplacementMultiplier α).compLp U
      ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), ∀ n,
      ∀ᵐ p : Coordinates n × Spatial.EuclideanSpace3 ∂(sectorMeasure n).prod volume,
        ‖gaussianLiftScoreDifferenceWeight α n ((splitCoordinates n 0).symm (p.2,p.1))‖*
          ‖SpatialInteraction.physicalSector n (U x n) p.1‖ ≤ ‖SpatialInteraction.physicalSector n (Q x n) p.1‖ := by
  obtain ⟨C,hC,hbound⟩ := exists_gaussianLiftScoreDifferenceWeight_majorant
  refine ⟨C,hC,?_⟩
  intro s hs α δ hδ u
  let U := centerGaussianLift s hs α δ u
  let S : Set JointConfiguration := {c | c.2 ∈ empiricalCenterTube c.1 (Real.toNNReal ((α^2)⁻¹)) δ}
  have hS : MeasurableSet S := by
    change MeasurableSet {c : JointConfiguration |
      empiricalOrbitDistance α (fieldDensityMeasure StrongCoupling.Pekar.centeredField) c < δ}
    exact measurableSet_lt (empiricalOrbitDistance_measurable α (fieldDensityMeasure StrongCoupling.Pekar.centeredField)) measurable_const
  have hborn : ∀ᵐ c ∂jointConfigurationMeasure U, c ∈ S := centerGaussianLiftBorn_ae_centerTube s hs α δ u
  have hsupport := unshiftedBorn_ae_physicalSupport U S hS hborn
  have hp : ∀ n Y, (⟨n,Y⟩ : JointConfiguration) ∈ S → ∀ y : Spatial.EuclideanSpace3,
      ‖gaussianLiftScoreDifferenceWeight α n ((splitCoordinates n 0).symm (y,Y))‖ ≤
        C*centerScoreReplacementMajorant α n Y := by
    intro n Y hY y
    have hδ' : δ ≤ collectiveCenterWorkingRadius/4 := hδ.trans centerLiftTubeRadius_lt_working_quarter.le
    exact hbound α n Y (lt_of_lt_of_le hY hδ') y
  exact unshiftedPhysicalMultiplier_outputMajorant (centerScoreReplacementMajorant α)
    (centerScoreReplacementMajorant_measurable α) 1 zero_le_one
    (centerScoreReplacementMajorant_bound α) (centerScoreReplacementMajorant_nonneg α)
    (centerScoreReplacementMajorant_permutation α) C hC.le U S hsupport
    (gaussianLiftScoreDifferenceWeight α) hp

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

/-- A pointwise majorant on the output side gives the source L2 pairing
bound, with actual quotient norms and integrability checked beforehand. -/
theorem norm_integral_le_output_L2_product {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (F : X → ℂ) (a : X → ℝ) (b : X → ℂ)
    (hF : Integrable F μ) (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (hpos : ∀ x, 0 ≤ a x) (hbound : ∀ᵐ x ∂μ, ‖F x‖ ≤ a x*‖b x‖) :
    ‖∫ x, F x ∂μ‖ ≤ ‖ha.toLp a‖*‖hb.toLp b‖ := by
  have hmajor : Integrable (fun x => a x*‖b x‖) μ := ha.integrable_mul hb.norm
  exact (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hF.norm hmajor hbound).trans
      (integral_nonnegative_mul_norm_le_L2 ha hb hpos))

/-- Actual L2 representatives may serve directly as the two pairing majorants. -/
theorem norm_integral_le_L2_class_product {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (F : X → ℂ) (hF : Integrable F μ) (q r : Lp ℂ 2 μ)
    (hbound : ∀ᵐ x ∂μ, ‖F x‖ ≤ ‖q x‖*‖r x‖) :
    ‖∫ x, F x ∂μ‖ ≤ ‖q‖*‖r‖ := by
  have h := norm_integral_le_output_L2_product F (fun x => ‖q x‖) r hF
    (Lp.memLp q).norm (Lp.memLp r) (fun x => norm_nonneg _) hbound
  have hq := Lp.norm_toLp (fun x => ‖q x‖) (Lp.memLp q).norm
  rw [eLpNorm_norm _ (Lp.aestronglyMeasurable q),← Lp.norm_def] at hq
  have hr : ‖(Lp.memLp r).toLp r‖ = ‖r‖ := congrArg norm (Lp.toLp_coeFn r (Lp.memLp r))
  exact h.trans_eq (by rw [hq,hr])

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- Source low-frequency Cauchy--Schwarz for the original sector contraction,
allowing an L2 output majorant instead of a uniform coefficient bound. -/
theorem configurationWeightedSector_pairing_le_output
    (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
    (r : ℝ) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
      m n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m n K)
    (g : OneBoson) (n : ℕ) (u : Sector n) (v : Sector (n+1)) (q : AmbientSector n)
    (houtput : ∀ᵐ p : Coordinates n × Spatial.EuclideanSpace3 ∂(sectorMeasure n).prod volume,
      ‖m n ((splitCoordinates n 0).symm (p.2,p.1))‖*‖SpatialInteraction.physicalSector n u p.1‖ ≤ ‖q p.1‖) :
    ‖inner ℂ u (configurationWeightedSectorAnnihilation m hm hb hp g n v)‖ ≤
      Real.sqrt (n+1 : ℕ)*‖q‖*‖g‖*‖v‖ := by
  let μ := (sectorMeasure n).prod (volume : Measure Spatial.EuclideanSpace3)
  let ρ := fun p : Coordinates n × Spatial.EuclideanSpace3 => (splitCoordinates n 0).symm (p.2,p.1)
  have hρ : MeasurePreserving ρ μ (sectorMeasure (n+1)) :=
    (splitCoordinates_inverse_preserving n 0).comp Measure.measurePreserving_swap
  let Q := productFunction (sectorMeasure n) (volume : Measure Spatial.EuclideanSpace3) q g
  let V := Lp.compMeasurePreserving ρ hρ (SpatialInteraction.physicalSector (n+1) v)
  let F := fun p : Coordinates n × Spatial.EuclideanSpace3 =>
    m n (ρ p)*configurationSectorPairKernel g n u v p
  have hF : Integrable F μ := configurationSectorWeightedPairKernel_integrable m hm r hb g n u v
  have hpoint : ∀ᵐ p ∂μ, ‖F p‖ ≤ ‖Q p‖*‖V p‖ := by
    filter_upwards [houtput,productFunction_ae (sectorMeasure n) (volume : Measure Spatial.EuclideanSpace3) q g,
      Lp.coeFn_compMeasurePreserving (SpatialInteraction.physicalSector (n+1) v) hρ] with p hout hQ hV
    change ‖m n (ρ p)*configurationSectorPairKernel g n u v p‖ ≤ _
    rw [hQ,hV]
    simp only [configurationSectorPairKernel,norm_mul,norm_star,norm_smul]
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hout (norm_nonneg (g p.2)))
      (norm_nonneg (SpatialInteraction.physicalSector (n+1) v (ρ p)))
    convert h using 1 <;> dsimp only [Function.comp_apply,ρ]; ring
  have hpair := norm_integral_le_L2_class_product F hF Q V hpoint
  have hQ : ‖Q‖=‖q‖*‖g‖ := productFunction_norm _ _ q g
  have hV : ‖V‖=‖v‖ := (Lp.norm_compMeasurePreserving _ hρ).trans ((SpatialInteraction.physicalSector (n+1)).norm_map v)
  rw [hQ,hV] at hpair
  rw [configurationWeightedSectorAnnihilation_pairing_integral m hm r hb hp g n u v,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left hpair (Real.sqrt_nonneg _)).trans_eq (by ring)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- Finite Cauchy--Schwarz on the original Fock coordinates, with the upper
index shifted by one as required by annihilation. -/
theorem fock_sum_norm_mul_succ_le (q w : BosonicFockSpace) (N : ℕ) :
    (∑ n ∈ Finset.range N, ‖q n‖*‖w (n+1)‖) ≤ ‖q‖*‖w‖ := by
  have hq := (memℓp_two_iff_sq _).mp q.property
  have hw := (memℓp_two_iff_sq _).mp w.property
  have hws : Summable (fun n => ‖w (n+1)‖^2) := (summable_nat_add_iff 1).mpr hw
  have hqs : (∑ n ∈ Finset.range N, ‖q n‖^2) ≤ ‖q‖^2 := by
    rw [lp_norm_sq]
    exact hq.sum_le_tsum (Finset.range N) (fun n _ => sq_nonneg _)
  have hws' : (∑ n ∈ Finset.range N, ‖w (n+1)‖^2) ≤ ‖w‖^2 := by
    apply (hws.sum_le_tsum (Finset.range N) (fun n _ => sq_nonneg _)).trans
    rw [lp_norm_sq,hw.tsum_eq_zero_add]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hQ : Real.sqrt (∑ n ∈ Finset.range N, ‖q n‖^2) ≤ ‖q‖ := by
    simpa only [Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)] using Real.sqrt_le_sqrt hqs
  have hW : Real.sqrt (∑ n ∈ Finset.range N, ‖w (n+1)‖^2) ≤ ‖w‖ := by
    simpa only [Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)] using Real.sqrt_le_sqrt hws'
  exact (Real.sum_mul_le_sqrt_mul_sqrt (Finset.range N) (fun n => ‖q n‖) (fun n => ‖w (n+1)‖)).trans
    (mul_le_mul hQ hW (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Output-side source bound for the actual finite-cutoff Fock pairing,
including every sqrt(n+1) and the original number-half action. -/
theorem configurationWeightedFock_pairing_le_output
    (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
    (r : ℝ) (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
      m n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m n K)
    (g : OneBoson) (u : PhononNumberFormGraph) (q : BosonicFockSpace) (N : ℕ)
    (hcut : cutoff Sector N (numberDomainEmbedding (1/2) (by norm_num) u)=numberDomainEmbedding (1/2) (by norm_num) u)
    (houtput : ∀ n, ∀ᵐ p : Coordinates n × Spatial.EuclideanSpace3 ∂(sectorMeasure n).prod volume,
      ‖m n ((splitCoordinates n 0).symm (p.2,p.1))‖*
        ‖SpatialInteraction.physicalSector n (numberDomainEmbedding (1/2) (by norm_num) u n) p.1‖ ≤
        ‖SpatialInteraction.physicalSector n (q n) p.1‖) :
    ‖inner ℂ (numberDomainEmbedding (1/2) (by norm_num) u)
      (configurationWeightedAnnihilationHalfMap m hm hr hb hp g u)‖ ≤
      ‖g‖*‖q‖*‖numberPower Sector (1/2) (numberHalfWeightedInput u)‖ := by
  let U := numberDomainEmbedding (1/2) (by norm_num) u
  let W := numberPower Sector (1/2) (numberHalfWeightedInput u)
  have hW (n : ℕ) : ‖W (n+1)‖=Real.sqrt (n+1 : ℕ)*‖U (n+1)‖ := by
    change ‖(numberPowerCoefficient (1/2) (n+1):ℂ) • U (n+1)‖ = _
    rw [rootNumberCoefficient,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [configurationWeightedAnnihilation_pairing_cutoff m hm r hr hb hp g u N hcut]
  calc
    _ ≤ ∑ n ∈ Finset.range N,
        ‖inner ℂ (U n) (configurationWeightedSectorAnnihilation m hm hb hp g n (U (n+1)))‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.range N, ‖g‖*(‖q n‖*‖W (n+1)‖) := by
      apply Finset.sum_le_sum
      intro n _
      have h := configurationWeightedSector_pairing_le_output m hm r hb hp g n (U n) (U (n+1))
        (SpatialInteraction.physicalSector n (q n)) (houtput n)
      rw [(SpatialInteraction.physicalSector n).norm_map] at h
      exact h.trans_eq (by rw [hW]; ring)
    _ = ‖g‖*(∑ n ∈ Finset.range N, ‖q n‖*‖W (n+1)‖) := (Finset.mul_sum _ _ _).symm
    _ ≤ ‖g‖*(‖q‖*‖W‖) := mul_le_mul_of_nonneg_left (fock_sum_norm_mul_succ_le q W N) (norm_nonneg _)
    _ = _ := by ring

end Spatial.Analysis

end
end
