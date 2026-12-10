import ExcitationLowerBound.Envelope.BroadEnvelopeLowerTransfer
import ExcitationLowerBound.Envelope.ConfigurationFullFieldSlices
import ExcitationLowerBound.Gaussian.Energy.ConfigurationFockOutputPairingBound
import ExcitationLowerBound.Gaussian.Energy.ExpNegativeQuadraticRemainder
import ExcitationLowerBound.Gaussian.Energy.GaussianLiftScoreMajorantNorm
import ExcitationLowerBound.Gaussian.Energy.GaussianLiftSingularLimit
import ExcitationLowerBound.Ground.Displacement.NumberProfileConstantFieldLocalization
import ExcitationLowerBound.Tube.Partition.PhysicalFiberGraphWindowBound
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Classical.Functional.Basic
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Analysis.BoundedMultiplierCongruence
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Energy.ConfigurationWeightedFieldTranslations

/-!
# Configuration Weight Linear Combination
-/

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- Source output-side low-frequency estimate for the original full-space
annihilation form, with a genuine original physical L2 output majorant. -/
theorem weightedFullAnnihilationForm_pairing_le_output
    (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
    (r : ℝ) (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
      m n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m n K)
    (g : OneBoson) (u : FreeFormDomain) (q : ElectronPhononSpace) (N : ℕ)
    (hcut : (cutoff Sector N).compLp u.val=u.val)
    (houtput : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3), ∀ n,
      ∀ᵐ p : Coordinates n × Spatial.EuclideanSpace3 ∂(sectorMeasure n).prod volume,
      ‖m n ((splitCoordinates n 0).symm (p.2,p.1))‖*‖SpatialInteraction.physicalSector n (u.val x n) p.1‖ ≤
        ‖SpatialInteraction.physicalSector n (q x n) p.1‖) :
    ‖weightedFullAnnihilationForm m hm hr hb hp g u u‖ ≤ ‖g‖*‖q‖*‖freeFormNumberMap u‖ := by
  let G := unshiftedNumberGraphFamily u
  let F := fun x : Spatial.EuclideanSpace3 =>
    inner ℂ (numberDomainEmbedding (1/2) (by norm_num) (G x))
      (configurationWeightedAnnihilationHalfMap m hm hr hb hp (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) (G x))
  have hs := weightedFullAnnihilationForm_slices m hm hr hb hp g u
  have hc := (cutoff Sector N).coeFn_compLp u.val
  rw [hcut] at hc
  have hpoint : ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ‖F x‖ ≤ ‖g‖*(‖q x‖*‖G x‖) := by
    filter_upwards [unshiftedNumberGraphFamily_embedding_ae u,hc,houtput] with x hx hcx hout
    have hN : cutoff Sector N (numberDomainEmbedding (1/2) (by norm_num) (G x))=
        numberDomainEmbedding (1/2) (by norm_num) (G x) := by rw [hx]; exact hcx.symm
    have ho : ∀ n, ∀ᵐ p : Coordinates n × Spatial.EuclideanSpace3 ∂(sectorMeasure n).prod volume,
        ‖m n ((splitCoordinates n 0).symm (p.2,p.1))‖*
          ‖SpatialInteraction.physicalSector n (numberDomainEmbedding (1/2) (by norm_num) (G x) n) p.1‖ ≤
          ‖SpatialInteraction.physicalSector n (q x n) p.1‖ := by
      rw [hx]
      exact hout
    have h := configurationWeightedFock_pairing_le_output m hm r hr hb hp (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) (G x) (q x) N hN ho
    rw [(StrongCoupling.Analysis.Sobolev.lpTranslation 2 x).norm_map] at h
    have hnum : ‖numberPower Sector (1/2) (numberHalfWeightedInput (G x))‖ ≤ ‖G x‖ := numberHalfLinear_norm (G x)
    exact h.trans ((mul_le_mul_of_nonneg_left hnum (mul_nonneg (norm_nonneg g) (norm_nonneg (q x)))).trans_eq (by ring))
  have hmajor : Integrable (fun x => ‖g‖*(‖q x‖*‖G x‖)) volume :=
    ((Lp.memLp q).norm.integrable_mul (Lp.memLp G).norm).const_mul ‖g‖
  have hG : ‖G‖=‖freeFormNumberMap u‖ := (numberGraphBochnerUnitary volume Sector (1/2) (by norm_num)).symm.norm_map _
  rw [hs.2]
  calc
    _ ≤ ∫ x, ‖F x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖g‖*(‖q x‖*‖G x‖) := integral_mono_ae hs.1.norm hmajor hpoint
    _ = ‖g‖*(∫ x, ‖q x‖*‖G x‖) := integral_const_mul _ _
    _ ≤ ‖g‖*(‖q‖*‖G‖) := mul_le_mul_of_nonneg_left (integral_L2_norm_mul_norm_le q G) (norm_nonneg _)
    _ = _ := by rw [hG]; ring

end Spatial.Analysis

end
end

section

noncomputable section
namespace Spatial.Analysis
open Spatial.Bosons

/-- The actual lift inherits the original fiber energy-window graph bound,
including its scaled original number graph. -/
theorem gaussianLift_alphaGraph_window_bound {J : Type*} (B : HilbertBasis J ℂ OneBoson)
    (D α δ : ℝ) (ha : 1 ≤ α) (hδ : δ ≤ centerLiftTubeRadius)
    (u : centerTubeFockSpace α δ) (hu : u.val ∈ (jointMomentumNumber B).domain)
    (hunit : ‖u.val‖=1)
    (henergy : (zeroMomentumPhysicalForm B α ha ⟨u.val,hu⟩ ⟨u.val,hu⟩).re ≤ D) :
    let Ψ := gaussianLiftFormInput B α δ (lt_of_lt_of_le zero_lt_one ha) hδ u hu
    let V := alphaFullFormGraphMap α (by linarith) Ψ
    ‖V‖^2 ≤ physicalFiberGraphWindowConstant B D ∧
      α⁻¹*‖freeFormNumberMap Ψ‖ ≤ Real.sqrt (physicalFiberGraphWindowConstant B D) := by
  let Ψ := gaussianLiftFormInput B α δ (lt_of_lt_of_le zero_lt_one ha) hδ u hu
  let V := alphaFullFormGraphMap α (by linarith) Ψ
  have hV : ‖V‖^2 ≤ physicalFiberGraphWindowConstant B D :=
    (gaussianLift_alphaGraph_norm_sq B α δ ha hδ u hu).le.trans
      (physicalFiberGraph_window_bound B D α ha ⟨u.val,hu⟩ hunit henergy)
  have hn := alphaFullNumberMap_scaled_bound α ha V
  have he : alphaFullNumberMap α ha V=freeFormNumberMap Ψ := by
    change freeFormNumberMap (alphaFullToFreeForm α ha V)=_
    rw [alphaFullToFreeForm_graphMap]
  rw [he] at hn
  have hnorm := Real.sqrt_le_sqrt hV
  rw [Real.sqrt_sq (norm_nonneg V)] at hnorm
  exact ⟨hV,hn.trans hnorm⟩

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Source low-frequency score replacement on the actual original lift.
The estimate is uniform in every finite L2 smearing before choosing its cutoff. -/
theorem exists_gaussianLift_scoreLowFrequency {J : Type*} (B : HilbertBasis J ℂ OneBoson) (D₀ : ℝ) :
    ∃ ε A C : ℝ, 0 < ε ∧ ε ≤ centerLiftTubeRadius ∧ 1 ≤ A ∧ 0 < C ∧
      ∀ (α δ : ℝ) (ha : 1 ≤ α), A ≤ α → (hδ : δ ≤ centerLiftTubeRadius) → δ ≤ ε →
      ∀ (u : centerTubeFockSpace α δ) (hu : u.val ∈ (jointMomentumNumber B).domain),
      ‖u.val‖=1 →
      (zeroMomentumPhysicalForm B α ha ⟨u.val,hu⟩ ⟨u.val,hu⟩).re ≤ StrongCoupling.Pekar.massEnergy 1+D₀*α⁻¹^2 →
      ∀ g : OneBoson,
      let Ψ := gaussianLiftFormInput B α δ (lt_of_lt_of_le zero_lt_one ha) hδ u hu
      let V := alphaFullFormGraphMap α (by linarith) Ψ
      ‖weightedFullAlphaAnnihilationForm (gaussianLiftScoreDifferenceWeight α)
        (gaussianLiftScoreDifferenceWeight_measurable α) gaussianLiftScoreDifferenceBound_nonneg
        (fun n => ae_of_all _ (gaussianLiftScoreDifferenceWeight_bound α n))
        (gaussianLiftScoreDifferenceWeight_permutation α) α ha g V V‖ ≤ C*‖g‖*α^(-(1:ℝ)/29) := by
  obtain ⟨ε,A,H,hε,hεtube,hA,hH,hmajorant⟩ := exists_gaussianLift_scoreMajorant_norm B D₀
  obtain ⟨K,hK,houtput⟩ := exists_gaussianLift_scoreDifference_outputMajorant
  let D := StrongCoupling.Pekar.massEnergy 1+|D₀|
  let M := physicalFiberGraphWindowConstant B D
  have hM : 0 < M := physicalFiberGraphWindowConstant_pos B D
  refine ⟨ε,A,K*H*Real.sqrt M,hε,hεtube,hA,mul_pos (mul_pos hK hH) (Real.sqrt_pos.mpr hM),?_⟩
  intro α δ ha hα hδ hδε u hu hunit henergy g
  let Ψ := gaussianLiftFormInput B α δ (lt_of_lt_of_le zero_lt_one ha) hδ u hu
  let V := alphaFullFormGraphMap α (by linarith) Ψ
  let Q := (K:ℂ) • (centerScoreReplacementMultiplier α).compLp Ψ.val
  have hinv : 0 ≤ α⁻¹ := inv_nonneg.mpr (by linarith)
  have hinv2 : α⁻¹^2 ≤ 1 := pow_le_one₀ hinv (inv_le_one_of_one_le₀ ha)
  have hD₀ : D₀*α⁻¹^2 ≤ |D₀| := by
    calc
      _ ≤ |D₀| *α⁻¹^2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ |D₀| *1 := mul_le_mul_of_nonneg_left hinv2 (abs_nonneg _)
      _ = _ := mul_one _
  have hwindow : (zeroMomentumPhysicalForm B α ha ⟨u.val,hu⟩ ⟨u.val,hu⟩).re ≤ D := by
    dsimp only [D]
    linarith only [henergy,hD₀]
  have hN := (gaussianLift_alphaGraph_window_bound B D α δ ha hδ u hu hunit hwindow).2
  have hQ : ‖Q‖ ≤ K*H*α^(-(1:ℝ)/29) := by
    change ‖(K:ℂ) • (centerScoreReplacementMultiplier α).compLp Ψ.val‖ ≤ _
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hK]
    exact (mul_le_mul_of_nonneg_left (hmajorant α δ ha hα hδ hδε u hu hunit henergy) hK.le).trans_eq (by ring)
  let N := ⌊(‖StrongCoupling.Pekar.centeredField‖^2+centerLiftTubeRadius)*α^2⌋₊
  have hcut : (cutoff Sector N).compLp Ψ.val=Ψ.val := centerGaussianLiftAlpha_fixed_cutoff α δ (lt_of_lt_of_le zero_lt_one ha) hδ u
  have ho := houtput (centerLiftWidthSquared α) (centerLiftWidthSquared_pos α (lt_of_lt_of_le zero_lt_one ha)) α δ hδ u
  have hF := weightedFullAnnihilationForm_pairing_le_output (gaussianLiftScoreDifferenceWeight α)
    (gaussianLiftScoreDifferenceWeight_measurable α) gaussianLiftScoreDifferenceBound gaussianLiftScoreDifferenceBound_nonneg
    (fun n => ae_of_all _ (gaussianLiftScoreDifferenceWeight_bound α n))
    (gaussianLiftScoreDifferenceWeight_permutation α) g Ψ Q N hcut ho
  have he : weightedFullAlphaAnnihilationForm (gaussianLiftScoreDifferenceWeight α)
      (gaussianLiftScoreDifferenceWeight_measurable α) gaussianLiftScoreDifferenceBound_nonneg
      (fun n => ae_of_all _ (gaussianLiftScoreDifferenceWeight_bound α n))
      (gaussianLiftScoreDifferenceWeight_permutation α) α ha g V V =
      ((α⁻¹:ℝ):ℂ)*weightedFullAnnihilationForm (gaussianLiftScoreDifferenceWeight α)
        (gaussianLiftScoreDifferenceWeight_measurable α) gaussianLiftScoreDifferenceBound_nonneg
        (fun n => ae_of_all _ (gaussianLiftScoreDifferenceWeight_bound α n))
        (gaussianLiftScoreDifferenceWeight_permutation α) g Ψ Ψ :=
    weightedFullAlphaAnnihilationForm_original_input _ _ _ _ _ _ α ha g Ψ Ψ
  dsimp only
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hinv]
  calc
    _ ≤ α⁻¹*(‖g‖*‖Q‖*‖freeFormNumberMap Ψ‖) := mul_le_mul_of_nonneg_left hF hinv
    _ = (‖g‖*‖Q‖)*(α⁻¹*‖freeFormNumberMap Ψ‖) := by ring
    _ ≤ (‖g‖*(K*H*α^(-(1:ℝ)/29)))*Real.sqrt M :=
      mul_le_mul (mul_le_mul_of_nonneg_left hQ (norm_nonneg g)) hN
        (mul_nonneg hinv (norm_nonneg _)) (by positivity)
    _ = _ := by ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators

/-- Source high-frequency score replacement from the original uniform
singular form-norm error, on every lifted original energy-window state. -/
theorem exists_gaussianLift_scoreHighFrequency {J : Type*} (B : HilbertBasis J ℂ OneBoson) (D₀ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (α δ : ℝ) (ha : 1 ≤ α) (hδ : δ ≤ centerLiftTubeRadius)
      (u : centerTubeFockSpace α δ) (hu : u.val ∈ (jointMomentumNumber B).domain),
      ‖u.val‖=1 →
      (zeroMomentumPhysicalForm B α ha ⟨u.val,hu⟩ ⟨u.val,hu⟩).re ≤ StrongCoupling.Pekar.massEnergy 1+D₀*α⁻¹^2 →
      ∀ (Λ : ℝ) (hΛ : 0 < Λ),
      let Ψ := gaussianLiftFormInput B α δ (lt_of_lt_of_le zero_lt_one ha) hδ u hu
      let V := alphaFullFormGraphMap α (by linarith) Ψ
      ‖weightedFullAlphaSingularAnnihilationForm (gaussianLiftScoreDifferenceWeight α)
          (gaussianLiftScoreDifferenceWeight_measurable α) gaussianLiftScoreDifferenceBound_nonneg
          (fun n => ae_of_all _ (gaussianLiftScoreDifferenceWeight_bound α n))
          (gaussianLiftScoreDifferenceWeight_permutation α) α ha (dilationAmplitude (2*Real.pi)) V V-
        weightedFullAlphaAnnihilationForm (gaussianLiftScoreDifferenceWeight α)
          (gaussianLiftScoreDifferenceWeight_measurable α) gaussianLiftScoreDifferenceBound_nonneg
          (fun n => ae_of_all _ (gaussianLiftScoreDifferenceWeight_bound α n))
          (gaussianLiftScoreDifferenceWeight_permutation α) α ha
          (physicalInverseNormCutoffSmearing (dilationAmplitude (2*Real.pi)) Λ hΛ) V V‖ ≤ C/Real.sqrt Λ := by
  let D := StrongCoupling.Pekar.massEnergy 1+|D₀|
  let M := physicalFiberGraphWindowConstant B D
  let cv := dilationAmplitude (2*Real.pi)
  let E := 6*gaussianLiftScoreDifferenceBound*Real.sqrt (14*unitBallVolume)*|cv| *M
  have hM : 0 < M := physicalFiberGraphWindowConstant_pos B D
  have hr := gaussianLiftScoreDifferenceBound_nonneg
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  refine ⟨E+1,by positivity,?_⟩
  intro α δ ha hδ u hu hunit henergy Λ hΛ
  let Ψ := gaussianLiftFormInput B α δ (lt_of_lt_of_le zero_lt_one ha) hδ u hu
  let V := alphaFullFormGraphMap α (by linarith) Ψ
  have hinv : 0 ≤ α⁻¹ := inv_nonneg.mpr (by linarith)
  have hi2 : α⁻¹^2 ≤ 1 := pow_le_one₀ hinv (inv_le_one_of_one_le₀ ha)
  have hD₀ : D₀*α⁻¹^2 ≤ |D₀| := by
    calc
      _ ≤ |D₀| *α⁻¹^2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ |D₀| *1 := mul_le_mul_of_nonneg_left hi2 (abs_nonneg _)
      _ = _ := mul_one _
  have hwindow : (zeroMomentumPhysicalForm B α ha ⟨u.val,hu⟩ ⟨u.val,hu⟩).re ≤ D := by
    dsimp only [D]
    linarith only [henergy,hD₀]
  have hV := (gaussianLift_alphaGraph_window_bound B D α δ ha hδ u hu hunit hwindow).1
  have herror := weightedFullAlphaCutoff_diagonal_uniform_error (gaussianLiftScoreDifferenceWeight α)
    (gaussianLiftScoreDifferenceWeight_measurable α) gaussianLiftScoreDifferenceBound gaussianLiftScoreDifferenceBound_nonneg
    (fun n => ae_of_all _ (gaussianLiftScoreDifferenceWeight_bound α n))
    (gaussianLiftScoreDifferenceWeight_permutation α) α ha cv Λ hΛ ⟨Λ,hΛ⟩ (le_refl _) V
  have herrpos : 0 ≤ weightedFullAlphaCutoffError gaussianLiftScoreDifferenceBound cv Λ := by
    unfold weightedFullAlphaCutoffError
    positivity
  dsimp only
  rw [norm_sub_rev]
  calc
    _ ≤ weightedFullAlphaCutoffError gaussianLiftScoreDifferenceBound cv Λ*‖V‖^2 := herror
    _ ≤ weightedFullAlphaCutoffError gaussianLiftScoreDifferenceBound cv Λ*M :=
      mul_le_mul_of_nonneg_left hV herrpos
    _ = E/Real.sqrt Λ := by dsimp only [E,weightedFullAlphaCutoffError]; ring
    _ ≤ (E+1)/Real.sqrt Λ := div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {μ : Measure X}

/-- The original bounded multiplier is linear in its coefficient, independently
of the bounds used to represent the three coefficients. -/
theorem boundedMultiplier_linearCombination (a b c : X → ℂ)
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    {A B C : ℝ} (hA : ∀ᵐ x ∂μ, ‖a x‖ ≤ A) (hB : ∀ᵐ x ∂μ, ‖b x‖ ≤ B)
    (hC : ∀ᵐ x ∂μ, ‖c x‖ ≤ C) (k : ℂ)
    (he : a =ᵐ[μ] fun x => k*b x+c x) :
    boundedMultiplier (E := E) a ha hA = k • boundedMultiplier (E := E) b hb hB+
      boundedMultiplier (E := E) c hc hC := by
  apply ContinuousLinearMap.ext
  intro u
  change boundedMultiplier a ha hA u = k • boundedMultiplier b hb hB u+boundedMultiplier c hc hC u
  apply Lp.ext
  filter_upwards [boundedMultiplier_ae a ha hA u,boundedMultiplier_ae b hb hB u,
    boundedMultiplier_ae c hc hC u,Lp.coeFn_add (k • boundedMultiplier b hb hB u)
      (boundedMultiplier c hc hC u),Lp.coeFn_smul k (boundedMultiplier b hb hB u),he]
    with x hax hbx hcx hadd hsmul hex
  rw [← hax,hadd]
  dsimp only [Pi.add_apply,Pi.smul_apply] at hsmul ⊢
  rw [hsmul,← hbx,← hcx,hex,add_smul,mul_smul]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Bosons
open Spatial.Analysis
variable (m₀ m₁ m₂ : ∀ n, Coordinates (n+1) → ℂ)
  (hm₀ : ∀ n, Measurable (m₀ n)) (hm₁ : ∀ n, Measurable (m₁ n)) (hm₂ : ∀ n, Measurable (m₂ n))
  {r₀ r₁ r₂ : ℝ}
  (hb₀ : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m₀ n K‖ ≤ r₀)
  (hb₁ : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m₁ n K‖ ≤ r₁)
  (hb₂ : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m₂ n K‖ ≤ r₂)
  (hp₀ : ∀ n (τ : Equiv.Perm (Fin n)) K, m₀ n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m₀ n K)
  (hp₁ : ∀ n (τ : Equiv.Perm (Fin n)) K, m₁ n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m₁ n K)
  (hp₂ : ∀ n (τ : Equiv.Perm (Fin n)) K, m₂ n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m₂ n K)
  (k : ℂ) (he : ∀ n K, m₀ n K=k*m₁ n K+m₂ n K)

include he

/-- Coefficient linearity of the original distinguished-coordinate contraction. -/
theorem configurationWeightedContraction_weightCombination (g : OneBoson) (n : ℕ) :
    configurationWeightedContraction m₀ hm₀ hb₀ g n =
      k • configurationWeightedContraction m₁ hm₁ hb₁ g n+
        configurationWeightedContraction m₂ hm₂ hb₂ g n := by
  unfold configurationWeightedContraction
  rw [boundedMultiplier_linearCombination (m₀ n) (m₁ n) (m₂ n) (hm₀ n) (hm₁ n) (hm₂ n)
    (hb₀ n) (hb₁ n) (hb₂ n) k (ae_of_all _ (he n))]
  apply ContinuousLinearMap.ext
  intro u
  simp only [ContinuousLinearMap.comp_apply,add_apply,smul_apply,map_add,map_smul]

theorem configurationWeightedKernel_weightCombination (g : OneBoson) (n : ℕ) :
    configurationWeightedKernelAnnihilation m₀ hm₀ hb₀ hp₀ g n =
      k • configurationWeightedKernelAnnihilation m₁ hm₁ hb₁ hp₁ g n+
        configurationWeightedKernelAnnihilation m₂ hm₂ hb₂ hp₂ g n := by
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  change (Real.sqrt (n+1 : ℕ) : ℂ) • configurationWeightedContraction m₀ hm₀ hb₀ g n u =
    k • ((Real.sqrt (n+1 : ℕ) : ℂ) • configurationWeightedContraction m₁ hm₁ hb₁ g n u)+
      (Real.sqrt (n+1 : ℕ) : ℂ) • configurationWeightedContraction m₂ hm₂ hb₂ g n u
  rw [configurationWeightedContraction_weightCombination m₀ m₁ m₂ hm₀ hm₁ hm₂ hb₀ hb₁ hb₂ k he]
  simp only [add_apply,smul_apply,smul_add,smul_smul,mul_comm]

theorem configurationWeightedSector_weightCombination (g : OneBoson) (n : ℕ) :
    configurationWeightedSectorAnnihilation m₀ hm₀ hb₀ hp₀ g n =
      k • configurationWeightedSectorAnnihilation m₁ hm₁ hb₁ hp₁ g n+
        configurationWeightedSectorAnnihilation m₂ hm₂ hb₂ hp₂ g n := by
  unfold configurationWeightedSectorAnnihilation
  rw [configurationWeightedKernel_weightCombination m₀ m₁ m₂ hm₀ hm₁ hm₂ hb₀ hb₁ hb₂ hp₀ hp₁ hp₂ k he]
  apply ContinuousLinearMap.ext
  intro u
  simp only [ContinuousLinearMap.comp_apply,add_apply,smul_apply,map_add,map_smul]

theorem configurationWeightedHalfMap_weightCombination (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (g : OneBoson) :
    configurationWeightedAnnihilationHalfMap m₀ hm₀ hr₀ hb₀ hp₀ g =
      k • configurationWeightedAnnihilationHalfMap m₁ hm₁ hr₁ hb₁ hp₁ g+
        configurationWeightedAnnihilationHalfMap m₂ hm₂ hr₂ hb₂ hp₂ g := by
  apply ContinuousLinearMap.ext
  intro u
  apply lp.ext
  funext n
  simp only [add_apply,smul_apply,lp.coeFn_add,lp.coeFn_smul,
    Pi.add_apply,Pi.smul_apply,configurationWeightedAnnihilationHalfMap_sector,
    configurationWeightedSector_weightCombination m₀ m₁ m₂ hm₀ hm₁ hm₂ hb₀ hb₁ hb₂ hp₀ hp₁ hp₂ k he]

end Spatial.Bosons

end
end
