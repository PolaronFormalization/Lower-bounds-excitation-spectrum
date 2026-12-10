import ExcitationLowerBound.Center.Measure.CenterLiftObservableTonelli
import ExcitationLowerBound.Center.Measure.CollectiveCenterWorkingRadius
import ExcitationLowerBound.Center.Partition.ConfigurationMultiplierOperatorDifference
import ExcitationLowerBound.Center.Partition.EmpiricalCenterWorkingIncrement
import ExcitationLowerBound.Center.Partition.LpTranslationDifferences
import ExcitationLowerBound.Envelope.ConfigurationFullFieldSlices
import ExcitationLowerBound.Gaussian.Energy.CenterLiftGaussianOverlap
import ExcitationLowerBound.Gaussian.Kernel.ProductUnitaryDensityMarginal
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Classical.Hessian.Covariance
import StrongCoupling.Classical.Minimizers.Centered
import StrongCoupling.Spatial.Basic

/-!
# Gaussian Lift Pair Overlap
-/

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem measurable_gaussianOverlapProfile_parameter {X : Type*} [MeasurableSpace X]
    (s : ℝ) (B : X → Spatial.EuclideanSpace3) (hB : Measurable B) :
    Measurable (fun p : Spatial.EuclideanSpace3 × X => centerLiftGaussian s (p.1 + B p.2)) := by
  exact (centerLiftGaussian_contDiff s).continuous.measurable.comp
    (measurable_fst.add (hB.comp measurable_snd))

 theorem gaussianOverlapProfile_absolute (s : ℝ) (hs : 0 < s)
    (a b : Spatial.EuclideanSpace3) :
    (∫ x : Spatial.EuclideanSpace3, |centerLiftGaussian s (x+a)*centerLiftGaussian s (x+b)|) ≤ 1 := by
  have he : (fun x : Spatial.EuclideanSpace3 => |centerLiftGaussian s (x+a)*centerLiftGaussian s (x+b)|) =
      (fun x => centerLiftGaussian s (x+a)*centerLiftGaussian s (x+b)) := by
    funext x
    exact abs_of_nonneg (mul_nonneg (centerLiftGaussian_pos s hs _).le (centerLiftGaussian_pos s hs _).le)
  rw [he, centerLiftGaussian_overlap s hs]
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

theorem gaussianOverlapProfile_weighted_Fubini {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (s : ℝ) (hs : 0 < s)
    (B B' : X → Spatial.EuclideanSpace3) (hB : Measurable B) (hB' : Measurable B')
    (k : X → ℂ) (hk : Integrable k μ) :
    Integrable (fun p : Spatial.EuclideanSpace3 × X =>
      ((centerLiftGaussian s (p.1 + B p.2)*centerLiftGaussian s (p.1 + B' p.2):ℝ):ℂ)*k p.2)
      (volume.prod μ) ∧
    (∫ q : Spatial.EuclideanSpace3, ∫ x,
      ((centerLiftGaussian s (q + B x)*centerLiftGaussian s (q + B' x):ℝ):ℂ)*k x ∂μ) =
      ∫ x, ((Real.exp (-‖B x-B' x‖^2/(4*s)):ℝ):ℂ)*k x ∂μ := by
  let J : Spatial.EuclideanSpace3 × X → ℂ := fun p =>
    ((centerLiftGaussian s (p.1 + B p.2)*centerLiftGaussian s (p.1 + B' p.2):ℝ):ℂ)*k p.2
  have hJ : AEStronglyMeasurable J (volume.prod μ) :=
    (Complex.continuous_ofReal.measurable.comp
      ((measurable_gaussianOverlapProfile_parameter s B hB).mul
        (measurable_gaussianOverlapProfile_parameter s B' hB'))).aestronglyMeasurable.mul
      hk.aestronglyMeasurable.comp_snd
  have hI (x : X) : Integrable (fun q : Spatial.EuclideanSpace3 => J (q,x)) volume :=
    ((centerLiftGaussian_overlap_integrable s hs (B x) (B' x)).ofReal).mul_const (k x)
  have hpoint (x : X) : (∫ q : Spatial.EuclideanSpace3, ‖J (q,x)‖) ≤ ‖k x‖ := by
    have he : (fun q : Spatial.EuclideanSpace3 => ‖J (q,x)‖) = fun q =>
        |centerLiftGaussian s (q + B x)*centerLiftGaussian s (q + B' x)| *‖k x‖ := by
      funext q
      simp only [J,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    rw [he,integral_mul_const]
    have hb := mul_le_mul_of_nonneg_right
      (gaussianOverlapProfile_absolute s hs (B x) (B' x)) (norm_nonneg (k x))
    simpa only [one_mul] using hb
  have hNI : Integrable (fun x => ∫ q : Spatial.EuclideanSpace3, ‖J (q,x)‖) μ := by
    apply hk.norm.mono' hJ.norm.prod_swap.integral_prod_right'
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact hpoint x
  have hJI : Integrable J (volume.prod μ) :=
    (integrable_prod_iff' hJ).mpr ⟨ae_of_all μ hI,hNI⟩
  refine ⟨hJI,?_⟩
  calc
    _ = ∫ p : Spatial.EuclideanSpace3 × X, J p ∂volume.prod μ := (integral_prod J hJI).symm
    _ = ∫ x, ∫ q : Spatial.EuclideanSpace3, J (q,x) ∂volume ∂μ := integral_prod_symm J hJI
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro x
      change (∫ q : Spatial.EuclideanSpace3,
        ((centerLiftGaussian s (q + B x)*centerLiftGaussian s (q + B' x):ℝ):ℂ)*k x) = _
      rw [integral_mul_const,integral_complex_ofReal,centerLiftGaussian_overlap s hs (B x) (B' x)]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

def gaussianLiftPairBaseCenter (n : ℕ) (α : ℝ)
    (p : Coordinates n × Spatial.EuclideanSpace3) : Spatial.EuclideanSpace3 :=
  empiricalCollectiveCenter n (Real.toNNReal ((α ^ 2)⁻¹)) collectiveCenterTubeRadius p.1

def gaussianLiftPairAddedCenter (n : ℕ) (α : ℝ)
    (p : Coordinates n × Spatial.EuclideanSpace3) : Spatial.EuclideanSpace3 :=
  empiricalCollectiveCenter (n + 1) (Real.toNNReal ((α ^ 2)⁻¹)) collectiveCenterTubeRadius
    (empiricalInsertCoordinates n p)

/-- Absolute native neighboring-sector Gaussian pairing and genuine Fubini.
The original sector factor sqrt(n+1) is inserted by the annihilation pairing. -/
theorem gaussianLiftSector_overlap_Fubini (s : ℝ) (hs : 0 < s) (α : ℝ)
    (g : OneBoson) (n : ℕ) (u : Sector n) (v : Sector (n + 1))
    (w : Coordinates n × Spatial.EuclideanSpace3 → ℂ) (hw : Measurable w)
    (r : ℝ) (hr : ∀ p, ‖w p‖ ≤ r) :
    Integrable (fun z : Spatial.EuclideanSpace3 × (Coordinates n × Spatial.EuclideanSpace3) =>
      ((centerLiftGaussian s (z.1 + gaussianLiftPairBaseCenter n α z.2) *
        centerLiftGaussian s (z.1 + gaussianLiftPairAddedCenter n α z.2) : ℝ) : ℂ) *
        (w z.2 * configurationSectorPairKernel g n u v z.2))
      (volume.prod ((sectorMeasure n).prod (volume : Measure Spatial.EuclideanSpace3))) ∧
    (∫ x : Spatial.EuclideanSpace3, ∫ p : Coordinates n × Spatial.EuclideanSpace3,
      ((centerLiftGaussian s (x + gaussianLiftPairBaseCenter n α p) *
        centerLiftGaussian s (x + gaussianLiftPairAddedCenter n α p) : ℝ) : ℂ) *
        (w p * configurationSectorPairKernel g n u v p) ∂(sectorMeasure n).prod volume) =
      ∫ p : Coordinates n × Spatial.EuclideanSpace3,
        ((Real.exp (-‖gaussianLiftPairBaseCenter n α p - gaussianLiftPairAddedCenter n α p‖ ^ 2 / (4 * s)) : ℝ) : ℂ) *
          (w p * configurationSectorPairKernel g n u v p) ∂(sectorMeasure n).prod volume := by
  have hB : Measurable (gaussianLiftPairBaseCenter n α) :=
    (measurable_empiricalCollectiveCenter n _ collectiveCenterTubeRadius
      collectiveCenter_choice_spec.2.2.1 (le_refl _)).comp measurable_fst
  have hA : Measurable (gaussianLiftPairAddedCenter n α) :=
    (measurable_empiricalCollectiveCenter (n + 1) _ collectiveCenterTubeRadius
      collectiveCenter_choice_spec.2.2.1 (le_refl _)).comp (continuous_empiricalInsertCoordinates n).measurable
  have hk := (configurationSectorPairKernel_integrable g n u v).bdd_mul
    hw.aestronglyMeasurable (ae_of_all _ hr)
  exact gaussianOverlapProfile_weighted_Fubini
    ((sectorMeasure n).prod (volume : Measure Spatial.EuclideanSpace3)) s hs
    (gaussianLiftPairBaseCenter n α) (gaussianLiftPairAddedCenter n α) hB hA
    (fun p => w p * configurationSectorPairKernel g n u v p) hk

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Literal native lifted pair integrand, before the simultaneous shear. -/
def gaussianLiftNativePairKernel (s : ℝ) (hs : 0 < s) (α : ℝ)
    (g : OneBoson) (n : ℕ) (u : Sector n) (v : Sector (n + 1))
    (w : Coordinates n × Spatial.EuclideanSpace3 → ℂ)
    (z : Spatial.EuclideanSpace3 × (Coordinates n × Spatial.EuclideanSpace3)) : ℂ :=
  star (centerLiftSectorProduct s hs α n u (z.1, z.2.1) * g (z.2.2 - z.1)) * w z.2 *
    centerLiftSectorProduct s hs α (n + 1) v (z.1, empiricalInsertCoordinates n z.2)

def gaussianLiftShearedPairKernel (s α : ℝ) (g : OneBoson) (n : ℕ)
    (u : Sector n) (v : Sector (n + 1)) (w : Coordinates n × Spatial.EuclideanSpace3 → ℂ)
    (z : Spatial.EuclideanSpace3 × (Coordinates n × Spatial.EuclideanSpace3)) : ℂ :=
  ((centerLiftGaussian s (z.1 + gaussianLiftPairBaseCenter n α z.2) *
    centerLiftGaussian s (z.1 + gaussianLiftPairAddedCenter n α z.2) : ℝ) : ℂ) *
    (w z.2 * configurationSectorPairKernel g n u v z.2)

/-- Original L2 representatives are compared on a common native pair measure. -/
theorem gaussianLiftNativePairKernel_shear_ae (s : ℝ) (hs : 0 < s) (α : ℝ)
    (g : OneBoson) (n : ℕ) (u : Sector n) (v : Sector (n + 1))
    (w : Coordinates n × Spatial.EuclideanSpace3 → ℂ)
    (hc : ∀ x p, w (configurationShift n x p.1, p.2 - x) = w p) :
    gaussianLiftNativePairKernel s hs α g n u v w =ᵐ[
      volume.prod ((sectorMeasure n).prod (volume : Measure Spatial.EuclideanSpace3))]
      (fun z => gaussianLiftShearedPairKernel s α g n u v w (configurationPairShear n z)) := by
  have hL := (configurationPair_lower_quasiMeasurePreserving n).ae
    (centerLiftSectorProduct_shift_ae s hs α n u)
  have hU := (configurationPair_upper_preserving n).quasiMeasurePreserving.ae
    (centerLiftSectorProduct_shift_ae s hs α (n + 1) v)
  filter_upwards [hL, hU] with z hl hu
  have hreal (r : ℝ) : star (r : ℂ) = (r : ℂ) := by simp
  change gaussianLiftNativePairKernel s hs α g n u v w z =
    gaussianLiftShearedPairKernel s α g n u v w (z.1, configurationShift n z.1 z.2.1, z.2.2 - z.1)
  dsimp only [gaussianLiftNativePairKernel, gaussianLiftShearedPairKernel,
    gaussianLiftPairBaseCenter, gaussianLiftPairAddedCenter, configurationSectorPairKernel]
  rw [hl, hu, configurationShift_insert]
  rw [configurationInsertion_eq_empiricalInsertCoordinates n (configurationShift n z.1 z.2.1, z.2.2 - z.1)]
  rw [hc z.1 z.2]
  simp only [smul_eq_mul, star_mul, hreal, Complex.ofReal_mul]
  ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- Actual lifted full-space sector pairing, with the original translated
smearing and physical Fubini representatives, including vacuum. -/
theorem centerGaussianLift_sector_pairing_ae (s : ℝ) (hs : 0 < s) (α δ : ℝ)
    (U : centerTubeFockSpace α δ)
    (m : ∀ n, Coordinates (n + 1) → ℂ) (hm : ∀ n, Measurable (m n))
    (r : ℝ) (hb : ∀ n K, ‖m n K‖ ≤ r)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
      m n (coordinatePermutation (n + 1) (extendSpectator n τ) K) = m n K)
    (g : OneBoson) (n : ℕ) :
    ∀ᵐ x ∂(volume : Measure Spatial.EuclideanSpace3),
      ⟪(centerGaussianLift s hs α δ U) x n,
        configurationWeightedSectorAnnihilation m hm (fun n => ae_of_all _ (hb n)) hp
          (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) n ((centerGaussianLift s hs α δ U) x (n + 1))⟫_ℂ =
        (Real.sqrt (n + 1 : ℕ) : ℂ) *
          ∫ p : Coordinates n × Spatial.EuclideanSpace3,
            gaussianLiftNativePairKernel s hs α g n (U.val n) (U.val (n + 1))
              (fun p => m n (empiricalInsertCoordinates n p)) (x, p) ∂(sectorMeasure n).prod volume := by
  have hL := jointConfigurationKernel_sections (centerGaussianLift s hs α δ U) n
  have hU := jointConfigurationKernel_sections (centerGaussianLift s hs α δ U) (n + 1)
  rw [centerGaussianLift_joint_kernel] at hL hU
  filter_upwards [hL, hU] with x hl hu
  have hB : ∀ k, ∀ᵐ K ∂sectorMeasure (k + 1), ‖m k K‖ ≤ r := fun k => ae_of_all _ (hb k)
  have hpair := configurationWeightedSectorAnnihilation_pairing_integral m hm r hB hp
    (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) n ((centerGaussianLift s hs α δ U) x n)
      ((centerGaussianLift s hs α δ U) x (n + 1))
  apply hpair.trans
  apply congrArg (fun z : ℂ => (Real.sqrt (n + 1 : ℕ) : ℂ) * z)
  apply integral_congr_ae
  have hlo := (Measure.quasiMeasurePreserving_fst (μ := sectorMeasure n)
    (ν := (volume : Measure Spatial.EuclideanSpace3))).ae hl
  have hup := (empiricalInsertCoordinates_preserving n).quasiMeasurePreserving.ae hu
  have hg := (Measure.quasiMeasurePreserving_snd (μ := sectorMeasure n)
    (ν := (volume : Measure Spatial.EuclideanSpace3))).ae (StrongCoupling.Analysis.Sobolev.lpTranslation_ae 2 x g)
  filter_upwards [hlo, hup, hg] with p h0 h1 hg
  dsimp only [configurationSectorPairKernel, gaussianLiftNativePairKernel]
  rw [configurationInsertion_eq_empiricalInsertCoordinates n p, ← h0, ← h1, hg]
  ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

/-- Actual original full form pairing as a finite native sector sum.
Integrability is inherited from the original Bochner inner product. -/
theorem weightedFullAnnihilationForm_pairing_cutoff
    (m : ∀ n, Coordinates (n + 1) → ℂ) (hm : ∀ n, Measurable (m n))
    (r : ℝ) (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n + 1), ‖m n K‖ ≤ r)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
      m n (coordinatePermutation (n + 1) (extendSpectator n τ) K) = m n K)
    (g : OneBoson) (u : FreeFormDomain) (N : ℕ)
    (hcut : (cutoff Sector N).compLp u.val = u.val) :
    Integrable (fun x : Spatial.EuclideanSpace3 => ∑ n ∈ Finset.range N,
      ⟪u.val x n, configurationWeightedSectorAnnihilation m hm hb hp (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) n (u.val x (n + 1))⟫_ℂ)
      volume ∧
    weightedFullAnnihilationForm m hm hr hb hp g u u =
      ∫ x : Spatial.EuclideanSpace3, ∑ n ∈ Finset.range N,
        ⟪u.val x n, configurationWeightedSectorAnnihilation m hm hb hp (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) n (u.val x (n + 1))⟫_ℂ := by
  have hs := weightedFullAnnihilationForm_slices m hm hr hb hp g u
  have hc := (cutoff Sector N).coeFn_compLp u.val
  rw [hcut] at hc
  have he : (fun x => ⟪numberDomainEmbedding (1 / 2) (by norm_num) (unshiftedNumberGraphFamily u x),
      configurationWeightedAnnihilationHalfMap m hm hr hb hp (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) (unshiftedNumberGraphFamily u x)⟫_ℂ)
      =ᵐ[volume] (fun x : Spatial.EuclideanSpace3 => ∑ n ∈ Finset.range N,
        ⟪u.val x n, configurationWeightedSectorAnnihilation m hm hb hp (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) n (u.val x (n + 1))⟫_ℂ) := by
    filter_upwards [unshiftedNumberGraphFamily_embedding_ae u, hc] with x hx hcutx
    have hN : cutoff Sector N (numberDomainEmbedding (1 / 2) (by norm_num) (unshiftedNumberGraphFamily u x)) =
        numberDomainEmbedding (1 / 2) (by norm_num) (unshiftedNumberGraphFamily u x) := by
      rw [hx]
      exact hcutx.symm
    have h := configurationWeightedAnnihilation_pairing_cutoff m hm r hr hb hp
      (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) (unshiftedNumberGraphFamily u x) N hN
    exact h.trans (congrArg (fun V : BosonicFockSpace => ∑ n ∈ Finset.range N,
      ⟪V n, configurationWeightedSectorAnnihilation m hm hb hp (StrongCoupling.Analysis.Sobolev.lpTranslation 2 x g) n (V (n + 1))⟫_ℂ) hx)
  exact ⟨hs.1.congr he, hs.2.trans (integral_congr_ae he)⟩

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- The lift preserves the original hard cutoff without enlarging its window. -/
theorem centerLiftSectorSum_cutoff (s : ℝ) (hs : 0 < s) (α : ℝ) (N : ℕ) (u : BosonicFockSpace) :
    cutoff ElectronSector N (centerLiftSectorSum s hs α u) = centerLiftSectorSum s hs α (cutoff Sector N u) := by
  apply lp.ext
  funext n
  rw [cutoff_apply, centerLiftSectorSum_apply, centerLiftSectorSum_apply, cutoff_apply]
  by_cases hn : n ≤ N
  · simp only [ite_eq_left hn]
  · simp only [ite_eq_right hn, map_zero]

theorem centerLiftExtension_cutoff (s : ℝ) (hs : 0 < s) (α : ℝ) (N : ℕ) (u : BosonicFockSpace)
    (hcut : cutoff Sector N u = u) :
    (cutoff Sector N).compLp (centerLiftExtension s hs α u) = centerLiftExtension s hs α u := by
  change (cutoff Sector N).compLp (electronBosonUnitary (centerLiftSectorSum s hs α u)) =
    electronBosonUnitary (centerLiftSectorSum s hs α u)
  rw [← bochnerUnitary_cutoff, centerLiftSectorSum_cutoff, hcut]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis
open Spatial.Bosons

theorem centerPairTube_domains (n : ℕ) (c : ℝ≥0) (δ : ℝ) (hδ : 0 < δ)
    (hc : (c:ℝ) < δ/4) (p : Coordinates n × Spatial.EuclideanSpace3)
    (hp : p ∈ centerPairTube n c δ) :
    p.1 ∈ empiricalCenterTube n c δ ∧
      empiricalInsertCoordinates n p ∈ empiricalCenterTube (n+1) c δ := by
  have hd : boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField)
      (empiricalConfigurationMeasure c p.1) < δ/4 := hp
  have hY : p.1 ∈ empiricalCenterTube n c δ := by
    change boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField)
      (empiricalConfigurationMeasure c p.1) < δ
    linarith only [hd,hδ]
  refine ⟨hY,?_⟩
  change boundedLipschitzOrbitDistance (fieldDensityMeasure StrongCoupling.Pekar.centeredField)
    (empiricalConfigurationMeasure c (empiricalInsertCoordinates n p)) < δ
  rw [empiricalConfigurationMeasure_insert]
  have h := boundedLipschitzOrbitDistance_add_atom (fieldDensityMeasure StrongCoupling.Pekar.centeredField)
    (empiricalConfigurationMeasure c p.1) c p.2
  linarith only [h,hd,hc,hδ]

theorem centerPairIncrement_canonical (n : ℕ) (c : ℝ≥0) (δ : ℝ) (hδ : 0 < δ)
    (hc : (c:ℝ) < δ/4) (p : Coordinates n × Spatial.EuclideanSpace3)
    (hp : p ∈ centerPairTube n c δ) :
    empiricalCenterIncrement n c δ p=
      collectiveCenter (empiricalConfigurationMeasure c p.1+c • Measure.dirac p.2)-
        collectiveCenter (empiricalConfigurationMeasure c p.1) := by
  obtain ⟨hY,hYa⟩ := centerPairTube_domains n c δ hδ hc p hp
  exact empiricalCenterIncrement_eq n c δ p hY hYa

theorem centerOverlapExponent_width (α : ℝ) (hα : 0 < α)
    (d : Spatial.EuclideanSpace3) :
    -(StrongCoupling.Pekar.fieldTranslationGramConstant*α^2/2)*‖d‖^2 =
      -‖d‖^2/(4*(2*StrongCoupling.Pekar.fieldTranslationGramConstant*α^2)⁻¹) := by
  have hG := StrongCoupling.Pekar.fieldTranslationGramConstant_pos
  field_simp [ne_of_gt hG,ne_of_gt hα]
  ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- The global native center representatives give precisely the source pair increment. -/
theorem gaussianLiftPair_norm_increment (n : ℕ) (α : ℝ)
    (hsmall : (α ^ 2)⁻¹ < collectiveCenterWorkingRadius / 4)
    (p : Coordinates n × Spatial.EuclideanSpace3)
    (hp : p ∈ centerPairTube n (Real.toNNReal ((α ^ 2)⁻¹)) collectiveCenterWorkingRadius) :
    ‖gaussianLiftPairBaseCenter n α p - gaussianLiftPairAddedCenter n α p‖ ^ 2 =
      ‖empiricalCenterIncrement n (Real.toNNReal ((α ^ 2)⁻¹)) collectiveCenterWorkingRadius p‖ ^ 2 := by
  have ht : (Real.toNNReal ((α ^ 2)⁻¹) : ℝ) < collectiveCenterWorkingRadius / 4 := by
    rw [Real.coe_toNNReal _ (inv_nonneg.mpr (sq_nonneg α))]
    exact hsmall
  have hd := centerPairIncrement_canonical n (Real.toNNReal ((α ^ 2)⁻¹)) collectiveCenterWorkingRadius
    collectiveCenterWorkingRadius_pos ht p hp
  unfold gaussianLiftPairBaseCenter gaussianLiftPairAddedCenter
  rw [empiricalCollectiveCenter_full_tube_eq, empiricalCollectiveCenter_full_tube_eq,
    empiricalConfigurationMeasure_insert, hd]
  rw [norm_sub_rev]

/-- Literal Gaussian overlap equals one minus the original zero-extended R
where the neighboring-sector kernel can be nonzero. -/
theorem gaussianLiftPair_overlap_eq (n : ℕ) (α : ℝ) (hα : 0 < α)
    (hsmall : (α ^ 2)⁻¹ < collectiveCenterWorkingRadius / 4)
    (p : Coordinates n × Spatial.EuclideanSpace3)
    (hp : p ∈ centerPairTube n (Real.toNNReal ((α ^ 2)⁻¹)) collectiveCenterWorkingRadius) :
    Real.exp (-‖gaussianLiftPairBaseCenter n α p - gaussianLiftPairAddedCenter n α p‖ ^ 2 /
      (4 * centerLiftWidthSquared α)) =
      1 - centerOverlapWeight n α collectiveCenterWorkingRadius p := by
  rw [gaussianLiftPair_norm_increment n α hsmall p hp]
  have hw := centerOverlapExponent_width α hα
    (empiricalCenterIncrement n (Real.toNNReal ((α ^ 2)⁻¹)) collectiveCenterWorkingRadius p)
  classical
  simp only [centerOverlapWeight, ite_eq_left hp]
  dsimp only [centerLiftWidthSquared]
  rw [← hw]
  ring

end Spatial.Analysis

end
end
