import ExcitationLowerBound.Center.Geometry.PekarDensityWordDifferentiation
import ExcitationLowerBound.Center.Partition.CenterPartitionFullPairingSlices
import ExcitationLowerBound.Center.Partition.ConfigurationMultiplierOperatorDifference
import ExcitationLowerBound.Electron.Localization.ElectronLocalizationDerivatives
import StrongCoupling.Analysis.Sobolev.Dilation
import StrongCoupling.Analysis.Sobolev.Embedding
import StrongCoupling.Analysis.Sobolev.Identities
import StrongCoupling.Analysis.Sobolev.Mollification
import StrongCoupling.Analysis.Sobolev.Test
import StrongCoupling.Analysis.Sobolev.WeakGraph
import StrongCoupling.Classical.Hessian.Operator.Generators
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Energy.ConfigurationWeightedFieldTranslations
import StrongCoupling.Spatial.Occupation.OccupationActions

/-!
# Lp Translation Differences
-/

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

theorem configurationWeightedAnnihilation_pairing_cutoff
    (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
    (r : ℝ) (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
      m n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m n K)
    (g : OneBoson) (u : PhononNumberFormGraph) (N : ℕ)
    (hcut : cutoff Sector N (numberDomainEmbedding (1/2) (by norm_num) u)=numberDomainEmbedding (1/2) (by norm_num) u) :
    ⟪numberDomainEmbedding (1/2) (by norm_num) u,configurationWeightedAnnihilationHalfMap m hm hr hb hp g u⟫_ℂ =
      ∑ n ∈ Finset.range N,
        ⟪numberDomainEmbedding (1/2) (by norm_num) u n,
          configurationWeightedSectorAnnihilation m hm hb hp g n
            (numberDomainEmbedding (1/2) (by norm_num) u (n+1))⟫_ℂ := by
  let U := numberDomainEmbedding (1/2) (by norm_num) u
  have hcoord (n : ℕ) : configurationWeightedAnnihilationHalfMap m hm hr hb hp g u n =
      configurationWeightedSectorAnnihilation m hm hb hp g n (U (n+1)) :=
    configurationWeightedAnnihilationHalfMap_sector m hm hb hp hr g u n
  have hseries : ⟪U,configurationWeightedAnnihilationHalfMap m hm hr hb hp g u⟫_ℂ =
      ∑' n, ⟪U n,configurationWeightedSectorAnnihilation m hm hb hp g n (U (n+1))⟫_ℂ := by
    rw [lp.inner_eq_tsum]
    exact tsum_congr (fun n => congrArg (fun z : Sector n => ⟪U n,z⟫_ℂ) (hcoord n))
  change ⟪U,configurationWeightedAnnihilationHalfMap m hm hr hb hp g u⟫_ℂ = _
  rw [hseries]
  apply tsum_eq_sum
  intro n hn
  have hN : N ≤ n := Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hn)
  have hz : U (n+1)=0 := by
    have he := congrArg (fun z : BosonicFockSpace => z (n+1)) hcut
    rw [cutoff_apply,ite_eq_right (by omega : ¬ n+1 ≤ N)] at he
    exact he.symm
  rw [hz,map_zero]
  simp

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

theorem centerPartition_localized_fock_pairing_cutoff
    (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
    (r : ℝ) (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
      m n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m n K)
    (α L : ℝ) (q : Spatial.EuclideanSpace3) (g : OneBoson) (u : PhononNumberFormGraph) (N : ℕ)
    (hcut : cutoff Sector N (numberDomainEmbedding (1/2) (by norm_num) u)=numberDomainEmbedding (1/2) (by norm_num) u) :
    let U := numberDomainEmbedding (1/2) (by norm_num) u
    let v := centerPartitionPhononFormInput α L q u
    ⟪numberDomainEmbedding (1/2) (by norm_num) v,configurationWeightedAnnihilationHalfMap m hm hr hb hp g v⟫_ℂ =
      ∑ n ∈ Finset.range N, ⟪centerPartitionSectorMultiplier α L q n (U n),
        configurationWeightedSectorAnnihilation m hm hb hp g n
          (centerPartitionSectorMultiplier α L q (n+1) (U (n+1)))⟫_ℂ := by
  have hq := configurationWeightedAnnihilation_pairing_cutoff m hm r hr hb hp g
    (centerPartitionPhononFormInput α L q u) N (centerPartitionPhononFormInput_cutoff α L q N u hcut)
  simpa only [centerPartitionPhononFormInput_embedding,centerPartitionFockMultiplier_sector] using hq

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons
variable (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  (r : ℝ) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m n K)

include hm r hb in
theorem configurationSectorWeightedPairKernel_integrable
    (g : OneBoson) (n : ℕ) (u : Sector n) (v : Sector (n+1)) :
    Integrable (fun p : Coordinates n × Spatial.EuclideanSpace3 =>
      m n ((splitCoordinates n 0).symm (p.2,p.1))*configurationSectorPairKernel g n u v p)
      ((sectorMeasure n).prod (volume : Measure Spatial.EuclideanSpace3)) := by
  have hmp : MeasurePreserving
      (fun p : Coordinates n × Spatial.EuclideanSpace3 => (splitCoordinates n 0).symm (p.2,p.1))
      ((sectorMeasure n).prod (volume : Measure Spatial.EuclideanSpace3)) (sectorMeasure (n+1)) :=
    (splitCoordinates_inverse_preserving n 0).comp (Measure.measurePreserving_swap)
  exact (configurationSectorPairKernel_integrable g n u v).bdd_mul
    ((hm n).comp hmp.measurable).aestronglyMeasurable (hmp.quasiMeasurePreserving.ae (hb n))

theorem configurationWeightedSectorAnnihilation_pairing_integral
    (g : OneBoson) (n : ℕ) (u : Sector n) (v : Sector (n+1)) :
    ⟪u,configurationWeightedSectorAnnihilation m hm hb hp g n v⟫_ℂ =
      (Real.sqrt (n+1 : ℕ):ℂ)*(∫ p : Coordinates n × Spatial.EuclideanSpace3,
        m n ((splitCoordinates n 0).symm (p.2,p.1))*configurationSectorPairKernel g n u v p
          ∂(sectorMeasure n).prod (volume : Measure Spatial.EuclideanSpace3)) := by
  let A := configurationWeightedSectorAnnihilation m hm hb hp g n v
  have hJI := configurationSectorWeightedPairKernel_integrable m hm r hb g n u v
  have hA := configurationWeightedSectorAnnihilation_integral m hm hb hp g n v
  rw [←(SpatialInteraction.physicalSector n).inner_map_map u A,L2.inner_def]
  have he : (fun Y : Coordinates n => ⟪(SpatialInteraction.physicalSector n u) Y,(SpatialInteraction.physicalSector n A) Y⟫_ℂ) =ᵐ[sectorMeasure n]
      (fun Y => (Real.sqrt (n+1 : ℕ):ℂ)*(∫ y : Spatial.EuclideanSpace3,
        m n ((splitCoordinates n 0).symm (y,Y))*configurationSectorPairKernel g n u v (Y,y))) := by
    filter_upwards [hA] with Y hY
    rw [hY.2,RCLike.inner_apply']
    calc
      _ = (Real.sqrt (n+1 : ℕ):ℂ)*(∫ y : Spatial.EuclideanSpace3,
          star ((SpatialInteraction.physicalSector n u) Y)*(starRingEnd ℂ (g y)*
            m n ((splitCoordinates n 0).symm (y,Y))*
            (SpatialInteraction.physicalSector (n+1) v) ((splitCoordinates n 0).symm (y,Y)))) := by
        rw [integral_const_mul]
        simp only [starRingEnd_apply]
        ring
      _ = _ := by
        congr 1
        apply integral_congr_ae
        apply ae_of_all
        intro y
        simp only [configurationSectorPairKernel,star_mul,starRingEnd_apply]
        ring
  calc
    _ = ∫ Y : Coordinates n, (Real.sqrt (n+1 : ℕ):ℂ)*(∫ y : Spatial.EuclideanSpace3,
        m n ((splitCoordinates n 0).symm (y,Y))*configurationSectorPairKernel g n u v (Y,y)) := integral_congr_ae he
    _ = _ := by
      rw [integral_const_mul]
      exact congrArg (fun z : ℂ => (Real.sqrt (n+1 : ℕ):ℂ)*z) (integral_prod _ hJI).symm

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

theorem configurationWeightProfile_insert (R : ∀ n, Coordinates n × Spatial.EuclideanSpace3 → ℂ)
    (n : ℕ) (p : Coordinates n × Spatial.EuclideanSpace3) :
    configurationWeightProfile R n ((splitCoordinates n 0).symm (p.2,p.1))=R n p := by
  unfold configurationWeightProfile
  exact congrArg (fun z : Spatial.EuclideanSpace3 × Coordinates n => R n z.swap)
    ((splitCoordinates n 0).apply_symm_apply (p.2,p.1))

theorem centerPartitionSectorAnnihilation_pairing_formula (α L : ℝ) (q : Spatial.EuclideanSpace3)
    (g : OneBoson) (n : ℕ) (u : Sector n) (v : Sector (n+1)) :
    ⟪centerPartitionSectorMultiplier α L q n u,
      configurationWeightedSectorAnnihilation unitConfigurationWeight unitConfigurationWeight_measurable
        unitConfigurationWeight_bound unitConfigurationWeight_permutation g n
        (centerPartitionSectorMultiplier α L q (n+1) v)⟫_ℂ =
      (Real.sqrt (n+1 : ℕ):ℂ)*(∫ p : Coordinates n × Spatial.EuclideanSpace3,
        ((centerPartitionCoefficient α L q n p.1*
          centerPartitionCoefficient α L q (n+1) (empiricalInsertCoordinates n p):ℝ):ℂ)*
            configurationSectorPairKernel g n u v p ∂(sectorMeasure n).prod (volume : Measure Spatial.EuclideanSpace3)) := by
  have hp := configurationWeightedSectorAnnihilation_pairing_integral unitConfigurationWeight unitConfigurationWeight_measurable
    1 unitConfigurationWeight_bound unitConfigurationWeight_permutation g n
    (centerPartitionSectorMultiplier α L q n u) (centerPartitionSectorMultiplier α L q (n+1) v)
  simp only [unitConfigurationWeight,one_mul] at hp
  exact hp.trans (congrArg (fun z : ℂ => (Real.sqrt (n+1 : ℕ):ℂ)*z)
    (integral_congr_ae (centerPartitionSectorMultiplier_pairKernel α L q g n u v)))

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped NNReal
namespace Spatial.Analysis

theorem lpTranslation_sobolev_axis_hasDerivAt_at (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1)
    (j : Fin 3) (a : Spatial.EuclideanSpace3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => StrongCoupling.Analysis.Sobolev.lpTranslation 2 (a+s • momentumAxis j)
      (u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)))
      (-StrongCoupling.Analysis.Sobolev.lpTranslation 2 (a+t • momentumAxis j) (u.val (StrongCoupling.Analysis.Sobolev.firstIndex j))) t := by
  have hz := StrongCoupling.Pekar.lpTranslation_sobolev_axis_hasDerivAt u j (a+t • momentumAxis j)
  have hz' : HasDerivAt (fun s : ℝ => StrongCoupling.Analysis.Sobolev.lpTranslation 2 ((a+t • momentumAxis j)+s • momentumAxis j)
      (u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)))
      (-StrongCoupling.Analysis.Sobolev.lpTranslation 2 (a+t • momentumAxis j) (u.val (StrongCoupling.Analysis.Sobolev.firstIndex j))) (t-t) := by
    simpa only [sub_self,momentumAxis,StrongCoupling.Analysis.Sobolev.axis] using hz
  have hs : HasDerivAt (fun s : ℝ => s-t) 1 t := by
    simpa only [id_eq] using (hasDerivAt_id t).sub_const t
  have hp := hz'.scomp (h := fun s : ℝ => s-t) t hs
  convert hp using 1
  · funext s
    congr 1
    rw [sub_smul]
    abel
  · simp

theorem lpTranslation_sobolev_axis_lipschitz (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1)
    (j : Fin 3) (a : Spatial.EuclideanSpace3) :
    LipschitzWith ‖u.val (StrongCoupling.Analysis.Sobolev.firstIndex j)‖₊
      (fun t : ℝ => StrongCoupling.Analysis.Sobolev.lpTranslation 2 (a+t • momentumAxis j) (u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))) := by
  apply lipschitzWith_of_nnNorm_deriv_le
    (fun t => (lpTranslation_sobolev_axis_hasDerivAt_at u j a t).differentiableAt)
  intro t
  rw [(lpTranslation_sobolev_axis_hasDerivAt_at u j a t).deriv]
  simp only [nnNorm_neg,LinearIsometry.nnNorm_map,le_refl]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis

theorem lpTranslation_sobolev_norm_sub_le (u : StrongCoupling.Analysis.Sobolev.WeakSpace 1) (a : Spatial.EuclideanSpace3) :
    ‖StrongCoupling.Analysis.Sobolev.lpTranslation 2 a (u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1))-u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)‖ ≤
      (∑ j : Fin 3, ‖u.val (StrongCoupling.Analysis.Sobolev.firstIndex j)‖)*‖a‖ := by
  let U := u.val (StrongCoupling.Analysis.Sobolev.MultiIndex.zero 1)
  let g : Fin 3 → ℝ := fun j => ‖u.val (StrongCoupling.Analysis.Sobolev.firstIndex j)‖
  have haxis (j : Fin 3) (b : Spatial.EuclideanSpace3) (t : ℝ) :
      ‖StrongCoupling.Analysis.Sobolev.lpTranslation 2 (b+t • momentumAxis j) U-StrongCoupling.Analysis.Sobolev.lpTranslation 2 b U‖ ≤ g j*|t| := by
    have h := (lpTranslation_sobolev_axis_lipschitz u j b).dist_le_mul t 0
    simpa only [zero_smul,add_zero,dist_eq_norm,sub_zero,Real.norm_eq_abs,coe_nnNorm,U,g] using h
  let b₀ := a 0 • momentumAxis 0
  let b₁ := b₀+a 1 • momentumAxis 1
  have he : b₁+a 2 • momentumAxis 2=a := by
    simpa only [b₁,b₀,Fin.sum_univ_three] using spatialAxis_expansion a
  have h₀ : ‖StrongCoupling.Analysis.Sobolev.lpTranslation 2 b₀ U-U‖ ≤ g 0*|a 0| := by
    simpa only [zero_add,StrongCoupling.Analysis.Sobolev.lpTranslation_zero] using haxis 0 0 (a 0)
  have h₁ := haxis 1 b₀ (a 1)
  have h₂ := haxis 2 b₁ (a 2)
  rw [he] at h₂
  have ht₁ := norm_sub_le_norm_sub_add_norm_sub (StrongCoupling.Analysis.Sobolev.lpTranslation 2 a U) (StrongCoupling.Analysis.Sobolev.lpTranslation 2 b₁ U) U
  have ht₂ := norm_sub_le_norm_sub_add_norm_sub (StrongCoupling.Analysis.Sobolev.lpTranslation 2 b₁ U) (StrongCoupling.Analysis.Sobolev.lpTranslation 2 b₀ U) U
  have htotal : ‖StrongCoupling.Analysis.Sobolev.lpTranslation 2 a U-U‖ ≤ g 0*|a 0|+g 1*|a 1|+g 2*|a 2| := by
    change ‖StrongCoupling.Analysis.Sobolev.lpTranslation 2 b₁ U-StrongCoupling.Analysis.Sobolev.lpTranslation 2 b₀ U‖ ≤ _ at h₁
    linarith only [h₀,h₁,h₂,ht₁,ht₂]
  have hcoord (j : Fin 3) : g j*|a j| ≤ g j*‖a‖ :=
    mul_le_mul_of_nonneg_left (spatialCoordinate_abs_le_norm a j) (norm_nonneg _)
  calc
    _ ≤ g 0*|a 0|+g 1*|a 1|+g 2*|a 2| := htotal
    _ ≤ g 0*‖a‖+g 1*‖a‖+g 2*‖a‖ := add_le_add (add_le_add (hcoord 0) (hcoord 1)) (hcoord 2)
    _ = _ := by rw [Fin.sum_univ_three]; dsimp only [g]; ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis

theorem compactTest_translation_norm_sub_bound (φ : StrongCoupling.Analysis.Sobolev.Test) (a : Spatial.EuclideanSpace3) :
    ‖StrongCoupling.Analysis.Sobolev.lpTranslation 2 a (StrongCoupling.Analysis.Sobolev.Test.toLp 2 φ)-StrongCoupling.Analysis.Sobolev.Test.toLp 2 φ‖ ≤
      (∑ j : Fin 3, ‖StrongCoupling.Analysis.Sobolev.Test.toLp 2 (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j φ)‖)*‖a‖ := by
  simpa only [StrongCoupling.Analysis.Sobolev.ofTest_zeroth,StrongCoupling.Analysis.Sobolev.ofTest_first_coordinate] using
    lpTranslation_sobolev_norm_sub_le (StrongCoupling.Analysis.Sobolev.ofTest 1 φ) a

theorem compactTest_scaled_translation_norm_sub_bound (φ : StrongCoupling.Analysis.Sobolev.Test)
    (L : ℝ) (hL : 0 < L) (a : Spatial.EuclideanSpace3) :
    ‖StrongCoupling.Analysis.Sobolev.lpTranslation 2 a (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (φ.dilate L hL))-StrongCoupling.Analysis.Sobolev.Test.toLp 2 (φ.dilate L hL)‖ ≤
      (L⁻¹*(∑ j : Fin 3, ‖StrongCoupling.Analysis.Sobolev.Test.toLp 2 (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j φ)‖))*‖a‖ := by
  have hb := compactTest_translation_norm_sub_bound (φ.dilate L hL) a
  have hg (j : Fin 3) : ‖StrongCoupling.Analysis.Sobolev.Test.toLp 2 (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j (φ.dilate L hL))‖ =
      L⁻¹*‖StrongCoupling.Analysis.Sobolev.Test.toLp 2 (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j φ)‖ := by
    rw [StrongCoupling.Analysis.Sobolev.Test.toLp_coordinateDerivative_dilate,norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hL.le),LinearIsometryEquiv.norm_map]
  simp_rw [hg] at hb
  rw [←Finset.mul_sum] at hb
  exact hb

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped BigOperators
namespace Spatial.Analysis

theorem centerPartitionProfileL2_ae (L : ℝ) (hL : 0 < L) :
    StrongCoupling.Analysis.Sobolev.Test.toLp 2 (electronLocalizationTest.dilate L hL) =ᵐ[volume]
      fun x : Spatial.EuclideanSpace3 => (electronLocalizationCoefficient L 0 x:ℂ) := by
  filter_upwards [StrongCoupling.Analysis.Sobolev.Test.toLp_ae 2 (electronLocalizationTest.dilate L hL)] with x hx
  rw [hx,StrongCoupling.Analysis.Sobolev.Test.dilate_apply,electronLocalizationTest_apply]
  simp [MathPhys.L2.dilationAmplitude, dilationAmplitude, electronLocalizationCoefficient, Spatial.EuclideanSpace3]

theorem centerPartitionProfileL2_translation_bound (L : ℝ) (hL : 0 < L) (a : Spatial.EuclideanSpace3) :
    ‖StrongCoupling.Analysis.Sobolev.lpTranslation 2 a (StrongCoupling.Analysis.Sobolev.Test.toLp 2 (electronLocalizationTest.dilate L hL))-
      StrongCoupling.Analysis.Sobolev.Test.toLp 2 (electronLocalizationTest.dilate L hL)‖ ≤
      (L⁻¹*(∑ j : Fin 3, ‖StrongCoupling.Analysis.Sobolev.Test.toLp 2 (StrongCoupling.Analysis.Sobolev.Test.coordinateDerivative j electronLocalizationTest)‖))*‖a‖ :=
  compactTest_scaled_translation_norm_sub_bound electronLocalizationTest L hL a

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem realProfile_overlap_identity {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f g : X → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hnf : (∫ x, f x^2 ∂μ)=1) (hng : (∫ x, g x^2 ∂μ)=1) :
    Integrable (fun x => f x*g x) μ ∧ Integrable (fun x => (f x-g x)^2) μ ∧
      (∫ x, f x*g x ∂μ)=1-(1/2)*(∫ x, (f x-g x)^2 ∂μ) := by
  have hi : Integrable (fun x => f x*g x) μ := hf.integrable_mul hg
  have hd : Integrable (fun x => (f x-g x)^2) μ := (hf.sub hg).integrable_sq
  have hsub := integral_sub (hf.integrable_sq.add hg.integrable_sq) (hi.const_mul 2)
  have hadd := integral_add hf.integrable_sq hg.integrable_sq
  simp only [Pi.add_apply] at hsub hadd
  have he : (∫ x, (f x-g x)^2 ∂μ) =
      (∫ x, f x^2 ∂μ)+(∫ x, g x^2 ∂μ)-2*(∫ x, f x*g x ∂μ) := by
    calc
      _ = ∫ x, (f x^2+g x^2)-2*(f x*g x) ∂μ := integral_congr_ae (ae_of_all μ (fun x => by ring))
      _ = _ := by rw [hsub,hadd,integral_const_mul]
  rw [hnf,hng] at he
  exact ⟨hi,hd,by linarith only [he]⟩

theorem realProfile_absolute_overlap_le_one {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f g : X → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hnf : (∫ x, f x^2 ∂μ)=1) (hng : (∫ x, g x^2 ∂μ)=1) :
    Integrable (fun x => |f x*g x|) μ ∧ (∫ x, |f x*g x| ∂μ) ≤ 1 := by
  have hi : Integrable (fun x => |f x*g x|) μ := by
    simpa only [Real.norm_eq_abs,Pi.mul_apply] using (hf.integrable_mul hg).norm
  have hD := (hf.integrable_sq.add hg.integrable_sq).div_const 2
  have hp (x : X) : |f x*g x| ≤ (f x^2+g x^2)/2 := by
    rw [abs_mul]
    have hs := sq_nonneg (|f x|-|g x|)
    nlinarith only [hs,sq_abs (f x),sq_abs (g x)]
  refine ⟨hi,?_⟩
  calc
    _ ≤ ∫ x, (f x^2+g x^2)/2 ∂μ := integral_mono hi hD hp
    _ = 1 := by rw [integral_div,integral_add hf.integrable_sq hg.integrable_sq,hnf,hng]; norm_num

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis

theorem centerPartitionProfile_memLp (L : ℝ) (hL : 0 < L) (b : Spatial.EuclideanSpace3) :
    MemLp (fun q : Spatial.EuclideanSpace3 => electronLocalizationCoefficient L q b) 2 volume := by
  have hc : Continuous (fun q : Spatial.EuclideanSpace3 => electronLocalizationCoefficient L q b) := by
    have harg : Continuous (fun q : Spatial.EuclideanSpace3 => L⁻¹ • (b-q)) := by fun_prop
    exact continuous_const.mul (electronLocalizationProfile_contDiff.continuous.comp harg)
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
  exact Integrable.of_integral_ne_zero (by rw [electronLocalizationCoefficient_integral_sq L hL b]; exact one_ne_zero)

theorem centerPartitionProfile_overlap_identity (L : ℝ) (hL : 0 < L) (b b' : Spatial.EuclideanSpace3) :
    Integrable (fun q => electronLocalizationCoefficient L q b*electronLocalizationCoefficient L q b') volume ∧
    Integrable (fun q => (electronLocalizationCoefficient L q b-electronLocalizationCoefficient L q b')^2) volume ∧
      (∫ q : Spatial.EuclideanSpace3, electronLocalizationCoefficient L q b*electronLocalizationCoefficient L q b') =
        1-(1/2)*(∫ q : Spatial.EuclideanSpace3,
          (electronLocalizationCoefficient L q b-electronLocalizationCoefficient L q b')^2) :=
  realProfile_overlap_identity volume _ _ (centerPartitionProfile_memLp L hL b)
    (centerPartitionProfile_memLp L hL b') (electronLocalizationCoefficient_integral_sq L hL b)
    (electronLocalizationCoefficient_integral_sq L hL b')

theorem centerPartitionProfile_absolute_overlap (L : ℝ) (hL : 0 < L) (b b' : Spatial.EuclideanSpace3) :
    Integrable (fun q => |electronLocalizationCoefficient L q b*electronLocalizationCoefficient L q b'|) volume ∧
      (∫ q : Spatial.EuclideanSpace3, |electronLocalizationCoefficient L q b*electronLocalizationCoefficient L q b'|) ≤ 1 :=
  realProfile_absolute_overlap_le_one volume _ _ (centerPartitionProfile_memLp L hL b)
    (centerPartitionProfile_memLp L hL b') (electronLocalizationCoefficient_integral_sq L hL b)
    (electronLocalizationCoefficient_integral_sq L hL b')

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped ENNReal
namespace Spatial.Analysis

theorem lpTranslation_norm_sub_eq (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a b : Spatial.EuclideanSpace3) (u : Lp ℂ p (volume : Measure Spatial.EuclideanSpace3)) :
    ‖StrongCoupling.Analysis.Sobolev.lpTranslation p a u-StrongCoupling.Analysis.Sobolev.lpTranslation p b u‖ = ‖StrongCoupling.Analysis.Sobolev.lpTranslation p (a-b) u-u‖ := by
  have hn := (StrongCoupling.Analysis.Sobolev.lpTranslation p (-b)).norm_map (StrongCoupling.Analysis.Sobolev.lpTranslation p a u-StrongCoupling.Analysis.Sobolev.lpTranslation p b u)
  rw [map_sub,StrongCoupling.Analysis.Sobolev.lpTranslation_add,StrongCoupling.Analysis.Sobolev.lpTranslation_add,neg_add_cancel,StrongCoupling.Analysis.Sobolev.lpTranslation_zero] at hn
  have he : -b+a=a-b := by abel
  rw [he] at hn
  exact hn.symm

end Spatial.Analysis

end
end
