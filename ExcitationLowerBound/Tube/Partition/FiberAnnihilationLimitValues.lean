import ExcitationLowerBound.Center.Measure.BochnerDiagonalGraphs
import ExcitationLowerBound.Tube.Partition.ConfigurationFiberNumberInputs
import StrongCoupling.Spatial.Energy.BoundedFormEvaluation
import StrongCoupling.Spatial.Energy.EnergyWindowBounds
import StrongCoupling.Spatial.Energy.WeightedFiberCutoffForms

/-!
# Fiber Annihilation Limit Values
-/

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons
variable (a : ∀ n, Coordinates n → ℝ) (ha : ∀ n, Measurable (a n))
  (hb : ∀ n Y, |a n Y| ≤ 1)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)

def realConfigurationSectorMultiplier (n : ℕ) : Sector n →L[ℂ] Sector n :=
  sectorSpatialMultiplier (fun n Y => (a n Y:ℂ))
    (fun n => Complex.continuous_ofReal.measurable.comp (ha n))
    (fun n Y => by simpa only [Complex.norm_real,Real.norm_eq_abs] using hb n Y)
    (fun n τ Y => congrArg Complex.ofReal (hp n τ Y)) n

theorem realConfigurationMultiplier_sector (u : BosonicFockSpace) (n : ℕ) :
    realConfigurationMultiplier a ha hb hp u n=realConfigurationSectorMultiplier a ha hb hp n (u n) := rfl

theorem realConfigurationSectorMultiplier_kernel (n : ℕ) (u : Sector n) :
    ∀ᵐ Y ∂sectorMeasure n,
      SpatialInteraction.physicalSector n (realConfigurationSectorMultiplier a ha hb hp n u) Y=
        (a n Y:ℂ) • SpatialInteraction.physicalSector n u Y :=
  (sectorSpatialMultiplier_ae _ _ _ _ n u).symm

theorem realConfigurationSectorMultiplier_pairing (n : ℕ) (u v : Sector n) :
    ⟪realConfigurationSectorMultiplier a ha hb hp n u,v⟫_ℂ=
      ⟪u,realConfigurationSectorMultiplier a ha hb hp n v⟫_ℂ := by
  have h1 := (SpatialInteraction.physicalSector n).inner_map_map (realConfigurationSectorMultiplier a ha hb hp n u) v
  have h2 := (SpatialInteraction.physicalSector n).inner_map_map u (realConfigurationSectorMultiplier a ha hb hp n v)
  rw [←h1,←h2,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [realConfigurationSectorMultiplier_kernel a ha hb hp n u,
    realConfigurationSectorMultiplier_kernel a ha hb hp n v] with Y hu hv
  rw [hu,hv,inner_smul_left,inner_smul_right,Complex.conj_ofReal]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- AE identities on the original (n+1)-sector give genuine iterated
slice identities for the original added coordinate, including n=0. -/
theorem configurationInsertion_ae (n : ℕ) (P : Coordinates (n+1) → Prop)
    (h : ∀ᵐ K ∂sectorMeasure (n+1), P K) :
    ∀ᵐ Y ∂sectorMeasure n, ∀ᵐ y ∂(volume : Measure Spatial.EuclideanSpace3),
      P ((splitCoordinates n 0).symm (y,Y)) := by
  have hi := (splitCoordinates_inverse_preserving n 0).quasiMeasurePreserving.ae h
  have hs := (Measure.measurePreserving_swap (μ := sectorMeasure n)
    (ν := (volume : Measure Spatial.EuclideanSpace3))).quasiMeasurePreserving.ae hi
  exact Measure.ae_ae_of_ae_prod hs

theorem configurationInsertion_tail (n : ℕ) (y : Spatial.EuclideanSpace3) (Y : Coordinates n) :
    (fun i : Fin n => (splitCoordinates n 0).symm (y,Y) i.succ)=Y := by
  funext i
  simpa only [Fin.zero_succAbove] using insertCoordinate_succAbove n 0 y Y i

theorem configurationPartitionWeight_insert (a b : ∀ n, Coordinates n → ℝ)
    (n : ℕ) (y : Spatial.EuclideanSpace3) (Y : Coordinates n) :
    configurationPartitionWeight a b n ((splitCoordinates n 0).symm (y,Y))=
      (a n Y:ℂ)*(a (n+1) ((splitCoordinates n 0).symm (y,Y)):ℂ)+
      (b n Y:ℂ)*(b (n+1) ((splitCoordinates n 0).symm (y,Y)):ℂ)-1 := by
  unfold configurationPartitionWeight configurationPartitionDefect
  rw [configurationInsertion_tail]
  simp only [Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one]

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Multiplication on the output and input of the original contraction
produces the exact adjacent-sector product weight. Vacuum output included. -/
theorem configurationSectorAnnihilation_dressing
    (a : ∀ n, Coordinates n → ℝ) (ha : ∀ n, Measurable (a n))
    (hb : ∀ n Y, |a n Y| ≤ 1)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)
    (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n)) (r : ℝ)
    (bm : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
    (pm : ∀ n (τ : Equiv.Perm (Fin n)) K, m n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m n K)
    (hfactor : ∀ n K, m n K=(a n (fun i => K i.succ):ℂ)*(a (n+1) K:ℂ))
    (g : OneBoson) (n : ℕ) (u : Sector (n+1)) :
    realConfigurationSectorMultiplier a ha hb hp n
      (configurationWeightedSectorAnnihilation unitConfigurationWeight unitConfigurationWeight_measurable
        unitConfigurationWeight_bound unitConfigurationWeight_permutation g n
        (realConfigurationSectorMultiplier a ha hb hp (n+1) u))=
      configurationWeightedSectorAnnihilation m hm bm pm g n u := by
  let v := realConfigurationSectorMultiplier a ha hb hp (n+1) u
  let A := configurationWeightedSectorAnnihilation unitConfigurationWeight unitConfigurationWeight_measurable
    unitConfigurationWeight_bound unitConfigurationWeight_permutation g n
  apply (SpatialInteraction.physicalSector n).injective
  apply Lp.ext
  have hOut := realConfigurationSectorMultiplier_kernel a ha hb hp n (A v)
  have hIn := configurationInsertion_ae n
    (fun K => SpatialInteraction.physicalSector (n+1) v K=(a (n+1) K:ℂ) • SpatialInteraction.physicalSector (n+1) u K)
    (realConfigurationSectorMultiplier_kernel a ha hb hp (n+1) u)
  have hA := configurationWeightedSectorAnnihilation_integral unitConfigurationWeight unitConfigurationWeight_measurable
    unitConfigurationWeight_bound unitConfigurationWeight_permutation g n v
  have hM := configurationWeightedSectorAnnihilation_integral m hm bm pm g n u
  filter_upwards [hOut,hIn,hA,hM] with Y hOut hIn hA hM
  have hInt : (∫ y : Spatial.EuclideanSpace3, starRingEnd ℂ (g y)*m n ((splitCoordinates n 0).symm (y,Y))*
      SpatialInteraction.physicalSector (n+1) u ((splitCoordinates n 0).symm (y,Y)))=
      (a n Y:ℂ)*(∫ y : Spatial.EuclideanSpace3, starRingEnd ℂ (g y)*
        unitConfigurationWeight n ((splitCoordinates n 0).symm (y,Y))*
        SpatialInteraction.physicalSector (n+1) v ((splitCoordinates n 0).symm (y,Y))) := by
    calc
      _ = ∫ y : Spatial.EuclideanSpace3, (a n Y:ℂ)*(starRingEnd ℂ (g y)*
          unitConfigurationWeight n ((splitCoordinates n 0).symm (y,Y))*
          SpatialInteraction.physicalSector (n+1) v ((splitCoordinates n 0).symm (y,Y))) := by
        apply integral_congr_ae
        filter_upwards [hIn] with y hy
        rw [hy,hfactor,configurationInsertion_tail]
        simp only [unitConfigurationWeight,smul_eq_mul,mul_one]
        ring
      _ = _ := integral_const_mul _ _
  change SpatialInteraction.physicalSector n (realConfigurationSectorMultiplier a ha hb hp n (A v)) Y=_
  rw [hOut,smul_eq_mul,hA.2,hM.2,hInt]
  ring

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

/-- Linearity in the literal configuration weight, on the original sector
operators. Integrability is supplied by the verified contraction theorem. -/
theorem configurationWeightedSectorAnnihilation_weight_add
    (m₁ m₂ m₃ : ∀ n, Coordinates (n+1) → ℂ)
    (h₁ : ∀ n, Measurable (m₁ n)) (h₂ : ∀ n, Measurable (m₂ n)) (h₃ : ∀ n, Measurable (m₃ n))
    (r₁ r₂ r₃ : ℝ)
    (b₁ : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m₁ n K‖ ≤ r₁)
    (b₂ : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m₂ n K‖ ≤ r₂)
    (b₃ : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m₃ n K‖ ≤ r₃)
    (p₁ : ∀ n (τ : Equiv.Perm (Fin n)) K, m₁ n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m₁ n K)
    (p₂ : ∀ n (τ : Equiv.Perm (Fin n)) K, m₂ n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m₂ n K)
    (p₃ : ∀ n (τ : Equiv.Perm (Fin n)) K, m₃ n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m₃ n K)
    (hm : ∀ n K, m₃ n K=m₁ n K+m₂ n K) (g : OneBoson) (n : ℕ) (u : Sector (n+1)) :
    configurationWeightedSectorAnnihilation m₃ h₃ b₃ p₃ g n u=
      configurationWeightedSectorAnnihilation m₁ h₁ b₁ p₁ g n u+
        configurationWeightedSectorAnnihilation m₂ h₂ b₂ p₂ g n u := by
  apply (SpatialInteraction.physicalSector n).injective
  rw [map_add]
  apply Lp.ext
  have hi₁ := configurationWeightedSectorAnnihilation_integral m₁ h₁ b₁ p₁ g n u
  have hi₂ := configurationWeightedSectorAnnihilation_integral m₂ h₂ b₂ p₂ g n u
  have hi₃ := configurationWeightedSectorAnnihilation_integral m₃ h₃ b₃ p₃ g n u
  filter_upwards [hi₁,hi₂,hi₃,Lp.coeFn_add
    (SpatialInteraction.physicalSector n (configurationWeightedSectorAnnihilation m₁ h₁ b₁ p₁ g n u))
    (SpatialInteraction.physicalSector n (configurationWeightedSectorAnnihilation m₂ h₂ b₂ p₂ g n u))] with Y hY₁ hY₂ hY₃ hAdd
  rw [hAdd,Pi.add_apply,hY₁.2,hY₂.2,hY₃.2,←mul_add,←integral_add hY₁.1 hY₂.1]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ (fun y => by dsimp only; rw [hm]; ring)

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
namespace Spatial.Analysis
open Spatial.Bosons

theorem configurationPartition_sector_IMS
    (a b : ∀ n, Coordinates n → ℝ) (ha : ∀ n, Measurable (a n)) (hb : ∀ n, Measurable (b n))
    (hpart : ∀ n Y, (a n Y)^2+(b n Y)^2=1)
    (hpa : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)
    (hpb : ∀ n (τ : Equiv.Perm (Fin n)) Y, b n (fun i => Y (τ i))=b n Y)
    (κ : ℝ) (hinc : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1),
      |a (n+1) K-a n (fun i => K i.succ)|^2+|b (n+1) K-b n (fun i => K i.succ)|^2 ≤ κ)
    (g : OneBoson) (n : ℕ) (u : Sector (n+1)) :
    let hab := fun n Y => (configuration_partition_component_bound _ _ (hpart n Y)).1
    let hbb := fun n Y => (configuration_partition_component_bound _ _ (hpart n Y)).2
    let Ma := realConfigurationSectorMultiplier a ha hab hpa
    let Mb := realConfigurationSectorMultiplier b hb hbb hpb
    let A₀ := configurationWeightedSectorAnnihilation unitConfigurationWeight unitConfigurationWeight_measurable
      unitConfigurationWeight_bound unitConfigurationWeight_permutation g
    Ma n (A₀ n (Ma (n+1) u))+Mb n (A₀ n (Mb (n+1) u))-A₀ n u=
      configurationWeightedSectorAnnihilation (configurationPartitionWeight a b)
        (configurationPartitionWeight_measurable a b ha hb)
        (configurationPartitionWeight_bound a b hpart κ hinc)
        (configurationPartitionWeight_permutation a b hpa hpb) g n u := by
  let hab := fun n Y => (configuration_partition_component_bound _ _ (hpart n Y)).1
  let hbb := fun n Y => (configuration_partition_component_bound _ _ (hpart n Y)).2
  let Ma := realConfigurationSectorMultiplier a ha hab hpa
  let Mb := realConfigurationSectorMultiplier b hb hbb hpb
  let A₀ := configurationWeightedSectorAnnihilation unitConfigurationWeight unitConfigurationWeight_measurable
    unitConfigurationWeight_bound unitConfigurationWeight_permutation g
  let R := configurationPartitionWeight a b
  let hR := configurationPartitionWeight_measurable a b ha hb
  let bR := configurationPartitionWeight_bound a b hpart κ hinc
  let pR := configurationPartitionWeight_permutation a b hpa hpb
  let AR := configurationWeightedSectorAnnihilation R hR bR pR g
  let mA := configurationDressingWeight a
  let mB := configurationDressingWeight b
  let hA := configurationDressingWeight_measurable a ha
  let hB := configurationDressingWeight_measurable b hb
  let bA := configurationDressingWeight_bound a hab
  let bB := configurationDressingWeight_bound b hbb
  let pA := configurationDressingWeight_permutation a hpa
  let pB := configurationDressingWeight_permutation b hpb
  let AA := configurationWeightedSectorAnnihilation mA hA bA pA g
  let AB := configurationWeightedSectorAnnihilation mB hB bB pB g
  let mS := fun n K => R n K+1
  have hS (n : ℕ) : Measurable (mS n) := (hR n).add measurable_const
  have bS (n : ℕ) : ∀ᵐ K ∂sectorMeasure (n+1), ‖mS n K‖ ≤ κ/2+1 := by
    filter_upwards [bR n] with K hK
    exact (norm_add_le (R n K) 1).trans (by simpa only [norm_one] using add_le_add hK le_rfl)
  have pS (n : ℕ) (τ : Equiv.Perm (Fin n)) (K : Coordinates (n+1)) :
      mS n (coordinatePermutation (n+1) (extendSpectator n τ) K)=mS n K := by
    dsimp only [mS]
    exact congrArg (fun z : ℂ => z+1) (pR n τ K)
  have hsum₁ := configurationWeightedSectorAnnihilation_weight_add R unitConfigurationWeight mS hR
    unitConfigurationWeight_measurable hS (κ/2) 1 (κ/2+1) bR unitConfigurationWeight_bound bS
    pR unitConfigurationWeight_permutation pS (fun _ _ => rfl) g n u
  have hsum₂ := configurationWeightedSectorAnnihilation_weight_add mA mB mS hA hB hS 1 1 (κ/2+1)
    bA bB bS pA pB pS (configurationPartitionWeight_decomposition a b) g n u
  have hsum : AR n u+A₀ n u=AA n u+AB n u := hsum₁.symm.trans hsum₂
  have hMa : Ma n (A₀ n (Ma (n+1) u))=AA n u :=
    configurationSectorAnnihilation_dressing a ha hab hpa mA hA 1 bA pA (fun _ _ => rfl) g n u
  have hMb : Mb n (A₀ n (Mb (n+1) u))=AB n u :=
    configurationSectorAnnihilation_dressing b hb hbb hpb mB hB 1 bB pB (fun _ _ => rfl) g n u
  change Ma n (A₀ n (Ma (n+1) u))+Mb n (A₀ n (Mb (n+1) u))-A₀ n u=AR n u
  rw [hMa,hMb]
  exact sub_eq_iff_eq_add.mpr hsum.symm

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons

theorem configurationPartition_fock_annihilation_IMS
    (a b : ∀ n, Coordinates n → ℝ) (ha : ∀ n, Measurable (a n)) (hb : ∀ n, Measurable (b n))
    (hpart : ∀ n Y, (a n Y)^2+(b n Y)^2=1)
    (hpa : ∀ n (τ : Equiv.Perm (Fin n)) Y, a n (fun i => Y (τ i))=a n Y)
    (hpb : ∀ n (τ : Equiv.Perm (Fin n)) Y, b n (fun i => Y (τ i))=b n Y)
    (κ : ℝ) (hκ : 0 ≤ κ) (hinc : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1),
      |a (n+1) K-a n (fun i => K i.succ)|^2+|b (n+1) K-b n (fun i => K i.succ)|^2 ≤ κ)
    (g : OneBoson) (u : PhononNumberFormGraph) :
    let hab := fun n Y => (configuration_partition_component_bound _ _ (hpart n Y)).1
    let hbb := fun n Y => (configuration_partition_component_bound _ _ (hpart n Y)).2
    let v := realConfigurationPhononFormInput a ha hab hpa u
    let w := realConfigurationPhononFormInput b hb hbb hpb u
    let A₀ := configurationWeightedAnnihilationHalfMap unitConfigurationWeight unitConfigurationWeight_measurable
      (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation g
    let AR := configurationWeightedAnnihilationHalfMap (configurationPartitionWeight a b)
      (configurationPartitionWeight_measurable a b ha hb) (div_nonneg hκ (by norm_num : (0:ℝ) ≤ 2))
      (configurationPartitionWeight_bound a b hpart κ hinc)
      (configurationPartitionWeight_permutation a b hpa hpb) g
    ⟪numberDomainEmbedding (1/2) (by norm_num) v,A₀ v⟫_ℂ+
      ⟪numberDomainEmbedding (1/2) (by norm_num) w,A₀ w⟫_ℂ-
      ⟪numberDomainEmbedding (1/2) (by norm_num) u,A₀ u⟫_ℂ=
      ⟪numberDomainEmbedding (1/2) (by norm_num) u,AR u⟫_ℂ := by
  let hab := fun n Y => (configuration_partition_component_bound _ _ (hpart n Y)).1
  let hbb := fun n Y => (configuration_partition_component_bound _ _ (hpart n Y)).2
  let Ma := realConfigurationSectorMultiplier a ha hab hpa
  let Mb := realConfigurationSectorMultiplier b hb hbb hpb
  let v := realConfigurationPhononFormInput a ha hab hpa u
  let w := realConfigurationPhononFormInput b hb hbb hpb u
  let u₀ := numberDomainEmbedding (1/2) (by norm_num) u
  let v₀ := numberDomainEmbedding (1/2) (by norm_num) v
  let w₀ := numberDomainEmbedding (1/2) (by norm_num) w
  let A₀ := configurationWeightedAnnihilationHalfMap unitConfigurationWeight unitConfigurationWeight_measurable
    (by norm_num : (0:ℝ) ≤ 1) unitConfigurationWeight_bound unitConfigurationWeight_permutation g
  let R := configurationPartitionWeight a b
  let hR := configurationPartitionWeight_measurable a b ha hb
  let bR := configurationPartitionWeight_bound a b hpart κ hinc
  let pR := configurationPartitionWeight_permutation a b hpa hpb
  let AR := configurationWeightedAnnihilationHalfMap R hR (div_nonneg hκ (by norm_num : (0:ℝ) ≤ 2)) bR pR g
  let A₀s := configurationWeightedSectorAnnihilation unitConfigurationWeight unitConfigurationWeight_measurable
    unitConfigurationWeight_bound unitConfigurationWeight_permutation g
  let ARs := configurationWeightedSectorAnnihilation R hR bR pR g
  have hv (n : ℕ) : v₀ n=Ma n (u₀ n) := by
    have he := congrArg (fun z : BosonicFockSpace => z n) (realConfigurationPhononFormInput_embedding a ha hab hpa u)
    exact he.trans (realConfigurationMultiplier_sector a ha hab hpa u₀ n)
  have hw (n : ℕ) : w₀ n=Mb n (u₀ n) := by
    have he := congrArg (fun z : BosonicFockSpace => z n) (realConfigurationPhononFormInput_embedding b hb hbb hpb u)
    exact he.trans (realConfigurationMultiplier_sector b hb hbb hpb u₀ n)
  have hAv (n : ℕ) : A₀ v n=A₀s n (Ma (n+1) (u₀ (n+1))) := by
    have he := configurationWeightedAnnihilationHalfMap_sector unitConfigurationWeight unitConfigurationWeight_measurable
      unitConfigurationWeight_bound unitConfigurationWeight_permutation (by norm_num : (0:ℝ) ≤ 1) g v n
    exact he.trans (congrArg (A₀s n) (hv (n+1)))
  have hAw (n : ℕ) : A₀ w n=A₀s n (Mb (n+1) (u₀ (n+1))) := by
    have he := configurationWeightedAnnihilationHalfMap_sector unitConfigurationWeight unitConfigurationWeight_measurable
      unitConfigurationWeight_bound unitConfigurationWeight_permutation (by norm_num : (0:ℝ) ≤ 1) g w n
    exact he.trans (congrArg (A₀s n) (hw (n+1)))
  have hAu (n : ℕ) : A₀ u n=A₀s n (u₀ (n+1)) :=
    configurationWeightedAnnihilationHalfMap_sector unitConfigurationWeight unitConfigurationWeight_measurable
      unitConfigurationWeight_bound unitConfigurationWeight_permutation (by norm_num : (0:ℝ) ≤ 1) g u n
  have hAR (n : ℕ) : AR u n=ARs n (u₀ (n+1)) :=
    configurationWeightedAnnihilationHalfMap_sector R hR bR pR (div_nonneg hκ (by norm_num : (0:ℝ) ≤ 2)) g u n
  have hsector (n : ℕ) : ⟪v₀ n,A₀ v n⟫_ℂ+⟪w₀ n,A₀ w n⟫_ℂ-⟪u₀ n,A₀ u n⟫_ℂ=⟪u₀ n,AR u n⟫_ℂ := by
    rw [hv,hw,hAv,hAw,hAu,hAR,realConfigurationSectorMultiplier_pairing,
      realConfigurationSectorMultiplier_pairing,←inner_add_right,←inner_sub_right]
    exact congrArg (fun z : Sector n => ⟪u₀ n,z⟫_ℂ)
      (configurationPartition_sector_IMS a b ha hb hpart hpa hpb κ hinc g n (u₀ (n+1)))
  change ⟪v₀,A₀ v⟫_ℂ+⟪w₀,A₀ w⟫_ℂ-⟪u₀,A₀ u⟫_ℂ=⟪u₀,AR u⟫_ℂ
  rw [lp.inner_eq_tsum (𝕜 := ℂ),lp.inner_eq_tsum (𝕜 := ℂ),lp.inner_eq_tsum (𝕜 := ℂ),lp.inner_eq_tsum (𝕜 := ℂ)]
  have hs₁ := lp.summable_inner (𝕜 := ℂ) v₀ (A₀ v)
  have hs₂ := lp.summable_inner (𝕜 := ℂ) w₀ (A₀ w)
  have hs₀ := lp.summable_inner (𝕜 := ℂ) u₀ (A₀ u)
  calc
    _ = ∑' n, (⟪v₀ n,A₀ v n⟫_ℂ+⟪w₀ n,A₀ w n⟫_ℂ-⟪u₀ n,A₀ u n⟫_ℂ) := by
      rw [(hs₁.add hs₂).tsum_sub hs₀,hs₁.tsum_add hs₂]
    _ = _ := tsum_congr hsector

end Spatial.Analysis

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace Spatial.Analysis
open Spatial.Bosons Spatial.Operators
variable {J : Type*}
variable (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K)=m n K)

theorem weightedFiberAnnihilationForm_native (B : HilbertBasis J ℂ OneBoson)
    (α : ℝ) (hα : 1 ≤ α) (g : OneBoson) (u : AlphaMomentumNumberGraph B α) :
    weightedFiberAnnihilationForm m hm hr hb hp B α hα g u u=
      ((α⁻¹:ℝ):ℂ)*⟪numberDomainEmbedding (1/2) (by norm_num) (alphaFiberNumberMap B α hα u),
        configurationWeightedAnnihilationHalfMap m hm hr hb hp g (alphaFiberNumberMap B α hα u)⟫_ℂ := by
  rw [weightedFiberAnnihilationForm_apply,alphaFiberNumberMap_embedding]

theorem weightedFiberSingularAnnihilationForm_value_tendsto (B : HilbertBasis J ℂ OneBoson)
    (hInv : ∀ n q K, m n (configurationShift (n+1) q K)=m n K)
    (α : ℝ) (hα : 1 ≤ α) (c : ℝ) (u : AlphaMomentumNumberGraph B α) :
    Tendsto (fun ℓ : PositiveCutoff => weightedFiberAnnihilationForm m hm hr hb hp B α hα
      (physicalInverseNormCutoffSmearing c ℓ.val ℓ.property) u u) atTop
      (𝓝 (weightedFiberSingularAnnihilationForm m hm hr hb hp B hInv α hα c u u)) := by
  exact ((boundedFormEvaluation_continuous u u).tendsto _).comp
    (weightedFiberSingularAnnihilationForm_tendsto m hm hr hb hp B hInv α hα c)

end Spatial.Analysis

end
end
