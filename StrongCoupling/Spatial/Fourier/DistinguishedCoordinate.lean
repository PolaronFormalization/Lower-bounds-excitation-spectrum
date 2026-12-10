import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Fock.Amplification
import StrongCoupling.Spatial.Interaction.Fock.OneParticleCoordinates

/-!
# Distinguished Coordinate
-/

section

/-! DistinguishedCoordinate's section statement for the retained product unitary.
The norm-limit argument uses compatible subsequences of the supplied simple approximants;
it does not construct another currying map. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal

namespace Spatial.Bosons
section ProductSections
variable {Y Z E : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (μ : Measure Y) (ν : Measure Z) [SigmaFinite μ] [SigmaFinite ν]

/-- The section identity is stable under the norm limits used in Polaron's product construction.
The inner a.e. subsequence may depend on `y`; no diagonal substitution is used. -/
theorem product_sections_of_norm_limit
    (f : ℕ → Lp (Lp E 2 ν) 2 μ) (u : Lp (Lp E 2 ν) 2 μ)
    (hf : Tendsto f atTop (𝓝 u))
    (hs : ∀ n, ∀ᵐ y ∂μ,
      (fun z => Spatial.Bosons.productUnitary μ ν (f n) (y,z)) =ᵐ[ν] (f n y)) :
    ∀ᵐ y ∂μ, (fun z => Spatial.Bosons.productUnitary μ ν u (y,z)) =ᵐ[ν] (u y) := by
  have hp : Tendsto (fun n => Spatial.Bosons.productUnitary μ ν (f n)) atTop
      (𝓝 (Spatial.Bosons.productUnitary μ ν u)) :=
    ((Spatial.Bosons.productUnitary (E := E) μ ν).continuous.tendsto u).comp hf
  obtain ⟨a, ha, hpa⟩ := (tendstoInMeasure_of_tendsto_Lp hp).exists_seq_tendsto_ae
  obtain ⟨b, hb, hba⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hf.comp ha.tendsto_atTop)).exists_seq_tendsto_ae
  have hsections := Measure.ae_ae_of_ae_prod hpa
  have hsall := ae_all_iff.mpr hs
  filter_upwards [hsections, hba, hsall] with y hpy hby hsy
  obtain ⟨c, hc, hcy⟩ := (tendstoInMeasure_of_tendsto_Lp hby).exists_seq_tendsto_ae
  filter_upwards [hpy, hcy, ae_all_iff.mpr hsy] with z hpz hcz hsz
  have hpbc := (hpz.comp hb.tendsto_atTop).comp hc.tendsto_atTop
  apply tendsto_nhds_unique _ hcz
  exact hpbc.congr' (Eventually.of_forall (fun i => hsz (a (b (c i)))))

theorem product_sections_simple (s : Lp.simpleFunc (Lp E 2 ν) 2 μ) :
    ∀ᵐ y ∂μ, (fun z => Spatial.Bosons.productUnitary μ ν (s : Lp (Lp E 2 ν) 2 μ) (y,z)) =ᵐ[ν]
      (s : Lp (Lp E 2 ν) 2 μ) y := by
  have hp := Spatial.Bosons.simpleProductClass_ae μ ν (Lp.simpleFunc.toSimpleFunc s)
    (Lp.simpleFunc.memLp s)
  have he : Spatial.Bosons.productUnitary μ ν (s : Lp (Lp E 2 ν) 2 μ) =
      Spatial.Bosons.simpleProductClass μ ν (Lp.simpleFunc.toSimpleFunc s) (Lp.simpleFunc.memLp s) :=
    Spatial.Bosons.productIsometry_simple μ ν s
  rw [he]
  filter_upwards [Measure.ae_ae_of_ae_prod hp, Lp.simpleFunc.toSimpleFunc_eq_toFun s] with y hy hs
  filter_upwards [hy] with z hz
  exact hz.trans (congrArg (fun q : Lp E 2 ν => q z) hs)

/-- The arbitrary-class section identity for the existing Spatial product unitary. -/
theorem productUnitary_sections (u : Lp (Lp E 2 ν) 2 μ) :
    ∀ᵐ y ∂μ, (fun z => Spatial.Bosons.productUnitary μ ν u (y,z)) =ᵐ[ν] (u y) := by
  obtain ⟨f, hfmem, hflim⟩ := mem_closure_iff_seq_limit.mp
    (Spatial.Bosons.simpleInclusion_dense (E := E) μ ν u)
  choose s hs using hfmem
  apply product_sections_of_norm_limit μ ν f u hflim
  intro n
  rw [← hs n]
  exact product_sections_simple μ ν (s n)

end ProductSections
end Spatial.Bosons

end
end

section

/-! DistinguishedCoordinate: the prescribed currying direction and symmetric-sector restriction.
All product maps below are the retained Spatial maps, used in their actual direction. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal

namespace SpatialInteraction
open Spatial Spatial.Bosons

/-- First split off momentum zero, then apply the inverse Spatial product unitary. -/
def ambientCurrying (n : ℕ) : Spatial.Bosons.AmbientSector (n+1) ≃ₗᵢ[ℂ]
    Lp (Spatial.Bosons.AmbientSector n) 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (Spatial.Bosons.splitUnitary n 0).trans
    (Spatial.Bosons.productUnitary (E := ℂ) volume (Spatial.Bosons.sectorMeasure n)).symm

/-- The unprojected curried field is already an isometry on the actual input sector. -/
def rawSectorCurrying (n : ℕ) : Spatial.Bosons.Sector (n+1) →ₗᵢ[ℂ]
    Lp (Spatial.Bosons.AmbientSector n) 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (ambientCurrying n).toLinearIsometry.comp (Spatial.Bosons.sectorInclusion n)

theorem ambientCurrying_product (n : ℕ) (u : Spatial.Bosons.AmbientSector (n+1)) :
    Spatial.Bosons.productUnitary volume (Spatial.Bosons.sectorMeasure n) (ambientCurrying n u) =
      Spatial.Bosons.splitUnitary n 0 u :=
  (Spatial.Bosons.productUnitary (E := ℂ) volume (Spatial.Bosons.sectorMeasure n)).apply_symm_apply _

/-- An instantiated application confirming the inverse-product direction on rectangles. -/
theorem inverseProduct_rectangle (n : ℕ) (A : Set Spatial.EuclideanSpace3)
    (B : Set (Spatial.Bosons.Coordinates n)) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAf : (volume : Measure Spatial.EuclideanSpace3) A ≠ ∞) (hBf : Spatial.Bosons.sectorMeasure n B ≠ ∞)
    (z : ℂ) :
    (Spatial.Bosons.productUnitary (E := ℂ) volume (Spatial.Bosons.sectorMeasure n)).symm
      (indicatorConstLp 2 (hA.prod hB)
        (by rw [Measure.prod_prod]; exact ENNReal.mul_ne_top hAf hBf) z) =
      indicatorConstLp 2 hA hAf (indicatorConstLp 2 hB hBf z) := by
  apply (Spatial.Bosons.productUnitary (E := ℂ) volume (Spatial.Bosons.sectorMeasure n)).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (Spatial.Bosons.productUnitary_rectangle volume (Spatial.Bosons.sectorMeasure n)
    A B hA hB hAf hBf z).symm

/-- The pointwise projection followed by the prescribed inverse sector identification.
At `n = 0` the latter is the scalar-vacuum inverse. -/
def sectorSliceProjection (n : ℕ) : Spatial.Bosons.AmbientSector n →L[ℂ] Spatial.Bosons.Sector n :=
  (Spatial.Bosons.ordinarySectorKernel n).symm.toLinearIsometry.toContinuousLinearMap.comp
    (Spatial.Bosons.kernelFixedProjection (E := ℂ) n)

theorem sectorSliceProjection_norm_le (n : ℕ) (u : Spatial.Bosons.AmbientSector n) :
    ‖sectorSliceProjection n u‖ ≤ ‖u‖ := by
  change ‖(Spatial.Bosons.ordinarySectorKernel n).symm (Spatial.Bosons.kernelFixedProjection n u)‖ ≤ ‖u‖
  rw [LinearIsometryEquiv.norm_map]
  exact Spatial.Bosons.kernelSymmetrizer_norm_le n u

theorem sectorSliceProjection_opNorm (n : ℕ) : ‖sectorSliceProjection n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  simpa only [one_mul] using sectorSliceProjection_norm_le n u

theorem sectorSliceProjection_inclusion (n : ℕ) (u : Spatial.Bosons.Sector n) :
    sectorSliceProjection n
      (Spatial.Bosons.kernelFixedInclusion n (Spatial.Bosons.ordinarySectorKernel n u)) = u := by
  change (Spatial.Bosons.ordinarySectorKernel n).symm
    (Spatial.Bosons.kernelFixedProjection n
      (Spatial.Bosons.kernelFixedInclusion n (Spatial.Bosons.ordinarySectorKernel n u))) = u
  have he : Spatial.Bosons.kernelFixedProjection n
      (Spatial.Bosons.kernelFixedInclusion n (Spatial.Bosons.ordinarySectorKernel n u)) =
      Spatial.Bosons.ordinarySectorKernel n u := by
    apply Subtype.ext
    exact Spatial.Bosons.kernelSymmetrizer_of_fixed n _ (Spatial.Bosons.ordinarySectorKernel n u).property
  rw [he, LinearIsometryEquiv.symm_apply_apply]

/-- The exact DistinguishedCoordinate composition on canonical sectors. -/
def sectorCurrying (n : ℕ) : Spatial.Bosons.Sector (n+1) →L[ℂ]
    Lp (Spatial.Bosons.Sector n) 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (Spatial.Bosons.amplify volume (sectorSliceProjection n)).comp
    (rawSectorCurrying n).toContinuousLinearMap

theorem sectorCurrying_ae (n : ℕ) (u : Spatial.Bosons.Sector (n+1)) :
    sectorCurrying n u =ᵐ[volume]
      (fun k => sectorSliceProjection n (rawSectorCurrying n u k)) :=
  Spatial.Bosons.amplify_ae volume (sectorSliceProjection n) (rawSectorCurrying n u)

theorem sectorCurrying_norm_le (n : ℕ) (u : Spatial.Bosons.Sector (n+1)) :
    ‖sectorCurrying n u‖ ≤ ‖u‖ := by
  calc
    _ ≤ ‖Spatial.Bosons.amplify volume (sectorSliceProjection n)‖ * ‖rawSectorCurrying n u‖ :=
      (Spatial.Bosons.amplify volume (sectorSliceProjection n)).le_opNorm _
    _ ≤ 1 * ‖rawSectorCurrying n u‖ :=
      mul_le_mul_of_nonneg_right
        ((Spatial.Bosons.amplify_norm_le volume (sectorSliceProjection n)).trans
          (sectorSliceProjection_opNorm n)) (norm_nonneg _)
    _ = ‖u‖ := by rw [one_mul, LinearIsometry.norm_map]

/-- The distinguished coordinate is fixed while the remaining coordinates are permuted. -/
theorem splitCoordinates_spectator (n : ℕ) (τ : Equiv.Perm (Fin n))
    (p : Spatial.EuclideanSpace3 × Spatial.Bosons.Coordinates n) :
    Spatial.Bosons.coordinatePermutation (n+1) (Spatial.Bosons.extendSpectator n τ)
      ((Spatial.Bosons.splitCoordinates n 0).symm p) =
      (Spatial.Bosons.splitCoordinates n 0).symm
        (p.1, Spatial.Bosons.coordinatePermutation n τ p.2) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · have hz := (Spatial.Bosons.extendSpectator n τ).property
    change (Spatial.Bosons.extendSpectator n τ : Equiv.Perm (Fin (n+1))) 0 = 0 at hz
    simp only [Spatial.Bosons.coordinatePermutation_apply, hz]
    exact (Spatial.Bosons.insertCoordinate_same n 0 p.1 p.2).trans
      (Spatial.Bosons.insertCoordinate_same n 0 p.1
        (Spatial.Bosons.coordinatePermutation n τ p.2)).symm
  · simp only [Spatial.Bosons.coordinatePermutation_apply, Spatial.Bosons.extendSpectator_succ]
    calc
      _ = p.2 (τ j) := by
        simpa only [Fin.zero_succAbove] using Spatial.Bosons.insertCoordinate_succAbove n 0 p.1 p.2 (τ j)
      _ = Spatial.Bosons.coordinatePermutation n τ p.2 j :=
        (Spatial.Bosons.coordinatePermutation_apply n τ p.2 j).symm
      _ = _ := by
        simpa only [Fin.zero_succAbove] using
          (Spatial.Bosons.insertCoordinate_succAbove n 0 p.1
            (Spatial.Bosons.coordinatePermutation n τ p.2) j).symm

theorem splitSector_spectator_fixed (n : ℕ) (u : Spatial.Bosons.Sector (n+1))
    (τ : Equiv.Perm (Fin n)) :
    Spatial.Bosons.productPermutation volume n τ
      (Spatial.Bosons.splitUnitary n 0 (Spatial.Bosons.sectorInclusion n u)) =
      Spatial.Bosons.splitUnitary n 0 (Spatial.Bosons.sectorInclusion n u) := by
  let v := Spatial.Bosons.splitUnitary n 0 (Spatial.Bosons.sectorInclusion n u)
  let ρ : Spatial.EuclideanSpace3 × Spatial.Bosons.Coordinates n → Spatial.EuclideanSpace3 × Spatial.Bosons.Coordinates n :=
    fun p => (p.1, Spatial.Bosons.coordinatePermutation n τ p.2)
  have hρ : MeasurePreserving ρ
      ((volume : Measure Spatial.EuclideanSpace3).prod (Spatial.Bosons.sectorMeasure n))
      ((volume : Measure Spatial.EuclideanSpace3).prod (Spatial.Bosons.sectorMeasure n)) :=
    (MeasurePreserving.id volume).prod (Spatial.Bosons.coordinatePermutation_preserving n τ)
  have hs := Spatial.Bosons.splitUnitary_ae n 0 (Spatial.Bosons.sectorInclusion n u)
  have hu := (Spatial.Bosons.permutation_fixed_iff (n+1)
    (Spatial.Bosons.extendSpectator n τ) (Spatial.Bosons.sectorInclusion n u)).mp
      (u.property (Spatial.Bosons.extendSpectator n τ))
  apply Lp.ext
  filter_upwards [Spatial.Bosons.productPermutation_ae volume n τ v, hs,
    hρ.quasiMeasurePreserving.ae hs,
    (Spatial.Bosons.splitCoordinates_inverse_preserving n 0).quasiMeasurePreserving.ae hu]
    with p hp hs₀ hs₁ hu₀
  change _ = v p
  rw [hp]
  have hr : v (ρ p) = v p := by
    rw [hs₁]
    change Spatial.Bosons.sectorInclusion n u ((Spatial.Bosons.splitCoordinates n 0).symm
      (p.1, Spatial.Bosons.coordinatePermutation n τ p.2)) = v p
    rw [← splitCoordinates_spectator n τ p]
    exact hu₀.trans hs₀.symm
  simpa only [ρ, Spatial.Bosons.coordinatePermutation_eq] using hr

/-- The actual unprojected slices lie in the closed symmetric subspace a.e. -/
theorem rawSectorCurrying_symmetric_ae (n : ℕ) (u : Spatial.Bosons.Sector (n+1)) :
    ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3), rawSectorCurrying n u k ∈ Spatial.Bosons.symmetricSector n := by
  obtain ⟨w, hw⟩ := (Spatial.Bosons.symmetricProduct_range volume n
    (Spatial.Bosons.splitUnitary n 0 (Spatial.Bosons.sectorInclusion n u))).mpr
      (splitSector_spectator_fixed n u)
  have hr : Spatial.Bosons.amplify volume (Spatial.Bosons.symmetricInclusion n).toContinuousLinearMap w =
      rawSectorCurrying n u := by
    apply (Spatial.Bosons.productUnitary (E := ℂ) volume (Spatial.Bosons.sectorMeasure n)).injective
    exact hw.trans (ambientCurrying_product n (Spatial.Bosons.sectorInclusion n u)).symm
  rw [← hr]
  filter_upwards [Spatial.Bosons.amplify_ae volume
    (Spatial.Bosons.symmetricInclusion n).toContinuousLinearMap w] with k hk
  rw [hk]
  exact (w k).property

theorem sectorCurrying_norm (n : ℕ) (u : Spatial.Bosons.Sector (n+1)) :
    ‖sectorCurrying n u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← (rawSectorCurrying n).norm_map u]
  rw [Spatial.Analysis.l2_norm_sq (𝕜 := ℂ), Spatial.Analysis.l2_norm_sq (𝕜 := ℂ)]
  apply integral_congr_ae
  filter_upwards [sectorCurrying_ae n u, rawSectorCurrying_symmetric_ae n u] with k hk hs
  rw [hk]
  change ‖(Spatial.Bosons.ordinarySectorKernel n).symm
    (Spatial.Bosons.kernelFixedProjection n (rawSectorCurrying n u k))‖ ^ 2 = _
  rw [LinearIsometryEquiv.norm_map]
  change ‖Spatial.Bosons.kernelSymmetrizer n (rawSectorCurrying n u k)‖ ^ 2 = _
  rw [Spatial.Bosons.kernelSymmetrizer_of_fixed n _ ((Spatial.Bosons.ordinaryKernelFixed_iff n _).mpr hs)]

def sectorCurryingIsometry (n : ℕ) : Spatial.Bosons.Sector (n+1) →ₗᵢ[ℂ]
    Lp (Spatial.Bosons.Sector n) 2 (volume : Measure Spatial.EuclideanSpace3) where
  toLinearMap := (sectorCurrying n).toLinearMap
  norm_map' := sectorCurrying_norm n

theorem kernelRepresentative_zero (z : ℂ) :
    Spatial.Bosons.kernelFixedInclusion 0 (Spatial.Bosons.ordinarySectorKernel 0 z) =
      Spatial.Bosons.vacuumAdapter z := rfl

theorem kernelRepresentative_succ (n : ℕ) (u : Spatial.Bosons.Sector (n+1)) :
    Spatial.Bosons.kernelFixedInclusion (n+1) (Spatial.Bosons.ordinarySectorKernel (n+1) u) =
      Spatial.Bosons.sectorInclusion n u := rfl

theorem kernelRepresentative_sliceProjection (n : ℕ) (v : Spatial.Bosons.AmbientSector n)
    (hv : v ∈ Spatial.Bosons.kernelFixed (E := ℂ) n) :
    Spatial.Bosons.kernelFixedInclusion n (Spatial.Bosons.ordinarySectorKernel n (sectorSliceProjection n v)) = v := by
  change Spatial.Bosons.kernelFixedInclusion n (Spatial.Bosons.ordinarySectorKernel n
    ((Spatial.Bosons.ordinarySectorKernel n).symm (Spatial.Bosons.kernelFixedProjection n v))) = v
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact Spatial.Bosons.kernelSymmetrizer_of_fixed n v hv

theorem sectorCurrying_kernelRepresentative_ae (n : ℕ) (u : Spatial.Bosons.Sector (n+1)) :
    ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3),
      Spatial.Bosons.kernelFixedInclusion n (Spatial.Bosons.ordinarySectorKernel n (sectorCurrying n u k)) =
        rawSectorCurrying n u k := by
  filter_upwards [sectorCurrying_ae n u, rawSectorCurrying_symmetric_ae n u] with k hk hs
  rw [hk]
  exact kernelRepresentative_sliceProjection n _ ((Spatial.Bosons.ordinaryKernelFixed_iff n _).mpr hs)

/-- Canonical representative sections of the exact source composition, with one a.e.
quantifier for the external momentum and one for the remaining coordinates. -/
theorem sectorCurrying_sections (n : ℕ) (u : Spatial.Bosons.Sector (n+1)) :
    ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3),
      (Spatial.Bosons.kernelFixedInclusion n
        (Spatial.Bosons.ordinarySectorKernel n (sectorCurrying n u k)) : Spatial.Bosons.AmbientSector n) =ᵐ[Spatial.Bosons.sectorMeasure n]
          (fun K => Spatial.Bosons.sectorInclusion n u ((Spatial.Bosons.splitCoordinates n 0).symm (k,K))) := by
  have hp := productUnitary_sections volume (Spatial.Bosons.sectorMeasure n) (rawSectorCurrying n u)
  have he : Spatial.Bosons.productUnitary volume (Spatial.Bosons.sectorMeasure n) (rawSectorCurrying n u) =
      Spatial.Bosons.splitUnitary n 0 (Spatial.Bosons.sectorInclusion n u) :=
    ambientCurrying_product n (Spatial.Bosons.sectorInclusion n u)
  rw [he] at hp
  have hs := Measure.ae_ae_of_ae_prod (Spatial.Bosons.splitUnitary_ae n 0 (Spatial.Bosons.sectorInclusion n u))
  filter_upwards [hp, hs, sectorCurrying_kernelRepresentative_ae n u] with k hk hs₀ hr
  rw [hr]
  exact hk.symm.trans hs₀

/-- The section and membership statement for arbitrary source and target representatives.
No value of either L² class at a prescribed momentum is used. -/
theorem sectorCurrying_arbitrary_representatives (n : ℕ) (u : Spatial.Bosons.Sector (n+1))
    (r : Spatial.Bosons.Coordinates (n+1) → ℂ)
    (hr : (Spatial.Bosons.sectorInclusion n u : Spatial.Bosons.Coordinates (n+1) → ℂ) =ᵐ[Spatial.Bosons.sectorMeasure (n+1)] r)
    (s : Spatial.EuclideanSpace3 → Spatial.Bosons.Sector n)
    (hs : (sectorCurrying n u : Spatial.EuclideanSpace3 → Spatial.Bosons.Sector n) =ᵐ[volume] s) :
    ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3),
      MemLp (fun K => r ((Spatial.Bosons.splitCoordinates n 0).symm (k,K))) 2 (Spatial.Bosons.sectorMeasure n) ∧
        (Spatial.Bosons.kernelFixedInclusion n (Spatial.Bosons.ordinarySectorKernel n (s k)) : Spatial.Bosons.AmbientSector n) =ᵐ[Spatial.Bosons.sectorMeasure n]
          (fun K => r ((Spatial.Bosons.splitCoordinates n 0).symm (k,K))) := by
  have hi := Measure.ae_ae_of_ae_prod
    ((Spatial.Bosons.splitCoordinates_inverse_preserving n 0).quasiMeasurePreserving.ae hr)
  filter_upwards [sectorCurrying_sections n u, hi, hs] with k hk hi₀ hs₀
  have h : (Spatial.Bosons.kernelFixedInclusion n (Spatial.Bosons.ordinarySectorKernel n (s k)) : Spatial.Bosons.AmbientSector n) =ᵐ[Spatial.Bosons.sectorMeasure n]
      (fun K => r ((Spatial.Bosons.splitCoordinates n 0).symm (k,K))) := by
    rw [← hs₀]
    exact hk.trans hi₀
  exact ⟨(Lp.memLp _).ae_eq h, h⟩

end SpatialInteraction

end
end
