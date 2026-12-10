import StrongCoupling.Spatial.Energy.ConfigurationWeightedFields
import StrongCoupling.Spatial.Fock.CreationSymmetrization
import StrongCoupling.Spatial.Fourier.OperatorFamilies

/-!
# Configuration Weighted Field Domains
-/

section

/-! The literal measurable R_n(Y,y) and weighted annihilation
integral, through the existing original ambient contraction interface. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons

def configurationWeightProfile (R : ∀ n, Coordinates n × Spatial.EuclideanSpace3 → ℂ)
    (n : ℕ) (K : Coordinates (n+1)) : ℂ := R n (Prod.swap (splitCoordinates n 0 K))

theorem configurationWeightProfile_measurable (R : ∀ n, Coordinates n × Spatial.EuclideanSpace3 → ℂ)
    (hR : ∀ n, Measurable (R n)) (n : ℕ) : Measurable (configurationWeightProfile R n) :=
  (hR n).comp (measurable_swap.comp (splitCoordinates n 0).measurable)

theorem configurationWeightProfile_bound (R : ∀ n, Coordinates n × Spatial.EuclideanSpace3 → ℂ)
    {r : ℝ} (hb : ∀ n, ∀ᵐ p ∂(sectorMeasure n).prod (volume : Measure Spatial.EuclideanSpace3), ‖R n p‖ ≤ r)
    (n : ℕ) : ∀ᵐ K ∂sectorMeasure (n+1), ‖configurationWeightProfile R n K‖ ≤ r :=
  ((Measure.measurePreserving_swap (μ := (volume : Measure Spatial.EuclideanSpace3))
    (ν := sectorMeasure n)).comp (splitCoordinates_preserving n 0)).quasiMeasurePreserving.ae (hb n)

theorem configurationWeightProfile_permutation (R : ∀ n, Coordinates n × Spatial.EuclideanSpace3 → ℂ)
    (hp : ∀ n (τ : Equiv.Perm (Fin n)) Y y, R n ((fun i => Y (τ i)),y) = R n (Y,y))
    (n : ℕ) (τ : Equiv.Perm (Fin n)) (K : Coordinates (n+1)) :
    configurationWeightProfile R n (coordinatePermutation (n+1) (extendSpectator n τ) K) =
      configurationWeightProfile R n K := by
  have ht : (fun i : Fin n => coordinatePermutation (n+1) (extendSpectator n τ) K i.succ) =
      (fun i : Fin n => K (τ i).succ) := by
    funext i
    rw [coordinatePermutation_apply,extendSpectator_succ]
  have h0 : coordinatePermutation (n+1) (extendSpectator n τ) K 0 = K 0 := by
    rw [coordinatePermutation_apply,(extendSpectator n τ).property]
  simp only [configurationWeightProfile,splitCoordinates_apply,Prod.swap_prod_mk,Fin.zero_succAbove,ht,h0]
  exact hp n τ (fun i => K i.succ) (K 0)

variable (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)

/-- The sector transport changes neither the raw contraction nor its
normalization, even for the scalar-vacuum output. -/
theorem configurationWeightedSectorAnnihilation_kernel (g : OneBoson) (n : ℕ) (u : Sector (n+1)) :
    SpatialInteraction.physicalSector n (configurationWeightedSectorAnnihilation m hm hb hp g n u) =
      (Real.sqrt (n+1 : ℕ) : ℂ) • configurationWeightedContraction m hm hb g n
        (SpatialInteraction.physicalSector (n+1) u) := by
  have h := (ordinarySectorKernel n).apply_symm_apply
    (configurationWeightedKernelAnnihilation m hm hb hp g n (ordinarySectorKernel (n+1) u))
  have hv := congrArg (fun w : kernelFixed (E := ℂ) n => (w : AmbientSector n)) h
  change (ordinarySectorKernel n (configurationWeightedSectorAnnihilation m hm hb hp g n u) : AmbientSector n) =
    (Real.sqrt (n+1 : ℕ) : ℂ) • configurationWeightedContraction m hm hb g n
      (ordinarySectorKernel (n+1) u : AmbientSector (n+1)) at hv
  simpa only [ordinarySectorKernel_physicalSector] using hv

/-- The existing ambient slice theorem supplies absolute integrability;
measurable weighted multiplication is transferred through its exact class. -/
theorem configurationWeightedContraction_integral (g : OneBoson) (n : ℕ) (u : AmbientSector (n+1)) :
    ∀ᵐ Y ∂sectorMeasure n,
      Integrable (fun y : Spatial.EuclideanSpace3 => starRingEnd ℂ (g y) *
        m n ((splitCoordinates n 0).symm (y,Y)) * u ((splitCoordinates n 0).symm (y,Y))) volume ∧
      configurationWeightedContraction m hm hb g n u Y =
        ∫ y : Spatial.EuclideanSpace3, starRingEnd ℂ (g y) *
          m n ((splitCoordinates n 0).symm (y,Y)) * u ((splitCoordinates n 0).symm (y,Y)) := by
  let v := Spatial.Analysis.boundedMultiplier (m n) (hm n) (hb n) u
  have hB := Spatial.Analysis.boundedMultiplier_ae (m n) (hm n) (hb n) u
  have hsplit := (splitCoordinates_inverse_preserving n 0).quasiMeasurePreserving.ae hB
  have hswap := (Measure.measurePreserving_swap (μ := sectorMeasure n)
    (ν := (volume : Measure Spatial.EuclideanSpace3))).quasiMeasurePreserving.ae hsplit
  have hsections := Measure.ae_ae_of_ae_prod hswap
  have he : configurationWeightedContraction m hm hb g n u =
      contraction volume g (SpatialInteraction.ambientCurrying n v) :=
    SpatialInteraction.kernelAnnihilationRaw_contraction g n v
  rw [he]
  filter_upwards [hsections,SpatialInteraction.ambient_contraction_sections g n v] with Y hY hi
  have hfun : (fun y : Spatial.EuclideanSpace3 => starRingEnd ℂ (g y) *
      m n ((splitCoordinates n 0).symm (y,Y)) * u ((splitCoordinates n 0).symm (y,Y))) =ᵐ[volume]
      (fun y => starRingEnd ℂ (g y) * v ((splitCoordinates n 0).symm (y,Y))) := by
    filter_upwards [hY] with y hy
    change m n ((splitCoordinates n 0).symm (y,Y)) * u ((splitCoordinates n 0).symm (y,Y)) =
      v ((splitCoordinates n 0).symm (y,Y)) at hy
    exact (mul_assoc _ _ _).trans (congrArg (fun z : ℂ => starRingEnd ℂ (g y) * z) hy)
  exact ⟨hi.1.congr hfun.symm,hi.2.trans (integral_congr_ae hfun.symm)⟩

/-- The literal weighted sector formula, with the precise sqrt(n+1)
and absolute integrability required by the source. -/
theorem configurationWeightedSectorAnnihilation_integral (g : OneBoson) (n : ℕ) (u : Sector (n+1)) :
    ∀ᵐ Y ∂sectorMeasure n,
      Integrable (fun y : Spatial.EuclideanSpace3 => starRingEnd ℂ (g y) *
        m n ((splitCoordinates n 0).symm (y,Y)) *
          SpatialInteraction.physicalSector (n+1) u ((splitCoordinates n 0).symm (y,Y))) volume ∧
      SpatialInteraction.physicalSector n (configurationWeightedSectorAnnihilation m hm hb hp g n u) Y =
        (Real.sqrt (n+1 : ℕ) : ℂ) *
          ∫ y : Spatial.EuclideanSpace3, starRingEnd ℂ (g y) *
            m n ((splitCoordinates n 0).symm (y,Y)) *
              SpatialInteraction.physicalSector (n+1) u ((splitCoordinates n 0).symm (y,Y)) := by
  have he : SpatialInteraction.physicalSector n (configurationWeightedSectorAnnihilation m hm hb hp g n u) =ᵐ[sectorMeasure n]
      (fun Y => (Real.sqrt (n+1 : ℕ) : ℂ) *
        configurationWeightedContraction m hm hb g n (SpatialInteraction.physicalSector (n+1) u) Y) := by
    rw [configurationWeightedSectorAnnihilation_kernel]
    exact Lp.coeFn_smul _ _
  filter_upwards [he,configurationWeightedContraction_integral m hm hb g n (SpatialInteraction.physicalSector (n+1) u)]
    with Y hY hi
  exact ⟨hi.1,hY.trans (congrArg (fun z : ℂ => (Real.sqrt (n+1 : ℕ) : ℂ) * z) hi.2)⟩

end Spatial.Bosons

end
end

section

/-! The literal conjugated-coefficient creation kernel corresponding to
configuration-weighted annihilation, on the original symmetric sectors. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons

private theorem boundedConfigurationMultiplier_pairing (n : ℕ) (m : Coordinates n → ℂ)
    (hm : Measurable m) {r : ℝ} (hb : ∀ᵐ K ∂sectorMeasure n, ‖m K‖ ≤ r)
    (u v : AmbientSector n) :
    ⟪Spatial.Analysis.boundedMultiplier (fun K => starRingEnd ℂ (m K)) (Complex.continuous_conj.measurable.comp hm)
      (by simpa only [Complex.norm_conj] using hb) u,v⟫_ℂ =
      ⟪u,Spatial.Analysis.boundedMultiplier m hm hb v⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Spatial.Analysis.boundedMultiplier_ae (fun K => starRingEnd ℂ (m K)) (Complex.continuous_conj.measurable.comp hm)
      (by simpa only [Complex.norm_conj] using hb) u,
    Spatial.Analysis.boundedMultiplier_ae m hm hb v] with K hu hv
  rw [← hu,← hv,inner_smul_left,inner_smul_right]
  simp

variable (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)

/-- Ordinary insertion, multiplication by the CONJUGATE coefficient, and
symmetrization give the source weighted creator. -/
def configurationWeightedKernelCreation (g : OneBoson) (n : ℕ) :
    kernelFixed (E := ℂ) n →L[ℂ] kernelFixed (E := ℂ) (n+1) :=
  (Real.sqrt (n+1 : ℕ) : ℂ) • ((kernelFixedProjection (n+1)).comp
    ((Spatial.Analysis.boundedMultiplier (fun K => starRingEnd ℂ (m n K)) (Complex.continuous_conj.measurable.comp (hm n))
      (by simpa only [Complex.norm_conj] using hb n)).comp
        ((kernelCreationRaw (ordinaryKernel g) n).comp (kernelFixedInclusion n).toContinuousLinearMap)))

theorem configurationWeightedKernel_pairing (g : OneBoson) (n : ℕ)
    (u : kernelFixed (E := ℂ) n) (v : kernelFixed (E := ℂ) (n+1)) :
    ⟪configurationWeightedKernelCreation m hm hb g n u,v⟫_ℂ =
      ⟪u,configurationWeightedKernelAnnihilation m hm hb hp g n v⟫_ℂ := by
  change ⟪(Real.sqrt (n+1 : ℕ) : ℂ) • kernelSymmetrizer (n+1)
      (Spatial.Analysis.boundedMultiplier (fun K => starRingEnd ℂ (m n K)) (Complex.continuous_conj.measurable.comp (hm n))
        (by simpa only [Complex.norm_conj] using hb n) (kernelCreationRaw (ordinaryKernel g) n u)),
      (v : AmbientSector (n+1))⟫_ℂ =
    ⟪(u : AmbientSector n),(Real.sqrt (n+1 : ℕ) : ℂ) • kernelAnnihilationRaw (ordinaryKernel g) n
      (Spatial.Analysis.boundedMultiplier (m n) (hm n) (hb n) v)⟫_ℂ
  rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal,kernelSymmetrizer_pairing,
    kernelSymmetrizer_of_fixed _ _ v.property,boundedConfigurationMultiplier_pairing,kernelRaw_pairing]

/-- Identification with the actual sector adjoint; no proposed creation
formula is assumed in defining the annihilator or its domain. -/
theorem configurationWeightedSectorCreation_kernel (g : OneBoson) (n : ℕ) (u : Sector n) :
    SpatialInteraction.physicalSector (n+1) (configurationWeightedSectorCreation m hm hb hp g n u) =
      (Real.sqrt (n+1 : ℕ) : ℂ) • kernelSymmetrizer (n+1)
        (Spatial.Analysis.boundedMultiplier (fun K => starRingEnd ℂ (m n K)) (Complex.continuous_conj.measurable.comp (hm n))
          (by simpa only [Complex.norm_conj] using hb n)
          (kernelCreationRaw (ordinaryKernel g) n (SpatialInteraction.physicalSector n u))) := by
  let c := configurationWeightedKernelCreation m hm hb g n (ordinarySectorKernel n u)
  have he : configurationWeightedSectorCreation m hm hb hp g n u = (ordinarySectorKernel (n+1)).symm c := by
    apply ext_inner_right ℂ
    intro v
    rw [configurationWeightedSector_pairing]
    have ha : ordinarySectorKernel n (configurationWeightedSectorAnnihilation m hm hb hp g n v) =
        configurationWeightedKernelAnnihilation m hm hb hp g n (ordinarySectorKernel (n+1) v) :=
      (ordinarySectorKernel n).apply_symm_apply _
    have hi := (ordinarySectorKernel n).inner_map_map u
      (configurationWeightedSectorAnnihilation m hm hb hp g n v)
    rw [ha] at hi
    have hc := configurationWeightedKernel_pairing m hm hb hp g n
      (ordinarySectorKernel n u) (ordinarySectorKernel (n+1) v)
    have ho := (ordinarySectorKernel (n+1)).inner_map_map ((ordinarySectorKernel (n+1)).symm c) v
    rw [LinearIsometryEquiv.apply_symm_apply] at ho
    exact hi.symm.trans (hc.symm.trans ho)
  have hphys : SpatialInteraction.physicalSector (n+1) ((ordinarySectorKernel (n+1)).symm c) =
      (c : AmbientSector (n+1)) := by
    have h := congrArg (fun w : kernelFixed (E := ℂ) (n+1) => (w : AmbientSector (n+1)))
      ((ordinarySectorKernel (n+1)).apply_symm_apply c)
    simpa only [ordinarySectorKernel_physicalSector] using h
  rw [he,hphys]
  change (Real.sqrt (n+1 : ℕ) : ℂ) • kernelSymmetrizer (n+1)
    (Spatial.Analysis.boundedMultiplier (fun K => starRingEnd ℂ (m n K)) (Complex.continuous_conj.measurable.comp (hm n))
      (by simpa only [Complex.norm_conj] using hb n)
      (kernelCreationRaw (ordinaryKernel g) n (ordinarySectorKernel n u : AmbientSector n))) = _
  rw [ordinarySectorKernel_physicalSector]

include hp in
private theorem configurationWeightedPrepend_fixed (g : OneBoson) (n : ℕ)
    (u : AmbientSector n) (hu : u ∈ symmetricSector n) (h : fixesZero n) :
    permutationL2 (n+1) h
      (Spatial.Analysis.boundedMultiplier (fun K => starRingEnd ℂ (m n K))
        (Complex.continuous_conj.measurable.comp (hm n))
        (by simpa only [Complex.norm_conj] using hb n) (prependProduct n g u)) =
      Spatial.Analysis.boundedMultiplier (fun K => starRingEnd ℂ (m n K))
        (Complex.continuous_conj.measurable.comp (hm n))
        (by simpa only [Complex.norm_conj] using hb n) (prependProduct n g u) := by
  obtain ⟨τ,rfl⟩ := (creationSpectatorEquiv n).surjective h
  let p := prependProduct n g u
  let z := Spatial.Analysis.boundedMultiplier (fun K => starRingEnd ℂ (m n K))
    (Complex.continuous_conj.measurable.comp (hm n))
    (by simpa only [Complex.norm_conj] using hb n) p
  apply Lp.ext
  have hM := Spatial.Analysis.boundedMultiplier_ae (fun K => starRingEnd ℂ (m n K))
    (Complex.continuous_conj.measurable.comp (hm n))
    (by simpa only [Complex.norm_conj] using hb n) p
  have hraw := permutationL2_ae (n+1) (extendSpectator n τ) p
  rw [prependProduct_fixed n g u hu] at hraw
  filter_upwards [permutationL2_ae (n+1) (extendSpectator n τ) z,
    (coordinatePermutation_preserving (n+1) (extendSpectator n τ)).quasiMeasurePreserving.ae hM,
    hM,hraw] with K hP hshift hZ hraw
  change starRingEnd ℂ (m n (coordinatePermutation (n+1) (extendSpectator n τ) K)) *
      p (coordinatePermutation (n+1) (extendSpectator n τ) K) =
      z (coordinatePermutation (n+1) (extendSpectator n τ) K) at hshift
  change starRingEnd ℂ (m n K) * p K = z K at hZ
  change p K = p (coordinatePermutation (n+1) (extendSpectator n τ) K) at hraw
  exact hP.trans (hshift.symm.trans (by rw [hp n τ K,← hraw]; exact hZ))

private theorem configurationWeightedPrepend_swap_ae
    (R : ∀ n, Coordinates n × Spatial.EuclideanSpace3 → ℂ) (hR : ∀ n, Measurable (R n))
    {r : ℝ} (hRb : ∀ n, ∀ᵐ p ∂(sectorMeasure n).prod (volume : Measure Spatial.EuclideanSpace3), ‖R n p‖ ≤ r)
    (hRs : ∀ n (τ : Equiv.Perm (Fin n)) Y y, R n ((fun i => Y (τ i)),y) = R n (Y,y))
    (n : ℕ) (j : Fin (n+1)) (g : OneBoson) (u : AmbientSector n) (hu : u ∈ symmetricSector n) :
    permutationL2 (n+1) (swapZero n j)
      (Spatial.Analysis.boundedMultiplier (fun K => starRingEnd ℂ (configurationWeightProfile R n K))
        (Complex.continuous_conj.measurable.comp (configurationWeightProfile_measurable R hR n))
        (by simpa only [Complex.norm_conj] using configurationWeightProfile_bound R hRb n) (prependProduct n g u)) =ᵐ[sectorMeasure (n+1)]
      (fun K => g (K j) * starRingEnd ℂ (R n ((fun i => K (j.succAbove i)),K j)) *
        u (fun i => K (j.succAbove i))) := by
  let p := prependProduct n g u
  let z := Spatial.Analysis.boundedMultiplier (fun K => starRingEnd ℂ (configurationWeightProfile R n K))
    (Complex.continuous_conj.measurable.comp (configurationWeightProfile_measurable R hR n))
    (by simpa only [Complex.norm_conj] using configurationWeightProfile_bound R hRb n) p
  have hM := Spatial.Analysis.boundedMultiplier_ae (fun K => starRingEnd ℂ (configurationWeightProfile R n K))
    (Complex.continuous_conj.measurable.comp (configurationWeightProfile_measurable R hR n))
    (by simpa only [Complex.norm_conj] using configurationWeightProfile_bound R hRb n) p
  filter_upwards [permutationL2_ae (n+1) (swapZero n j) z,
    (coordinatePermutation_preserving (n+1) (swapZero n j)).quasiMeasurePreserving.ae hM,
    permutationL2_ae (n+1) (swapZero n j) p,swap_prependProduct_ae n j g u hu]
    with K hP hshift hraw hformula
  have hc : configurationWeightProfile R n (coordinatePermutation (n+1) (swapZero n j) K) =
      R n ((fun i => K (j.succAbove i)),K j) := by
    have ht : (fun i : Fin n => K (swapZero n j i.succ)) =
        (fun i : Fin n => K (j.succAbove (swapSpectatorOrder n j i))) := by
      funext i
      rw [swapSpectatorOrder_apply]
    simp only [configurationWeightProfile,splitCoordinates_apply,Prod.swap_prod_mk,
      Fin.zero_succAbove,coordinatePermutation_apply,swapZero_zero,ht]
    exact hRs n (swapSpectatorOrder n j) (fun i => K (j.succAbove i)) (K j)
  have hv : p (coordinatePermutation (n+1) (swapZero n j) K) =
      g (K j)*u (fun i => K (j.succAbove i)) := hraw.symm.trans hformula
  change starRingEnd ℂ (configurationWeightProfile R n (coordinatePermutation (n+1) (swapZero n j) K)) *
      p (coordinatePermutation (n+1) (swapZero n j) K) =
      z (coordinatePermutation (n+1) (swapZero n j) K) at hshift
  exact hP.trans (hshift.symm.trans (by rw [hc,hv]; ring))

/-- The source's exact creation sum over deleted slots, including the
complex conjugate coefficient and the original scalar-vacuum input. -/
theorem configurationWeightedSectorCreation_formula
    (R : ∀ n, Coordinates n × Spatial.EuclideanSpace3 → ℂ) (hR : ∀ n, Measurable (R n))
    {r : ℝ} (hRb : ∀ n, ∀ᵐ p ∂(sectorMeasure n).prod (volume : Measure Spatial.EuclideanSpace3), ‖R n p‖ ≤ r)
    (hRs : ∀ n (τ : Equiv.Perm (Fin n)) Y y, R n ((fun i => Y (τ i)),y) = R n (Y,y))
    (g : OneBoson) (n : ℕ) (u : Sector n) :
    SpatialInteraction.physicalSector (n+1)
      (configurationWeightedSectorCreation (configurationWeightProfile R)
        (configurationWeightProfile_measurable R hR) (configurationWeightProfile_bound R hRb)
        (configurationWeightProfile_permutation R hRs) g n u) =ᵐ[sectorMeasure (n+1)]
      (fun K => ((Real.sqrt (n+1 : ℕ) : ℂ)⁻¹) *
        ∑ j : Fin (n+1), g (K j) * starRingEnd ℂ (R n ((fun i => K (j.succAbove i)),K j)) *
          SpatialInteraction.physicalSector n u (fun i => K (j.succAbove i))) := by
  let z := Spatial.Analysis.boundedMultiplier (fun K => starRingEnd ℂ (configurationWeightProfile R n K))
    (Complex.continuous_conj.measurable.comp (configurationWeightProfile_measurable R hR n))
    (by simpa only [Complex.norm_conj] using configurationWeightProfile_bound R hRb n)
    (prependProduct n g (SpatialInteraction.physicalSector n u))
  have hu : SpatialInteraction.physicalSector n u ∈ symmetricSector n := by
    have h := (ordinaryKernelFixed_iff n _).mp (ordinarySectorKernel n u).property
    simpa only [ordinarySectorKernel_physicalSector] using h
  have he : SpatialInteraction.physicalSector (n+1)
      (configurationWeightedSectorCreation (configurationWeightProfile R)
        (configurationWeightProfile_measurable R hR) (configurationWeightProfile_bound R hRb)
        (configurationWeightProfile_permutation R hRs) g n u) =
        (Real.sqrt (n+1 : ℕ) : ℂ)⁻¹ •
          ∑ j : Fin (n+1), permutationL2 (n+1) (swapZero n j) z := by
    rw [configurationWeightedSectorCreation_kernel,ordinaryKernelSymmetrizer,ordinaryKernelCreationRaw]
    change (Real.sqrt (n+1 : ℕ) : ℂ) • symmetrizer (n+1) z = _
    rw [symmetrizer_spectator_average n z
      (configurationWeightedPrepend_fixed (configurationWeightProfile R)
        (configurationWeightProfile_measurable R hR) (configurationWeightProfile_bound R hRb)
        (configurationWeightProfile_permutation R hRs) g n (SpatialInteraction.physicalSector n u) hu),smul_smul]
    congr 1
    have h := congrArg (fun t : ℝ => (t : ℂ)) (creation_sqrt_coefficient n)
    push_cast at h
    simpa only [Nat.cast_add,Nat.cast_one] using h
  rw [he]
  filter_upwards [Lp.coeFn_smul ((Real.sqrt (n+1 : ℕ) : ℂ)⁻¹)
      (∑ j : Fin (n+1), permutationL2 (n+1) (swapZero n j) z),
    finite_lp_sum_ae (sectorMeasure (n+1)) Finset.univ
      (fun j => permutationL2 (n+1) (swapZero n j) z),
    ae_all_iff.mpr (fun j => configurationWeightedPrepend_swap_ae R hR hRb hRs n j g
      (SpatialInteraction.physicalSector n u) hu)] with K hs hsum hj
  simp only [Pi.smul_apply] at hs
  rw [hs,hsum,smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => hj j)

end Spatial.Bosons

end
end

section

/-! Continuous configuration-weighted maps on the existing COMPLETE number
form graph. The original inclusion, number operator, and scalar vacuum stay
unchanged. Literal kernel formulas are supplied by ConfigurationWeightedFieldKernels. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ENNReal Classical
namespace Spatial.Bosons
variable (m : ∀ n, Coordinates (n+1) → ℂ) (hm : ∀ n, Measurable (m n))
  {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ∀ᵐ K ∂sectorMeasure (n+1), ‖m n K‖ ≤ r)
  (hp : ∀ n (τ : Equiv.Perm (Fin n)) K,
    m n (coordinatePermutation (n+1) (extendSpectator n τ) K) = m n K)

private def configurationAnnihilationHalfInput (g : OneBoson) :
    PhononNumberFormGraph →ₗ[ℂ] (configurationWeightedAnnihilation m hm hb hp g).domain where
  toFun u := ⟨(numberHalfWeightedInput u).val,
    configurationWeightedAnnihilation_mem m hm hr hb hp g (numberHalfWeightedInput u)⟩
  map_add' u v := Subtype.ext ((numberDomainEmbedding (1/2) (by norm_num)).map_add u v)
  map_smul' c u := Subtype.ext ((numberDomainEmbedding (1/2) (by norm_num)).map_smul c u)

private def configurationAnnihilationHalfLinear (g : OneBoson) : PhononNumberFormGraph →ₗ[ℂ] BosonicFockSpace :=
  (configurationWeightedAnnihilation m hm hb hp g).toFun.comp (configurationAnnihilationHalfInput m hm hr hb hp g)

private theorem configurationAnnihilationHalf_bound (g : OneBoson) (u : PhononNumberFormGraph) :
    ‖configurationAnnihilationHalfLinear m hm hr hb hp g u‖ ≤ (‖g‖*r)*‖u‖ := by
  have h := configurationWeightedAnnihilation_norm m hm hr hb hp g (numberHalfWeightedInput u)
  exact h.trans (mul_le_mul_of_nonneg_left (numberHalfLinear_norm u) (mul_nonneg (norm_nonneg g) hr))

def configurationWeightedAnnihilationHalfMap (g : OneBoson) : PhononNumberFormGraph →L[ℂ] BosonicFockSpace :=
  (configurationAnnihilationHalfLinear m hm hr hb hp g).mkContinuous (‖g‖*r)
    (configurationAnnihilationHalf_bound m hm hr hb hp g)

@[simp] theorem configurationWeightedAnnihilationHalfMap_apply (g : OneBoson) (u : PhononNumberFormGraph) :
    configurationWeightedAnnihilationHalfMap m hm hr hb hp g u =
      configurationWeightedAnnihilation m hm hb hp g
        ⟨(numberHalfWeightedInput u).val,configurationWeightedAnnihilation_mem m hm hr hb hp g (numberHalfWeightedInput u)⟩ := rfl

private def configurationCreationHalfInput (g : OneBoson) :
    PhononNumberFormGraph →ₗ[ℂ] (configurationWeightedCreation m hm hb hp g).domain where
  toFun u := ⟨(show (shiftedNumberPower Sector (1/2)).domain from u).val,
    configurationWeightedCreation_mem m hm hr hb hp g (show (shiftedNumberPower Sector (1/2)).domain from u)⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

private def configurationCreationHalfLinear (g : OneBoson) : PhononNumberFormGraph →ₗ[ℂ] BosonicFockSpace :=
  (configurationWeightedCreation m hm hb hp g).toFun.comp (configurationCreationHalfInput m hm hr hb hp g)

private theorem configurationCreationHalf_bound (g : OneBoson) (u : PhononNumberFormGraph) :
    ‖configurationCreationHalfLinear m hm hr hb hp g u‖ ≤ (‖g‖*r)*‖u‖ := by
  let v : (shiftedNumberPower Sector (1/2)).domain := u
  have hn : ‖shiftedNumberPower Sector (1/2) v‖ = ‖u‖ := by
    rw [Spatial.HilbertSpace.weightedDomain_norm]
    rfl
  have h := configurationWeightedCreation_norm m hm hr hb hp g v
  rw [hn] at h
  exact h

def configurationWeightedCreationHalfMap (g : OneBoson) : PhononNumberFormGraph →L[ℂ] BosonicFockSpace :=
  (configurationCreationHalfLinear m hm hr hb hp g).mkContinuous (‖g‖*r)
    (configurationCreationHalf_bound m hm hr hb hp g)

@[simp] theorem configurationWeightedCreationHalfMap_apply (g : OneBoson) (u : PhononNumberFormGraph) :
    configurationWeightedCreationHalfMap m hm hr hb hp g u =
      configurationWeightedCreation m hm hb hp g
        ⟨(show (shiftedNumberPower Sector (1/2)).domain from u).val,
          configurationWeightedCreation_mem m hm hr hb hp g (show (shiftedNumberPower Sector (1/2)).domain from u)⟩ := rfl

theorem configurationWeightedAnnihilationHalfMap_norm (g : OneBoson) :
    ‖configurationWeightedAnnihilationHalfMap m hm hr hb hp g‖ ≤ ‖g‖*r :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg g) hr)
    (configurationAnnihilationHalf_bound m hm hr hb hp g)

theorem configurationWeightedCreationHalfMap_norm (g : OneBoson) :
    ‖configurationWeightedCreationHalfMap m hm hr hb hp g‖ ≤ ‖g‖*r :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg g) hr)
    (configurationCreationHalf_bound m hm hr hb hp g)

end Spatial.Bosons

end
end
