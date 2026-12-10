import StrongCoupling.Spatial.Fourier.BoundedMomentum

/-!
# Field Invariance
-/

section

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal Topology
namespace SpatialInteraction
open Spatial Spatial.Bosons Spatial.Forms

theorem configurationBall_exhausts (n : ℕ) (k : Spatial.Bosons.Coordinates n) :
    ∀ᶠ R : ℕ in atTop, k ∈ configurationBall n (R : ℝ) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (∑ i : Fin n, ‖k i‖))] with R hR
  intro i
  exact (Finset.single_le_sum (fun j _ => norm_nonneg (k j)) (Finset.mem_univ i)).trans hR

def unweightedSectorCoordinates (n : ℕ) :=
  Spatial.HilbertSpace.WeightedL2.coordinates (H := ℂ)
    (w := fun _ : Spatial.Bosons.Coordinates n => (1 : ℝ)) (μ := Spatial.Bosons.sectorMeasure n)

theorem physicalSector_momentumCutoff (R : ℝ) (n : ℕ) (u : Spatial.Bosons.Sector n) :
    physicalSector n (sectorMomentumCutoff R n u) =
      unweightedSectorCoordinates n
        (Spatial.HilbertSpace.WeightedL2.cutoff (w := fun _ : Spatial.Bosons.Coordinates n => (1 : ℝ))
          (configurationBall n R) (configurationBall_measurable n R)
          ((unweightedSectorCoordinates n).symm (physicalSector n u))) := by
  apply Lp.ext
  filter_upwards [sectorMomentumCutoff_ae R n u,
    Spatial.HilbertSpace.WeightedL2.cutoff_ae (w := fun _ : Spatial.Bosons.Coordinates n => (1 : ℝ))
      (configurationBall n R) (configurationBall_measurable n R)
      ((unweightedSectorCoordinates n).symm (physicalSector n u))] with k hk hc
  change (configurationBall n R).indicator (physicalSector n u : _ → ℂ) k = _ at hc
  rw [← hk]
  calc
    _ = (configurationBall n R).indicator (physicalSector n u : _ → ℂ) k := by
      by_cases hm : k ∈ configurationBall n R <;> simp [configurationIndicator, hm]
    _ = _ := hc

theorem sectorMomentumCutoff_tendsto (n : ℕ) (u : Spatial.Bosons.Sector n) :
    Tendsto (fun R : ℕ => sectorMomentumCutoff (R : ℝ) n u) atTop (𝓝 u) := by
  apply (physicalSector n).isometry.tendsto_nhds_iff.mpr
  have ht := Spatial.HilbertSpace.WeightedL2.cutoff_tendsto
    (w := fun _ : Spatial.Bosons.Coordinates n => (1 : ℝ))
    (fun R : ℕ => configurationBall n (R : ℝ))
    (fun R => configurationBall_measurable n (R : ℝ))
    (Eventually.of_forall (configurationBall_exhausts n))
    ((unweightedSectorCoordinates n).symm (physicalSector n u))
  have hc := (unweightedSectorCoordinates n).continuous.continuousAt.tendsto.comp ht
  simpa only [Function.comp_def, ← physicalSector_momentumCutoff,
    LinearIsometryEquiv.apply_symm_apply] using hc

def boundedMomentumFiber (R n : ℕ) : Spatial.Bosons.Sector n →L[ℂ] Spatial.Bosons.Sector n :=
  if n ≤ R then sectorMomentumCutoff (R : ℝ) n else 0

theorem boundedMomentumFiber_norm (R n : ℕ) : ‖boundedMomentumFiber R n‖ ≤ 1 := by
  unfold boundedMomentumFiber
  split_ifs
  · exact sectorMomentumCutoff_norm _ _
  · simp

theorem boundedMomentumFiber_tendsto (n : ℕ) (u : Spatial.Bosons.Sector n) :
    Tendsto (fun R => boundedMomentumFiber R n u) atTop (𝓝 u) := by
  apply (sectorMomentumCutoff_tendsto n u).congr'
  filter_upwards [eventually_ge_atTop n] with R hR
  simp only [boundedMomentumFiber, ite_eq_left hR]

theorem boundedMomentumProjection_tendsto (u : Spatial.Bosons.BosonicFockSpace) :
    Tendsto (fun R => boundedMomentumProjection R R u) atTop (𝓝 u) := by
  have ht := Spatial.HilbertSpace.diagonalMap_tendsto boundedMomentumFiber boundedMomentumFiber_norm
    boundedMomentumFiber_tendsto u
  have he (R : ℕ) : Spatial.HilbertSpace.diagonalMap (boundedMomentumFiber R) zero_le_one
      (boundedMomentumFiber_norm R) u = boundedMomentumProjection R R u := by
    apply lp.ext
    funext n
    change boundedMomentumFiber R n (u n) = _
    rw [boundedMomentumProjection_apply]
    unfold boundedMomentumFiber
    split_ifs <;> rfl
  simpa only [he] using ht

theorem boundedMomentumCore_dense : Dense (boundedMomentumCore : Set Spatial.Bosons.BosonicFockSpace) := by
  intro u
  apply mem_closure_of_tendsto (boundedMomentumProjection_tendsto u)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with R hR
  exact ⟨R,R,hR,hR,boundedMomentumProjection_idempotent R R u⟩

theorem numberFormEmbedding_boundedMomentumProjection (M R : ℕ) (x : NumberFormSpace) :
    numberFormEmbedding (show NumberFormSpace from boundedMomentumProjection M R x) =
      boundedMomentumProjection M R (numberFormEmbedding x) := by
  apply lp.ext
  funext n
  rw [numberFormEmbedding_apply]
  change (↑(((n : ℝ)+1)^(-(1/2 : ℝ))) : ℂ) •
    (boundedMomentumProjection M R (show Spatial.Bosons.BosonicFockSpace from x)) n =
      boundedMomentumProjection M R (numberFormEmbedding x) n
  rw [boundedMomentumProjection_apply, boundedMomentumProjection_apply, numberFormEmbedding_apply]
  by_cases hn : n ≤ M
  · simp only [ite_eq_left hn, map_smul]
  · simp only [ite_eq_right hn, smul_zero]

theorem coreNumberLift_denseRange : DenseRange coreNumberLift := by
  intro x
  let v : ℕ → NumberFormSpace := fun R => boundedMomentumProjection R R x
  have ht : Tendsto v atTop (𝓝 x) := boundedMomentumProjection_tendsto x
  apply mem_closure_of_tendsto ht
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with R hR
  have hu : numberFormEmbedding (v R) ∈ boundedMomentumCore := by
    rw [numberFormEmbedding_boundedMomentumProjection]
    exact ⟨R,R,hR,hR,boundedMomentumProjection_idempotent R R (numberFormEmbedding x)⟩
  refine ⟨⟨numberFormEmbedding (v R),hu⟩,?_⟩
  apply numberFormEmbedding_injective
  exact coreNumberLift_embedding _

end SpatialInteraction

end
end

section

/-! Annihilation: the retained canonical annihilation field, characterized by its
literal almost-everywhere core sections. No fixed-momentum evaluation map is
introduced. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace SpatialInteraction
open Spatial Spatial.Bosons Spatial.Forms

/-- The source core formula, including one common outer null set for all
particle sectors and the literal distinguished-coordinate representative. -/
def HasCoreAnnihilationFormula
    (A : NumberFormSpace →L[ℂ] Lp Spatial.Bosons.BosonicFockSpace 2 (volume : Measure Spatial.EuclideanSpace3)) : Prop :=
  ∀ u : boundedMomentumCore, ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3), ∀ n,
    (Spatial.Bosons.kernelFixedInclusion n
      (Spatial.Bosons.ordinarySectorKernel n ((A (coreNumberLift u) k) n)) : Spatial.Bosons.AmbientSector n)
      =ᵐ[Spatial.Bosons.sectorMeasure n]
        (fun K => (Real.sqrt (n+1 : ℕ) : ℂ) •
          Spatial.Bosons.sectorInclusion n ((u : Spatial.Bosons.BosonicFockSpace) (n+1))
            ((Spatial.Bosons.splitCoordinates n 0).symm (k,K)))

theorem annihilationField_core_formula : HasCoreAnnihilationFormula annihilationField := by
  intro u
  simpa only [coreNumberLift_embedding] using
    annihilationField_representative_common_ae (coreNumberLift u)

theorem coreAnnihilationFormula_agreement
    (A : NumberFormSpace →L[ℂ] Lp Spatial.Bosons.BosonicFockSpace 2 (volume : Measure Spatial.EuclideanSpace3))
    (hA : HasCoreAnnihilationFormula A) (u : boundedMomentumCore) :
    A (coreNumberLift u) = annihilationField (coreNumberLift u) := by
  apply Lp.ext
  filter_upwards [hA u, annihilationField_core_formula u] with k hk hcanonical
  apply lp.ext
  funext n
  apply (Spatial.Bosons.ordinarySectorKernel n).injective
  apply (Spatial.Bosons.kernelFixedInclusion n).injective
  exact Lp.ext ((hk n).trans (hcanonical n).symm)

/-- Uniqueness uses density in the actual number graph norm. -/
theorem annihilationField_unique
    (A : NumberFormSpace →L[ℂ] Lp Spatial.Bosons.BosonicFockSpace 2 (volume : Measure Spatial.EuclideanSpace3))
    (hA : HasCoreAnnihilationFormula A) : A = annihilationField := by
  apply DFunLike.ext'
  apply A.continuous.ext_on coreNumberLift_denseRange annihilationField.continuous
  rintro x ⟨u, rfl⟩
  exact coreAnnihilationFormula_agreement A hA u

theorem existsUnique_coreAnnihilationField :
    ∃! A : NumberFormSpace →L[ℂ] Lp Spatial.Bosons.BosonicFockSpace 2 (volume : Measure Spatial.EuclideanSpace3),
      HasCoreAnnihilationFormula A :=
  ⟨annihilationField, annihilationField_core_formula, fun A hA => annihilationField_unique A hA⟩

theorem coreAnnihilationField_norm_sq (x : NumberFormSpace) :
    ‖annihilationField x‖ ^ 2 =
      ∑' n : ℕ, (n : ℝ) * ‖numberFormEmbedding x n‖ ^ 2 :=
  (annihilationField_norm_sq x).trans (numberFormRoot_norm x)

theorem coreAnnihilationField_numberRoot_norm (x : NumberFormSpace) :
    ‖annihilationField x‖ ^ 2 =
      ‖Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2) (numberFormRootInput x)‖ ^ 2 :=
  annihilationField_norm_sq x

theorem coreAnnihilationField_projection (m : ℕ) (x : NumberFormSpace) :
    annihilationField (numberFormHighProjection (m+1) x) =
      (highSectorProjection m).compLp (annihilationField x) :=
  annihilationField_highProjection m x

theorem coreAnnihilationField_vacuum : annihilationField numberVacuumLift = 0 :=
  annihilationField_vacuum

theorem coreAnnihilationField_oneParticle (f : Spatial.OnePhonon) :
    ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3),
      annihilationField (numberOneParticleLift f) k = f k • Spatial.Bosons.vacuum :=
  annihilationField_oneParticle_ae f

end SpatialInteraction

end
end

section

/-! Actual smeared fields preserve the bounded momentum, finite sector core. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace SpatialInteraction
open Spatial Spatial.Bosons Spatial.Forms

theorem kernelRepresentative_physical (n : ℕ) (u : Spatial.Bosons.Sector n) :
    Spatial.Bosons.kernelFixedInclusion n (Spatial.Bosons.ordinarySectorKernel n u) =
      physicalSector n u := by
  cases n <;> rfl

theorem ae_coordinate_deleted (n : ℕ) (j : Fin (n+1))
    {p : Spatial.EuclideanSpace3 → Prop} {q : Spatial.Bosons.Coordinates n → Prop}
    (hp : ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3), p k)
    (hq : ∀ᵐ k ∂Spatial.Bosons.sectorMeasure n, q k) :
    ∀ᵐ k ∂Spatial.Bosons.sectorMeasure (n+1), p (k j) ∧ q (fun i => k (j.succAbove i)) := by
  have hp' := (Spatial.Bosons.splitCoordinates_preserving n j).quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_fst (μ := (volume : Measure Spatial.EuclideanSpace3))
      (ν := Spatial.Bosons.sectorMeasure n)).ae hp)
  have hq' := (Spatial.Bosons.splitCoordinates_preserving n j).quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure Spatial.EuclideanSpace3))
      (ν := Spatial.Bosons.sectorMeasure n)).ae hq)
  simpa only [Spatial.Bosons.splitCoordinates_apply] using hp'.and hq'

theorem configurationBall_of_coordinate_deleted (n : ℕ) (j : Fin (n+1))
    (k : Spatial.Bosons.Coordinates (n+1)) (R S : ℝ)
    (hj : ‖k j‖ ≤ S) (hrest : (fun i => k (j.succAbove i)) ∈ configurationBall n R) :
    k ∈ configurationBall (n+1) (max R S) := by
  intro i
  rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨l,rfl⟩
  · exact hj.trans (le_max_right _ _)
  · exact (hrest l).trans (le_max_left _ _)

theorem sectorCreation_bounded_support (f : Spatial.OnePhonon) (n : ℕ)
    (u : Spatial.Bosons.Sector n) (R S : ℝ)
    (hf : ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3), S < ‖k‖ → f k = 0)
    (hu : ∀ᵐ k ∂Spatial.Bosons.sectorMeasure n,
      k ∉ configurationBall n R → physicalSector n u k = 0) :
    ∀ᵐ k ∂Spatial.Bosons.sectorMeasure (n+1),
      k ∉ configurationBall (n+1) (max R S) →
        physicalSector (n+1)
          (Spatial.Bosons.sectorCreation Spatial.Bosons.ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) n u) k = 0 := by
  classical
  have hslots := ae_all_iff.mpr (fun j : Fin (n+1) => ae_coordinate_deleted n j hf hu)
  filter_upwards [Spatial.Bosons.ordinaryCreationSector_ae f n u, hslots] with k hk hs
  intro hout
  change Spatial.Bosons.sectorInclusion n
    (Spatial.Bosons.sectorCreation Spatial.Bosons.ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) n u) k = 0
  rw [hk]
  suffices hz : (∑ j : Fin (n+1), f (k j) *
      (Spatial.Bosons.ordinarySectorKernel n u : Spatial.Bosons.AmbientSector n)
        (fun i => k (j.succAbove i))) = 0 by rw [hz, mul_zero]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : S < ‖k j‖
  · rw [(hs j).1 hj, zero_mul]
  · have hrest : (fun i => k (j.succAbove i)) ∉ configurationBall n R := by
      intro hrest
      exact hout (configurationBall_of_coordinate_deleted n j k R S (le_of_not_gt hj) hrest)
    have hz := (hs j).2 hrest
    have he := kernelRepresentative_physical n u
    have he' := congrArg (fun v : Spatial.Bosons.AmbientSector n => v (fun i => k (j.succAbove i))) he
    have hz' : (Spatial.Bosons.ordinarySectorKernel n u : Spatial.Bosons.AmbientSector n)
        (fun i => k (j.succAbove i)) = 0 := he'.trans hz
    rw [hz', mul_zero]

theorem sectorMomentumCutoff_fixed_iff (R : ℝ) (n : ℕ) (u : Spatial.Bosons.Sector n) :
    sectorMomentumCutoff R n u = u ↔
      ∀ᵐ k ∂Spatial.Bosons.sectorMeasure n,
        k ∉ configurationBall n R → physicalSector n u k = 0 := by
  constructor
  · intro he
    have h := sectorMomentumCutoff_ae R n u
    rw [he] at h
    filter_upwards [h] with k hk
    intro hout
    have hi : configurationIndicator n R k = 0 := by simp [configurationIndicator, hout]
    rw [hi, zero_smul] at hk
    exact hk.symm
  · intro hs
    apply (physicalSector n).injective
    apply Lp.ext
    filter_upwards [sectorMomentumCutoff_ae R n u, hs] with k hk hs
    by_cases hm : k ∈ configurationBall n R
    · have hi : configurationIndicator n R k = 1 := by simp [configurationIndicator, hm]
      simpa only [hi, one_smul] using hk.symm
    · have hi : configurationIndicator n R k = 0 := by simp [configurationIndicator, hm]
      rw [hi, zero_smul] at hk
      exact hk.symm.trans (hs hm).symm

theorem sectorCurrying_bounded_support (n : ℕ) (u : Spatial.Bosons.Sector (n+1)) (R : ℝ)
    (hu : ∀ᵐ K ∂Spatial.Bosons.sectorMeasure (n+1),
      K ∉ configurationBall (n+1) R → physicalSector (n+1) u K = 0) :
    ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3), ∀ᵐ K ∂Spatial.Bosons.sectorMeasure n,
      K ∉ configurationBall n R → physicalSector n (sectorCurrying n u k) K = 0 := by
  have hp := Measure.ae_ae_of_ae_prod
    ((Spatial.Bosons.splitCoordinates_inverse_preserving n 0).quasiMeasurePreserving.ae hu)
  filter_upwards [hp, sectorCurrying_sections n u] with k hk hs
  filter_upwards [hk, hs] with K hK hsection
  intro hout
  have hinsert : (Spatial.Bosons.splitCoordinates n 0).symm (k,K) ∉ configurationBall (n+1) R := by
    intro hi
    apply hout
    intro i
    have hh := hi ((0 : Fin (n+1)).succAbove i)
    rwa [Spatial.Bosons.insertCoordinate_succAbove] at hh
  have hz := hK hinsert
  have he := congrArg (fun v : Spatial.Bosons.AmbientSector n => v K) (kernelRepresentative_physical n (sectorCurrying n u k))
  exact he.symm.trans (hsection.trans hz)

theorem contraction_bounded_support (f : Spatial.OnePhonon) (n : ℕ)
    (q : Lp (Spatial.Bosons.Sector n) 2 (volume : Measure Spatial.EuclideanSpace3)) (R : ℝ)
    (hq : ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3), ∀ᵐ K ∂Spatial.Bosons.sectorMeasure n,
      K ∉ configurationBall n R → physicalSector n (q k) K = 0) :
    ∀ᵐ K ∂Spatial.Bosons.sectorMeasure n,
      K ∉ configurationBall n R → physicalSector n (Spatial.Bosons.contraction volume f q) K = 0 := by
  have hfix : Spatial.Bosons.amplify volume (sectorMomentumCutoff R n) q = q := by
    apply Lp.ext
    filter_upwards [Spatial.Bosons.amplify_ae volume (sectorMomentumCutoff R n) q, hq] with k hk hs
    exact hk.trans ((sectorMomentumCutoff_fixed_iff R n (q k)).mpr hs)
  apply (sectorMomentumCutoff_fixed_iff R n _).mp
  have he := contraction_natural volume (sectorMomentumCutoff R n) f q
  rw [hfix] at he
  exact he

theorem sectorAnnihilation_bounded_support (f : Spatial.OnePhonon) (n : ℕ)
    (u : Spatial.Bosons.Sector (n+1)) (R : ℝ)
    (hu : ∀ᵐ K ∂Spatial.Bosons.sectorMeasure (n+1),
      K ∉ configurationBall (n+1) R → physicalSector (n+1) u K = 0) :
    ∀ᵐ K ∂Spatial.Bosons.sectorMeasure n,
      K ∉ configurationBall n R → physicalSector n
        (Spatial.Bosons.sectorAnnihilation Spatial.Bosons.ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) n u) K = 0 := by
  rw [ordinarySectorAnnihilation_contraction]
  apply contraction_bounded_support
  filter_upwards [sectorCurrying_bounded_support n u R hu,
    Lp.coeFn_smul (Real.sqrt (n+1 : ℕ) : ℂ) (sectorCurrying n u)] with k hk hs
  filter_upwards [hk,
    Lp.coeFn_smul (Real.sqrt (n+1 : ℕ) : ℂ) (physicalSector n (sectorCurrying n u k))] with K hK hsmul
  intro hout
  simp only [Pi.smul_apply] at hs hsmul
  rw [hs, map_smul, hsmul, hK hout, smul_zero]

theorem creationRestriction_core_succ (f : Spatial.OnePhonon) (u : boundedMomentumCore) (n : ℕ) :
    creationRestriction f (coreNumberLift u) (n+1) =
      Spatial.Bosons.sectorCreation Spatial.Bosons.ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) n
        ((u : Spatial.Bosons.BosonicFockSpace) n) := by
  rw [creationRestriction_apply, Spatial.Bosons.ordinaryCreation_succ]
  change _ = _
  change Spatial.Bosons.sectorCreation Spatial.Bosons.ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) n
    (numberFormEmbedding (coreNumberLift u) n) = _
  rw [coreNumberLift_embedding]

theorem annihilationRestriction_core_apply (f : Spatial.OnePhonon) (u : boundedMomentumCore) (n : ℕ) :
    annihilationRestriction f (coreNumberLift u) n =
      Spatial.Bosons.sectorAnnihilation Spatial.Bosons.ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) n
        ((u : Spatial.Bosons.BosonicFockSpace) (n+1)) := by
  rw [annihilationRestriction_apply, Spatial.Bosons.ordinaryAnnihilation_apply]
  change Spatial.Bosons.sectorAnnihilation Spatial.Bosons.ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) n
    (numberFormEmbedding (coreNumberLift u) (n+1)) = _
  rw [coreNumberLift_embedding]

theorem annihilationRestriction_preserves_core (f : Spatial.OnePhonon) (u : boundedMomentumCore) :
    annihilationRestriction f (coreNumberLift u) ∈ boundedMomentumCore := by
  obtain ⟨M,R,hM,hR,hfinite,hsupport⟩ := boundedMomentumCore_support u
  apply boundedMomentumCore_mem_of_support M R hM hR
  · intro n hn
    rw [annihilationRestriction_core_apply, hfinite (n+1) (by omega), map_zero]
  · intro n
    rw [annihilationRestriction_core_apply]
    exact sectorAnnihilation_bounded_support f n _ R (hsupport (n+1))

theorem creationRestriction_preserves_core (f : Spatial.OnePhonon) (u : boundedMomentumCore)
    (S : ℕ) (hS : 1 ≤ S)
    (hf : ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3), (S : ℝ) < ‖k‖ → f k = 0) :
    creationRestriction f (coreNumberLift u) ∈ boundedMomentumCore := by
  obtain ⟨M,R,hM,hR,hfinite,hsupport⟩ := boundedMomentumCore_support u
  apply boundedMomentumCore_mem_of_support (M+1) (max R S) (by omega) (hR.trans (le_max_left _ _))
  · intro n hn
    cases n with
    | zero => omega
    | succ n => rw [creationRestriction_core_succ, hfinite n (by omega), map_zero]
  · intro n
    cases n with
    | zero =>
      have hz : creationRestriction f (coreNumberLift u) 0 = 0 := by
        rw [creationRestriction_apply, Spatial.Bosons.ordinaryCreation_zero]
      rw [hz, map_zero]
      filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := Spatial.Bosons.sectorMeasure 0)] with k hk
      intro _
      simpa only [Pi.zero_apply] using hk
    | succ n =>
      rw [creationRestriction_core_succ]
      simpa only [Nat.cast_max] using sectorCreation_bounded_support f n _ (R : ℝ) (S : ℝ) hf (hsupport n)

end SpatialInteraction

end
end
