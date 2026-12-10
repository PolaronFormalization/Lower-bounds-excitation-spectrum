import StrongCoupling.Spatial.Fock.Fields
import StrongCoupling.Spatial.Fourier.NumberForm
import StrongCoupling.Spatial.Fourier.PhononMomentum
import StrongCoupling.Spatial.Fourier.ProductContraction
import StrongCoupling.Spatial.Fourier.SymmetricWeights

/-!
# Bounded Momentum
-/

section

/-! SmearedRestrictions: continuous restrictions of the existing maximal smeared operators.
Only the complete input graph carrier is used for continuity; maximal domains stay unchanged. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace SpatialInteraction
open Spatial Spatial.Bosons

def numberRootLinear : NumberFormSpace →ₗ[ℂ]
    (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain where
  toFun := numberFormRootInput
  map_add' x y := Subtype.ext (numberFormEmbedding.map_add x y)
  map_smul' c x := Subtype.ext (numberFormEmbedding.map_smul c x)

def annihilationRootInclusion (f : Spatial.OnePhonon) :
    (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain →ₗ[ℂ] (Spatial.Bosons.ordinaryAnnihilation f).domain :=
  Submodule.inclusion (fun u hu => (Spatial.Bosons.ordinaryAnnihilationRootInput f ⟨u,hu⟩).property)

def creationRootInclusion (f : Spatial.OnePhonon) :
    (Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2)).domain →ₗ[ℂ] (Spatial.Bosons.ordinaryCreation f).domain :=
  Submodule.inclusion (fun u hu => (Spatial.Bosons.ordinaryCreationRootInput f ⟨u,hu⟩).property)

def annihilationRestrictionLinear (f : Spatial.OnePhonon) : NumberFormSpace →ₗ[ℂ] Spatial.Bosons.BosonicFockSpace :=
  (Spatial.Bosons.ordinaryAnnihilation f).toFun.comp ((annihilationRootInclusion f).comp numberRootLinear)

def creationRestrictionLinear (f : Spatial.OnePhonon) : NumberFormSpace →ₗ[ℂ] Spatial.Bosons.BosonicFockSpace :=
  (Spatial.Bosons.ordinaryCreation f).toFun.comp ((creationRootInclusion f).comp numberRootLinear)

theorem annihilationRestrictionLinear_apply (f : Spatial.OnePhonon) (x : NumberFormSpace) :
    annihilationRestrictionLinear f x = Spatial.Bosons.ordinaryAnnihilation f
      (Spatial.Bosons.ordinaryAnnihilationRootInput f (numberFormRootInput x)) := rfl

theorem creationRestrictionLinear_apply (f : Spatial.OnePhonon) (x : NumberFormSpace) :
    creationRestrictionLinear f x = Spatial.Bosons.ordinaryCreation f
      (Spatial.Bosons.ordinaryCreationRootInput f (numberFormRootInput x)) := rfl

theorem ordinaryKernel_norm (f : Spatial.OnePhonon) : ‖Spatial.Bosons.ordinaryKernel f‖ = ‖f‖ :=
  ContinuousLinearMap.norm_toSpanSingleton (𝕜 := ℂ) f

theorem annihilationRestriction_sharp_bound (f : Spatial.OnePhonon) (x : NumberFormSpace) :
    ‖annihilationRestrictionLinear f x‖ ≤ ‖f‖ *
      ‖Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2) (numberFormRootInput x)‖ := by
  have h := Spatial.Bosons.annihilation_root_norm Spatial.Bosons.ordinarySectorKernel
    (Spatial.Bosons.ordinaryKernel f) (numberFormRootInput x)
  change ‖annihilationRestrictionLinear f x‖ ≤ ‖Spatial.Bosons.ordinaryKernel f‖ *
    ‖Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2) (numberFormRootInput x)‖ at h
  rw [ordinaryKernel_norm] at h
  exact h

theorem creationRestriction_sharp_bound (f : Spatial.OnePhonon) (x : NumberFormSpace) :
    ‖creationRestrictionLinear f x‖ ≤ ‖f‖ *
      ‖Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector (1/2)
        (Spatial.Bosons.shiftedNumberInput Spatial.Bosons.Sector (1/2) (by positivity) (numberFormRootInput x))‖ := by
  have h := Spatial.Bosons.creation_root_norm Spatial.Bosons.ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f)
    (Spatial.Bosons.shiftedNumberInput Spatial.Bosons.Sector (1/2) (by positivity) (numberFormRootInput x))
  change ‖creationRestrictionLinear f x‖ ≤ ‖Spatial.Bosons.ordinaryKernel f‖ *
    ‖Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector (1/2)
      (Spatial.Bosons.shiftedNumberInput Spatial.Bosons.Sector (1/2) (by positivity) (numberFormRootInput x))‖ at h
  rw [ordinaryKernel_norm] at h
  exact h

theorem shiftedNumberRoot_numberForm (x : NumberFormSpace) :
    Spatial.Bosons.shiftedNumberPower Spatial.Bosons.Sector (1/2)
      (Spatial.Bosons.shiftedNumberInput Spatial.Bosons.Sector (1/2) (by positivity) (numberFormRootInput x)) =
        (show Spatial.Bosons.BosonicFockSpace from x) :=
  numberFormGraph.product_embedding x

theorem numberFormRoot_norm_le (x : NumberFormSpace) :
    ‖Spatial.Bosons.numberPower Spatial.Bosons.Sector (1/2) (numberFormRootInput x)‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have h := numberForm_norm_identity x
  nlinarith [sq_nonneg ‖numberFormEmbedding x‖]

theorem annihilationRestriction_bound (f : Spatial.OnePhonon) (x : NumberFormSpace) :
    ‖annihilationRestrictionLinear f x‖ ≤ ‖f‖ * ‖x‖ :=
  (annihilationRestriction_sharp_bound f x).trans
    (mul_le_mul_of_nonneg_left (numberFormRoot_norm_le x) (norm_nonneg f))

theorem creationRestriction_bound (f : Spatial.OnePhonon) (x : NumberFormSpace) :
    ‖creationRestrictionLinear f x‖ ≤ ‖f‖ * ‖x‖ := by
  have h := creationRestriction_sharp_bound f x
  rw [shiftedNumberRoot_numberForm] at h
  exact h

def annihilationRestriction (f : Spatial.OnePhonon) : NumberFormSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace :=
  (annihilationRestrictionLinear f).mkContinuous ‖f‖ (annihilationRestriction_bound f)

def creationRestriction (f : Spatial.OnePhonon) : NumberFormSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace :=
  (creationRestrictionLinear f).mkContinuous ‖f‖ (creationRestriction_bound f)

theorem annihilationRestriction_opNorm (f : Spatial.OnePhonon) : ‖annihilationRestriction f‖ ≤ ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f)
  intro x
  change ‖annihilationRestrictionLinear f x‖ ≤ ‖f‖ * ‖x‖
  exact annihilationRestriction_bound f x

theorem creationRestriction_opNorm (f : Spatial.OnePhonon) : ‖creationRestriction f‖ ≤ ‖f‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f)
  intro x
  change ‖creationRestrictionLinear f x‖ ≤ ‖f‖ * ‖x‖
  exact creationRestriction_bound f x

theorem annihilationRestriction_apply (f : Spatial.OnePhonon) (x : NumberFormSpace) :
    annihilationRestriction f x = Spatial.Bosons.ordinaryAnnihilation f
      (Spatial.Bosons.ordinaryAnnihilationRootInput f (numberFormRootInput x)) := rfl

theorem creationRestriction_apply (f : Spatial.OnePhonon) (x : NumberFormSpace) :
    creationRestriction f x = Spatial.Bosons.ordinaryCreation f
      (Spatial.Bosons.ordinaryCreationRootInput f (numberFormRootInput x)) := rfl

def fieldRestriction (f : Spatial.OnePhonon) : NumberFormSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace :=
  annihilationRestriction f + creationRestriction f

theorem fieldRestriction_eq_ordinaryField (f : Spatial.OnePhonon) (x : NumberFormSpace) :
    fieldRestriction f x = Spatial.Bosons.ordinaryField f (numberFormRootInput x) := by
  change Spatial.Bosons.ordinaryAnnihilation f (Spatial.Bosons.ordinaryAnnihilationRootInput f (numberFormRootInput x)) +
    Spatial.Bosons.ordinaryCreation f (Spatial.Bosons.ordinaryCreationRootInput f (numberFormRootInput x)) = _
  exact (Spatial.Bosons.ordinaryField_action f (numberFormRootInput x)).symm

theorem ordinaryKernel_adjoint (f : Spatial.OnePhonon) :
    (Spatial.Bosons.ordinaryKernel f).adjoint = Spatial.Bosons.contraction volume f := by
  ext g
  change (ContinuousLinearMap.toSpanSingleton ℂ f).adjoint g = _
  rw [ContinuousLinearMap.adjoint_toSpanSingleton]
  exact (contraction_scalar volume f g).symm

theorem kernelAnnihilationRaw_contraction (f : Spatial.OnePhonon) (n : ℕ)
    (v : Spatial.Bosons.AmbientSector (n+1)) :
    Spatial.Bosons.kernelAnnihilationRaw (Spatial.Bosons.ordinaryKernel f) n v =
      Spatial.Bosons.contraction volume f (ambientCurrying n v) := by
  change Spatial.Bosons.amplify (Spatial.Bosons.sectorMeasure n) (Spatial.Bosons.ordinaryKernel f).adjoint
    ((Spatial.Bosons.productUnitary (E := ℂ) (Spatial.Bosons.sectorMeasure n) volume).symm
      (Spatial.Bosons.swapProduct volume (Spatial.Bosons.sectorMeasure n) (Spatial.Bosons.splitUnitary n 0 v))) =
    Spatial.Bosons.contraction volume f
      ((Spatial.Bosons.productUnitary (E := ℂ) volume (Spatial.Bosons.sectorMeasure n)).symm (Spatial.Bosons.splitUnitary n 0 v))
  rw [ordinaryKernel_adjoint, ← Spatial.Bosons.spectatorContraction_identification]
  exact (contraction_inverseProduct_swap volume (Spatial.Bosons.sectorMeasure n) f
    (Spatial.Bosons.splitUnitary n 0 v)).symm

theorem ordinarySectorAnnihilation_contraction (f : Spatial.OnePhonon) (n : ℕ)
    (u : Spatial.Bosons.Sector (n+1)) :
    Spatial.Bosons.sectorAnnihilation Spatial.Bosons.ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) n u =
      Spatial.Bosons.contraction volume f
        ((Real.sqrt (n+1 : ℕ) : ℂ) • sectorCurrying n u) := by
  let J : Spatial.Bosons.Sector n →ₗᵢ[ℂ] Spatial.Bosons.AmbientSector n :=
    (Spatial.Bosons.kernelFixedInclusion n).comp (Spatial.Bosons.ordinarySectorKernel n).toLinearIsometry
  apply J.injective
  have hJ : Spatial.Bosons.amplify volume J.toContinuousLinearMap (sectorCurrying n u) =
      rawSectorCurrying n u := by
    apply Lp.ext
    filter_upwards [Spatial.Bosons.amplify_ae volume J.toContinuousLinearMap (sectorCurrying n u),
      sectorCurrying_kernelRepresentative_ae n u] with k hk hr
    rw [hk]
    exact hr
  have hleft : J (Spatial.Bosons.sectorAnnihilation Spatial.Bosons.ordinarySectorKernel
      (Spatial.Bosons.ordinaryKernel f) n u) =
      (Real.sqrt (n+1 : ℕ) : ℂ) • Spatial.Bosons.contraction volume f (rawSectorCurrying n u) := by
    change Spatial.Bosons.kernelFixedInclusion n (Spatial.Bosons.ordinarySectorKernel n
      ((Spatial.Bosons.ordinarySectorKernel n).symm (Spatial.Bosons.kernelAnnihilation
        (Spatial.Bosons.ordinaryKernel f) n (Spatial.Bosons.ordinarySectorKernel (n+1) u)))) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    change (Spatial.Bosons.kernelAnnihilation (Spatial.Bosons.ordinaryKernel f) n
      (Spatial.Bosons.ordinarySectorKernel (n+1) u) : Spatial.Bosons.KernelSector ℂ n) = _
    rw [Spatial.Bosons.kernelAnnihilation_value]
    have hv : (Spatial.Bosons.ordinarySectorKernel (n+1) u : Spatial.Bosons.KernelSector ℂ (n+1)) =
        Spatial.Bosons.sectorInclusion n u := rfl
    rw [hv, kernelAnnihilationRaw_contraction]
    rfl
  have hright : J (Spatial.Bosons.contraction volume f
      ((Real.sqrt (n+1 : ℕ) : ℂ) • sectorCurrying n u)) =
      (Real.sqrt (n+1 : ℕ) : ℂ) • Spatial.Bosons.contraction volume f (rawSectorCurrying n u) := by
    change J.toContinuousLinearMap (Spatial.Bosons.contraction volume f
      ((Real.sqrt (n+1 : ℕ) : ℂ) • sectorCurrying n u)) = _
    rw [contraction_natural, map_smul, hJ, map_smul]
  exact hleft.trans hright.symm

/-- Actual maximal annihilation on the physical root-number input equals the retained
Bochner contraction of the new momentum-indexed field. -/
theorem annihilationRestriction_eq_contraction (f : Spatial.OnePhonon) (x : NumberFormSpace) :
    annihilationRestriction f x = Spatial.Bosons.contraction volume f (annihilationField x) := by
  apply lp.ext
  funext n
  rw [annihilationRestriction_apply, Spatial.Bosons.ordinaryAnnihilation_apply]
  change Spatial.Bosons.sectorAnnihilation Spatial.Bosons.ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) n
    (numberFormEmbedding x (n+1)) = (Spatial.Bosons.contraction volume f (annihilationField x)) n
  have hn := contraction_natural volume (lp.evalCLM ℂ Spatial.Bosons.Sector 2 n) f (annihilationField x)
  have hc : Spatial.Bosons.amplify volume (lp.evalCLM ℂ Spatial.Bosons.Sector 2 n) (annihilationField x) =
      annihilationSector n x := annihilationField_component x n
  rw [hc] at hn
  calc
    _ = Spatial.Bosons.contraction volume f (annihilationSector n x) :=
      ordinarySectorAnnihilation_contraction f n (numberFormEmbedding x (n+1))
    _ = _ := hn.symm

theorem annihilationRestriction_integrable (f : Spatial.OnePhonon) (x : NumberFormSpace) :
    Integrable (fun k => (starRingEnd ℂ) (f k) • annihilationField x k) volume :=
  Spatial.Bosons.contraction_integrable volume f (annihilationField x)

theorem annihilationRestriction_integral (f : Spatial.OnePhonon) (x : NumberFormSpace) :
    annihilationRestriction f x = ∫ k, (starRingEnd ℂ) (f k) • annihilationField x k := by
  rw [annihilationRestriction_eq_contraction]
  rfl

end SpatialInteraction

end
end

section

/-! BoundedMomentum: the source's finite-particle, bounded-individual-momentum cutoffs.
Only these bounded-support core operations are used for unbounded multipliers;
no universal weighted-domain invariance is asserted. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace SpatialInteraction
open Spatial Spatial.Bosons Spatial.Forms

def configurationBall (n : ℕ) (R : ℝ) : Set (Spatial.Bosons.Coordinates n) :=
  {k | ∀ i, ‖k i‖ ≤ R}

theorem configurationBall_measurable (n : ℕ) (R : ℝ) : MeasurableSet (configurationBall n R) := by
  have he : configurationBall n R = ⋂ i : Fin n, {k : Spatial.Bosons.Coordinates n | ‖k i‖ ≤ R} := by
    ext k
    simp only [configurationBall, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [he]
  exact MeasurableSet.iInter (fun i => measurableSet_le (measurable_pi_apply i).norm measurable_const)

theorem configurationBall_permutation (n : ℕ) (R : ℝ) (τ : Equiv.Perm (Fin n))
    (k : Spatial.Bosons.Coordinates n) :
    (fun i => k (τ i)) ∈ configurationBall n R ↔ k ∈ configurationBall n R := by
  constructor
  · intro h i
    have hi := h (τ.symm i)
    simpa only [Equiv.apply_symm_apply] using hi
  · intro h i
    exact h (τ i)

def configurationIndicator (n : ℕ) (R : ℝ) : Spatial.Bosons.Coordinates n → ℂ :=
  (configurationBall n R).indicator (fun _ => 1)

theorem configurationIndicator_measurable (n : ℕ) (R : ℝ) : Measurable (configurationIndicator n R) :=
  measurable_const.indicator (configurationBall_measurable n R)

theorem configurationIndicator_bound (n : ℕ) (R : ℝ) (k : Spatial.Bosons.Coordinates n) :
    ‖configurationIndicator n R k‖ ≤ 1 := by
  by_cases h : k ∈ configurationBall n R <;> simp [configurationIndicator, h]

theorem configurationIndicator_permutation (n : ℕ) (R : ℝ) (τ : Equiv.Perm (Fin n))
    (k : Spatial.Bosons.Coordinates n) :
    configurationIndicator n R (fun i => k (τ i)) = configurationIndicator n R k := by
  by_cases h : k ∈ configurationBall n R
  · have ht := (configurationBall_permutation n R τ k).mpr h
    simp [configurationIndicator, h, ht]
  · have ht : (fun i => k (τ i)) ∉ configurationBall n R :=
      fun ht => h ((configurationBall_permutation n R τ k).mp ht)
    simp [configurationIndicator, h, ht]

theorem configurationIndicator_zero (R : ℝ) (k : Spatial.Bosons.Coordinates 0) :
    configurationIndicator 0 R k = 1 := by simp [configurationIndicator, configurationBall]

def sectorMomentumCutoff (R : ℝ) : ∀ n, Spatial.Bosons.Sector n →L[ℂ] Spatial.Bosons.Sector n
  | 0 => ContinuousLinearMap.id ℂ ℂ
  | n+1 => boundedSymmetricMultiplier (n+1) (configurationIndicator (n+1) R)
      (configurationIndicator_measurable (n+1) R) (configurationIndicator_bound (n+1) R)
      (configurationIndicator_permutation (n+1) R)

theorem sectorMomentumCutoff_norm (R : ℝ) (n : ℕ) : ‖sectorMomentumCutoff R n‖ ≤ 1 := by
  cases n with
  | zero =>
    change ‖ContinuousLinearMap.id ℂ ℂ‖ ≤ 1
    exact le_of_eq ContinuousLinearMap.norm_id
  | succ n =>
    exact boundedSymmetricMultiplier_norm (n+1) (configurationIndicator (n+1) R)
      (configurationIndicator_measurable (n+1) R) zero_le_one (configurationIndicator_bound (n+1) R)
      (configurationIndicator_permutation (n+1) R)

theorem sectorMomentumCutoff_ae (R : ℝ) (n : ℕ) (u : Spatial.Bosons.Sector n) :
    (fun k => configurationIndicator n R k • physicalSector n u k) =ᵐ[Spatial.Bosons.sectorMeasure n]
      physicalSector n (sectorMomentumCutoff R n u) := by
  cases n with
  | zero =>
    change ℂ at u
    filter_upwards [Spatial.Bosons.vacuumAdapter_ae u,
      Spatial.Bosons.vacuumAdapter_ae (sectorMomentumCutoff R 0 u)] with k hu hv
    change configurationIndicator 0 R k * Spatial.Bosons.vacuumAdapterIsometry u k =
      Spatial.Bosons.vacuumAdapterIsometry (sectorMomentumCutoff R 0 u) k
    rw [hu, hv, configurationIndicator_zero]
    change (1 : ℂ) * (u : ℂ) = (u : ℂ)
    exact one_mul _
  | succ n =>
    exact boundedSymmetricMultiplier_ae (n+1) (configurationIndicator (n+1) R)
      (configurationIndicator_measurable (n+1) R) (configurationIndicator_bound (n+1) R)
      (configurationIndicator_permutation (n+1) R) u

def momentumCutoff (R : ℝ) : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace :=
  Spatial.HilbertSpace.diagonalMap (sectorMomentumCutoff R) zero_le_one (sectorMomentumCutoff_norm R)

def boundedMomentumProjection (M R : ℕ) : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace :=
  (lowSectorProjection M).comp (momentumCutoff (R : ℝ))

theorem boundedMomentumProjection_apply (M R n : ℕ) (u : Spatial.Bosons.BosonicFockSpace) :
    boundedMomentumProjection M R u n = if n ≤ M then sectorMomentumCutoff (R : ℝ) n (u n) else 0 :=
  Spatial.Bosons.cutoff_apply Spatial.Bosons.Sector M (momentumCutoff (R : ℝ) u) n

theorem momentumCutoff_norm_le (R : ℝ) (u : Spatial.Bosons.BosonicFockSpace) : ‖momentumCutoff R u‖ ≤ ‖u‖ := by
  have h := Spatial.HilbertSpace.diagonal_norm_bound (sectorMomentumCutoff R) zero_le_one (sectorMomentumCutoff_norm R) u
  change ‖Spatial.HilbertSpace.diagonalLinear (sectorMomentumCutoff R) (sectorMomentumCutoff_norm R) u‖ ≤ ‖u‖
  simpa only [one_mul] using h

theorem boundedMomentumProjection_norm_le (M R : ℕ) (u : Spatial.Bosons.BosonicFockSpace) :
    ‖boundedMomentumProjection M R u‖ ≤ ‖u‖ :=
  (lowSectorProjection_norm_le M (momentumCutoff (R : ℝ) u)).trans (momentumCutoff_norm_le _ u)

theorem configurationBall_mono (n : ℕ) {R S : ℝ} (h : R ≤ S) :
    configurationBall n R ⊆ configurationBall n S := fun _ hk i => (hk i).trans h

theorem configurationIndicator_absorbs (n : ℕ) {R S : ℝ} (h : R ≤ S) (k : Spatial.Bosons.Coordinates n) :
    configurationIndicator n S k * configurationIndicator n R k = configurationIndicator n R k := by
  by_cases hk : k ∈ configurationBall n R
  · have hs := configurationBall_mono n h hk
    simp [configurationIndicator, hk, hs]
  · simp [configurationIndicator, hk]

theorem sectorMomentumCutoff_absorbs {R S : ℝ} (h : R ≤ S) (n : ℕ) (u : Spatial.Bosons.Sector n) :
    sectorMomentumCutoff S n (sectorMomentumCutoff R n u) = sectorMomentumCutoff R n u := by
  apply (physicalSector n).injective
  apply Lp.ext
  filter_upwards [sectorMomentumCutoff_ae S n (sectorMomentumCutoff R n u),
    sectorMomentumCutoff_ae R n u] with k hs hr
  simp only [smul_eq_mul] at hs hr
  calc
    _ = configurationIndicator n S k * physicalSector n (sectorMomentumCutoff R n u) k := hs.symm
    _ = configurationIndicator n S k * (configurationIndicator n R k * physicalSector n u k) := by rw [← hr]
    _ = (configurationIndicator n S k * configurationIndicator n R k) * physicalSector n u k :=
      (mul_assoc _ _ _).symm
    _ = configurationIndicator n R k * physicalSector n u k := by rw [configurationIndicator_absorbs n h k]
    _ = _ := hr

theorem boundedMomentumProjection_absorbs (M R N S : ℕ) (hM : M ≤ N) (hR : R ≤ S)
    (u : Spatial.Bosons.BosonicFockSpace) :
    boundedMomentumProjection N S (boundedMomentumProjection M R u) = boundedMomentumProjection M R u := by
  apply lp.ext
  funext n
  simp only [boundedMomentumProjection_apply]
  by_cases hn : n ≤ M
  · have hn' : n ≤ N := hn.trans hM
    simp only [ite_eq_left hn, ite_eq_left hn']
    exact sectorMomentumCutoff_absorbs (by exact_mod_cast hR) n (u n)
  · by_cases hn' : n ≤ N
    · simp only [ite_eq_left hn', ite_eq_right hn, map_zero]
    · simp only [ite_eq_right hn', ite_eq_right hn]

theorem boundedMomentumProjection_idempotent (M R : ℕ) (u : Spatial.Bosons.BosonicFockSpace) :
    boundedMomentumProjection M R (boundedMomentumProjection M R u) = boundedMomentumProjection M R u :=
  boundedMomentumProjection_absorbs M R M R le_rfl le_rfl u

/-- Exactly the union of the source's positive integer cutoff ranges. -/
def boundedMomentumCore : Submodule ℂ Spatial.Bosons.BosonicFockSpace where
  carrier := {u | ∃ M R : ℕ, 1 ≤ M ∧ 1 ≤ R ∧ boundedMomentumProjection M R u = u}
  zero_mem' := ⟨1,1,le_rfl,le_rfl,map_zero _⟩
  add_mem' := by
    rintro u v ⟨M,R,hM,hR,hu⟩ ⟨N,S,hN,hS,hv⟩
    refine ⟨max M N,max R S,hM.trans (le_max_left _ _),hR.trans (le_max_left _ _),?_⟩
    have hU := boundedMomentumProjection_absorbs M R (max M N) (max R S)
      (le_max_left _ _) (le_max_left _ _) u
    have hV := boundedMomentumProjection_absorbs N S (max M N) (max R S)
      (le_max_right _ _) (le_max_right _ _) v
    rw [hu] at hU
    rw [hv] at hV
    rw [map_add, hU, hV]
  smul_mem' := by
    rintro c u ⟨M,R,hM,hR,hu⟩
    refine ⟨M,R,hM,hR,?_⟩
    rw [map_smul, hu]

theorem boundedMomentumCore_mem_iff_range (u : Spatial.Bosons.BosonicFockSpace) :
    u ∈ boundedMomentumCore ↔
      ∃ M R : ℕ, 1 ≤ M ∧ 1 ≤ R ∧ u ∈ Set.range (boundedMomentumProjection M R) := by
  constructor
  · rintro ⟨M,R,hM,hR,hu⟩
    exact ⟨M,R,hM,hR,u,hu⟩
  · rintro ⟨M,R,hM,hR,v,hv⟩
    refine ⟨M,R,hM,hR,?_⟩
    have h := boundedMomentumProjection_idempotent M R v
    rwa [hv] at h

theorem boundedMomentumCore_le_finiteSector :
    boundedMomentumCore ≤ Spatial.Bosons.finiteSectorDomain Spatial.Bosons.Sector := by
  intro u hu
  obtain ⟨M,R,hM,hR,hfix⟩ := hu
  rw [← hfix]
  exact Spatial.Bosons.cutoff_mem_finiteSectorDomain Spatial.Bosons.Sector M (momentumCutoff (R : ℝ) u)

theorem boundedMomentumCore_le_numberGraph : boundedMomentumCore ≤ numberFormGraph.domain := by
  intro u hu
  exact Spatial.Bosons.finiteSectorDomain_le Spatial.Bosons.Sector (fun n => ((n : ℝ)+1)^(1/2 : ℝ))
    (boundedMomentumCore_le_finiteSector hu)

/-- Algebraic core lift with the true number graph norm. It is not asserted
continuous for the ambient norm on the unbounded union of cutoff ranges. -/
def coreNumberLift : boundedMomentumCore →ₗ[ℂ] NumberFormSpace :=
  numberFormGraph.product.comp (Submodule.inclusion boundedMomentumCore_le_numberGraph)

theorem coreNumberLift_embedding (u : boundedMomentumCore) :
    numberFormEmbedding (coreNumberLift u) = (u : Spatial.Bosons.BosonicFockSpace) :=
  numberFormGraph.embedding_product (Submodule.inclusion boundedMomentumCore_le_numberGraph u)

theorem boundedMomentumCore_support (u : boundedMomentumCore) :
    ∃ M R : ℕ, 1 ≤ M ∧ 1 ≤ R ∧
      (∀ n : ℕ, M < n → (u : Spatial.Bosons.BosonicFockSpace) n = 0) ∧
      (∀ n : ℕ, ∀ᵐ k ∂Spatial.Bosons.sectorMeasure n,
        k ∉ configurationBall n (R : ℝ) → physicalSector n ((u : Spatial.Bosons.BosonicFockSpace) n) k = 0) := by
  obtain ⟨M,R,hM,hR,hfix⟩ := u.property
  have hfinite : ∀ n : ℕ, M < n → (u : Spatial.Bosons.BosonicFockSpace) n = 0 := by
    intro n hn
    have he := congrArg (fun v : Spatial.Bosons.BosonicFockSpace => v n) hfix
    rw [boundedMomentumProjection_apply, ite_eq_right (not_le.mpr hn)] at he
    exact he.symm
  refine ⟨M,R,hM,hR,hfinite,?_⟩
  intro n
  by_cases hn : n ≤ M
  · have he := congrArg (fun v : Spatial.Bosons.BosonicFockSpace => v n) hfix
    rw [boundedMomentumProjection_apply, ite_eq_left hn] at he
    have hs := sectorMomentumCutoff_ae (R : ℝ) n ((u : Spatial.Bosons.BosonicFockSpace) n)
    rw [he] at hs
    filter_upwards [hs] with k hk
    intro hout
    have hi : configurationIndicator n (R : ℝ) k = 0 := by simp [configurationIndicator, hout]
    rw [hi, zero_smul] at hk
    exact hk.symm
  · have hu := hfinite n (lt_of_not_ge hn)
    have he : physicalSector n ((u : Spatial.Bosons.BosonicFockSpace) n) = 0 := by rw [hu, map_zero]
    rw [he]
    filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := Spatial.Bosons.sectorMeasure n)] with k hk
    intro _
    simpa only [Pi.zero_apply] using hk

theorem boundedMomentumCore_mem_of_support (M R : ℕ) (hM : 1 ≤ M) (hR : 1 ≤ R)
    (u : Spatial.Bosons.BosonicFockSpace) (hfinite : ∀ n : ℕ, M < n → u n = 0)
    (hsupport : ∀ n : ℕ, ∀ᵐ k ∂Spatial.Bosons.sectorMeasure n,
      k ∉ configurationBall n (R : ℝ) → physicalSector n (u n) k = 0) :
    u ∈ boundedMomentumCore := by
  refine ⟨M,R,hM,hR,?_⟩
  apply lp.ext
  funext n
  rw [boundedMomentumProjection_apply]
  by_cases hn : n ≤ M
  · rw [ite_eq_left hn]
    apply (physicalSector n).injective
    apply Lp.ext
    filter_upwards [sectorMomentumCutoff_ae (R : ℝ) n (u n), hsupport n] with k hk hs
    by_cases hmem : k ∈ configurationBall n (R : ℝ)
    · have hi : configurationIndicator n (R : ℝ) k = 1 := by simp [configurationIndicator, hmem]
      simpa only [hi, one_smul] using hk.symm
    · have hi : configurationIndicator n (R : ℝ) k = 0 := by simp [configurationIndicator, hmem]
      rw [hi, zero_smul] at hk
      exact hk.symm.trans (hs hmem).symm
  · rw [ite_eq_right hn]
    exact (hfinite n (lt_of_not_ge hn)).symm

end SpatialInteraction

end
end
