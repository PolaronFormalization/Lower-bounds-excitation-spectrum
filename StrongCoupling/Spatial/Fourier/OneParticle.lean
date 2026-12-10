import StrongCoupling.Spatial.Fourier.MomentumChange
import StrongCoupling.Spatial.Fourier.NumberForm

/-!
# One Particle
-/

section

/-! MomentumChange's norm-one map from energy coordinates to number-form coordinates. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace SpatialInteraction
open Spatial Spatial.Bosons Spatial.Forms

def sectorEnergyNumberMap (P : Spatial.EuclideanSpace3) (n : ℕ) : Spatial.Bosons.Sector n →L[ℂ] Spatial.Bosons.Sector n :=
  (Real.sqrt ((n : ℝ)+1) : ℂ) • sectorEnergyEmbedding P n

theorem sectorEnergyNumberMap_bound (P : Spatial.EuclideanSpace3) (n : ℕ) (u : Spatial.Bosons.Sector n) :
    ‖sectorEnergyNumberMap P n u‖ ≤ ‖u‖ := by
  rw [← (physicalSector n).norm_map (sectorEnergyNumberMap P n u),
    ← (physicalSector n).norm_map u]
  apply Lp.norm_le_norm_of_ae_le
  have hsm := Lp.coeFn_smul (Real.sqrt ((n : ℝ)+1) : ℂ)
    (physicalSector n (sectorEnergyEmbedding P n u))
  filter_upwards [sectorEnergyEmbedding_weighted_ae P n u, hsm] with k hk hsm
  change ‖physicalSector n ((Real.sqrt ((n : ℝ)+1) : ℂ) • sectorEnergyEmbedding P n u) k‖ ≤ _
  rw [map_smul, hsm, Pi.smul_apply, ← hk, norm_smul, norm_smul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (zero_le_one.trans (energyWeight_ge_one P n k))]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold energyWeight freeSymbol
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg ‖totalMomentum n k - P‖]

theorem sectorEnergyNumberMap_norm (P : Spatial.EuclideanSpace3) (n : ℕ) : ‖sectorEnergyNumberMap P n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  simpa only [one_mul] using sectorEnergyNumberMap_bound P n u

/-- This map preserves the physical vector and changes its Hilbert graph norm. -/
def energyNumberCoordinates (P : Spatial.EuclideanSpace3) : EnergySpace P →L[ℂ] NumberFormSpace :=
  (Spatial.HilbertSpace.diagonalMap (sectorEnergyNumberMap P) zero_le_one (sectorEnergyNumberMap_norm P)).comp
    (energyCoordinates P).toLinearIsometry.toContinuousLinearMap

theorem energyNumberCoordinates_norm_le (P : Spatial.EuclideanSpace3) (x : EnergySpace P) :
    ‖energyNumberCoordinates P x‖ ≤ ‖x‖ := by
  have h := Spatial.HilbertSpace.diagonal_norm_bound (sectorEnergyNumberMap P) zero_le_one
    (sectorEnergyNumberMap_norm P) (energyCoordinates P x)
  rw [one_mul, (energyCoordinates P).norm_map x] at h
  exact h

theorem energyNumberCoordinates_intertwines (P : Spatial.EuclideanSpace3) (x : EnergySpace P) :
    numberFormEmbedding (energyNumberCoordinates P x) = energyEmbedding P x := by
  apply lp.ext
  funext n
  rw [numberFormEmbedding_sqrt_apply, energyEmbedding_apply]
  change (((Real.sqrt ((n : ℝ)+1))⁻¹ : ℝ) : ℂ) •
    ((Real.sqrt ((n : ℝ)+1) : ℂ) • sectorEnergyEmbedding P n (energyCoordinates P x n)) = _
  rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.2 (by positivity)))]
  simp only [Complex.ofReal_one, one_smul]

end SpatialInteraction

end
end

section

/-! The isolated and inherited one-particle graph norms in MomentumChange. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace SpatialInteraction
open Spatial Spatial.Forms

def oneParticleInheritedWeight (P k : Spatial.EuclideanSpace3) : ℝ := Real.sqrt (2 + ‖k-P‖^2)

theorem oneParticleInheritedWeight_measurable (P : Spatial.EuclideanSpace3) :
    Measurable (oneParticleInheritedWeight P) := by unfold oneParticleInheritedWeight; fun_prop

theorem oneParticleWeight_comparison (P k : Spatial.EuclideanSpace3) :
    oneParticleEnergyWeight P k ≤ oneParticleInheritedWeight P k ∧
      oneParticleInheritedWeight P k ≤ Real.sqrt 2 * oneParticleEnergyWeight P k := by
  constructor
  · unfold oneParticleEnergyWeight oneParticleInheritedWeight
    apply Real.sqrt_le_sqrt
    linarith
  · apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg ‖k-P‖]

theorem oneParticleInheritedWeight_ge_one (P k : Spatial.EuclideanSpace3) : 1 ≤ oneParticleInheritedWeight P k :=
  (oneParticleEnergyWeight_ge_one P k).trans (oneParticleWeight_comparison P k).1

abbrev OneParticleInheritedSpace (P : Spatial.EuclideanSpace3) :=
  Spatial.HilbertSpace.WeightedL2 ℂ (oneParticleInheritedWeight P) (volume : Measure Spatial.EuclideanSpace3)

def oneParticleInheritedEmbedding (P : Spatial.EuclideanSpace3) : OneParticleInheritedSpace P →L[ℂ] Spatial.OnePhonon :=
  Spatial.HilbertSpace.WeightedL2.embed (oneParticleInheritedWeight_measurable P) (oneParticleInheritedWeight_ge_one P)

/-- Bounded scalar weighted-coordinate change on the actual one-particle L² space. -/
def oneParticleWeightedChange (w v : Spatial.EuclideanSpace3 → ℝ) (hw : Measurable w) (hv : Measurable v)
    (hw1 : ∀ k, 1 ≤ w k) (hv1 : ∀ k, 1 ≤ v k)
    {C : ℝ} (hb : ∀ k, w k / v k ≤ C) :
    Spatial.HilbertSpace.WeightedL2 ℂ v volume →L[ℂ] Spatial.HilbertSpace.WeightedL2 ℂ w volume :=
  Spatial.Analysis.boundedMultiplier (fun k => ((w k / v k : ℝ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp (hw.div hv))
    (Eventually.of_forall (fun k => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg
        (zero_le_one.trans (hw1 k)) (zero_le_one.trans (hv1 k)))]
      exact hb k))

theorem oneParticleWeightedChange_intertwines
    (w v : Spatial.EuclideanSpace3 → ℝ) (hw : Measurable w) (hv : Measurable v)
    (hw1 : ∀ k, 1 ≤ w k) (hv1 : ∀ k, 1 ≤ v k)
    {C : ℝ} (hb : ∀ k, w k / v k ≤ C) (x : Spatial.HilbertSpace.WeightedL2 ℂ v volume) :
    Spatial.HilbertSpace.WeightedL2.embed hw hw1 (oneParticleWeightedChange w v hw hv hw1 hv1 hb x) =
      Spatial.HilbertSpace.WeightedL2.embed hv hv1 x := by
  apply Lp.ext
  have hi := Spatial.Analysis.boundedMultiplier_ae (fun k => ((w k / v k : ℝ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp (hw.div hv))
    (Eventually.of_forall (fun k => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg
        (zero_le_one.trans (hw1 k)) (zero_le_one.trans (hv1 k)))]
      exact hb k)) x
  filter_upwards [Spatial.HilbertSpace.WeightedL2.weighted_embed_ae hw hw1
    (oneParticleWeightedChange w v hw hv hw1 hv1 hb x),
    Spatial.HilbertSpace.WeightedL2.weighted_embed_ae hv hv1 x, hi] with k hk hl hi
  change (w k : ℂ) * _ = _ at hk
  change (v k : ℂ) * _ = _ at hl
  change ((w k / v k : ℝ) : ℂ) * (Spatial.HilbertSpace.WeightedL2.coordinates x) k =
    (Spatial.HilbertSpace.WeightedL2.coordinates (oneParticleWeightedChange w v hw hv hw1 hv1 hb x)) k at hi
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt (zero_lt_one.trans_le (hw1 k))))
  rw [hk]
  change (Spatial.HilbertSpace.WeightedL2.coordinates (oneParticleWeightedChange w v hw hv hw1 hv1 hb x)) k = _
  rw [← hi, ← hl]
  push_cast
  field_simp [ne_of_gt (zero_lt_one.trans_le (hv1 k))]

theorem oneParticleWeightedChange_norm
    (w v : Spatial.EuclideanSpace3 → ℝ) (hw : Measurable w) (hv : Measurable v)
    (hw1 : ∀ k, 1 ≤ w k) (hv1 : ∀ k, 1 ≤ v k)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ k, w k / v k ≤ C) :
    ‖oneParticleWeightedChange w v hw hv hw1 hv1 hb‖ ≤ C := by
  exact Spatial.Analysis.boundedMultiplier_opNorm_le
    (fun k => ((w k / v k : ℝ) : ℂ))
    (Complex.continuous_ofReal.measurable.comp (hw.div hv)) hC
    (Eventually.of_forall (fun k => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg
        (zero_le_one.trans (hw1 k)) (zero_le_one.trans (hv1 k)))]
      exact hb k))

theorem isolatedToInherited_ratio (P k : Spatial.EuclideanSpace3) :
    oneParticleInheritedWeight P k / oneParticleEnergyWeight P k ≤ Real.sqrt 2 :=
  (div_le_iff₀ (zero_lt_one.trans_le (oneParticleEnergyWeight_ge_one P k))).mpr
    (oneParticleWeight_comparison P k).2

theorem inheritedToIsolated_ratio (P k : Spatial.EuclideanSpace3) :
    oneParticleEnergyWeight P k / oneParticleInheritedWeight P k ≤ 1 :=
  (div_le_one (zero_lt_one.trans_le (oneParticleInheritedWeight_ge_one P k))).mpr
    (oneParticleWeight_comparison P k).1

def isolatedToInherited (P : Spatial.EuclideanSpace3) : OneParticleEnergySpace P →L[ℂ] OneParticleInheritedSpace P :=
  oneParticleWeightedChange _ _ (oneParticleInheritedWeight_measurable P)
    (oneParticleEnergyWeight_measurable P) (oneParticleInheritedWeight_ge_one P)
    (oneParticleEnergyWeight_ge_one P) (isolatedToInherited_ratio P)

def inheritedToIsolated (P : Spatial.EuclideanSpace3) : OneParticleInheritedSpace P →L[ℂ] OneParticleEnergySpace P :=
  oneParticleWeightedChange _ _ (oneParticleEnergyWeight_measurable P)
    (oneParticleInheritedWeight_measurable P) (oneParticleEnergyWeight_ge_one P)
    (oneParticleInheritedWeight_ge_one P) (inheritedToIsolated_ratio P)

theorem isolatedToInherited_intertwines (P : Spatial.EuclideanSpace3) (f : OneParticleEnergySpace P) :
    oneParticleInheritedEmbedding P (isolatedToInherited P f) = oneParticleEnergyEmbedding P f :=
  oneParticleWeightedChange_intertwines _ _ _ _ _ _ _ f

theorem inheritedToIsolated_intertwines (P : Spatial.EuclideanSpace3) (f : OneParticleInheritedSpace P) :
    oneParticleEnergyEmbedding P (inheritedToIsolated P f) = oneParticleInheritedEmbedding P f :=
  oneParticleWeightedChange_intertwines _ _ _ _ _ _ _ f

theorem oneParticleWeightChange_inverse (P : Spatial.EuclideanSpace3) :
    (inheritedToIsolated P).comp (isolatedToInherited P) = .id ℂ (OneParticleEnergySpace P) ∧
    (isolatedToInherited P).comp (inheritedToIsolated P) = .id ℂ (OneParticleInheritedSpace P) := by
  constructor
  · apply ContinuousLinearMap.ext
    intro f
    apply oneParticleEnergyEmbedding_injective P
    change oneParticleEnergyEmbedding P (inheritedToIsolated P (isolatedToInherited P f)) = _
    rw [inheritedToIsolated_intertwines, isolatedToInherited_intertwines]
    rfl
  · apply ContinuousLinearMap.ext
    intro f
    apply Spatial.HilbertSpace.WeightedL2.embed_injective (oneParticleInheritedWeight_measurable P)
      (oneParticleInheritedWeight_ge_one P)
    change oneParticleInheritedEmbedding P (isolatedToInherited P (inheritedToIsolated P f)) = _
    rw [isolatedToInherited_intertwines, inheritedToIsolated_intertwines]
    rfl

theorem oneParticleEnergyEmbedding_ranges_eq (P : Spatial.EuclideanSpace3) :
    Set.range (oneParticleEnergyEmbedding P) = Set.range (oneParticleInheritedEmbedding P) := by
  ext f
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨isolatedToInherited P x, isolatedToInherited_intertwines P x⟩
  · rintro ⟨x, rfl⟩
    exact ⟨inheritedToIsolated P x, inheritedToIsolated_intertwines P x⟩

theorem isolatedToInherited_norm (P : Spatial.EuclideanSpace3) : ‖isolatedToInherited P‖ ≤ Real.sqrt 2 :=
  oneParticleWeightedChange_norm _ _ _ _ _ _ (Real.sqrt_nonneg _) _

theorem inheritedToIsolated_norm (P : Spatial.EuclideanSpace3) : ‖inheritedToIsolated P‖ ≤ 1 :=
  oneParticleWeightedChange_norm _ _ _ _ _ _ zero_le_one _

theorem oneParticleNorm_comparison (P : Spatial.EuclideanSpace3) (f : OneParticleEnergySpace P) :
    ‖f‖^2 ≤ ‖isolatedToInherited P f‖^2 ∧ ‖isolatedToInherited P f‖^2 ≤ 2 * ‖f‖^2 := by
  have hi := congrArg (fun L : OneParticleEnergySpace P →L[ℂ] OneParticleEnergySpace P => L f)
    (oneParticleWeightChange_inverse P).1
  have hl : ‖f‖ ≤ ‖isolatedToInherited P f‖ := by
    calc
      _ = ‖inheritedToIsolated P (isolatedToInherited P f)‖ := congrArg norm hi.symm
      _ ≤ ‖inheritedToIsolated P‖ * ‖isolatedToInherited P f‖ := (inheritedToIsolated P).le_opNorm _
      _ ≤ 1 * ‖isolatedToInherited P f‖ :=
        mul_le_mul_of_nonneg_right (inheritedToIsolated_norm P) (norm_nonneg _)
      _ = _ := one_mul _
  have hu : ‖isolatedToInherited P f‖ ≤ Real.sqrt 2 * ‖f‖ :=
    ((isolatedToInherited P).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (isolatedToInherited_norm P) (norm_nonneg _))
  constructor
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hl
  · have hs := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f))).mpr hu
    simpa only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using hs

theorem energyWeight_one (P : Spatial.EuclideanSpace3) (k : Spatial.Bosons.Coordinates 1) :
    energyWeight P 1 k = oneParticleInheritedWeight P (k 0) := by
  unfold energyWeight freeSymbol totalMomentum oneParticleInheritedWeight
  simp only [Fin.sum_univ_one, Nat.cast_one]
  congr 1
  ring

/-- The inherited one-particle embedding is the actual sector-one restriction
of the full energy embedding, in the prescribed Spatial one-particle coordinates. -/
theorem sectorEnergyEmbedding_oneParticle (P : Spatial.EuclideanSpace3) (f : OneParticleInheritedSpace P) :
    sectorEnergyEmbedding P 1 (oneParticleCoordinate (Spatial.HilbertSpace.WeightedL2.coordinates f)) =
      oneParticleCoordinate (oneParticleInheritedEmbedding P f) := by
  apply (physicalSector 1).injective
  apply Lp.ext
  have hf : physicalSector 1 (oneParticleCoordinate (Spatial.HilbertSpace.WeightedL2.coordinates f)) =ᵐ[Spatial.Bosons.sectorMeasure 1]
      (fun K => Spatial.HilbertSpace.WeightedL2.coordinates f (K 0)) := by
    change Spatial.Bosons.sectorInclusion 0 (oneParticleCoordinate (Spatial.HilbertSpace.WeightedL2.coordinates f)) =ᵐ[_] _
    rw [oneParticleCoordinate_representative]
    exact Lp.coeFn_compMeasurePreserving _ Spatial.Bosons.oneBosonCoordinate_preserving
  have hg : physicalSector 1 (oneParticleCoordinate (oneParticleInheritedEmbedding P f)) =ᵐ[Spatial.Bosons.sectorMeasure 1]
      (fun K => oneParticleInheritedEmbedding P f (K 0)) := by
    change Spatial.Bosons.sectorInclusion 0 (oneParticleCoordinate (oneParticleInheritedEmbedding P f)) =ᵐ[_] _
    rw [oneParticleCoordinate_representative]
    exact Lp.coeFn_compMeasurePreserving _ Spatial.Bosons.oneBosonCoordinate_preserving
  have hw := Spatial.Bosons.oneBosonCoordinate_preserving.quasiMeasurePreserving.ae
    (Spatial.HilbertSpace.WeightedL2.weighted_embed_ae (oneParticleInheritedWeight_measurable P)
      (oneParticleInheritedWeight_ge_one P) f)
  filter_upwards [sectorEnergyEmbedding_weighted_ae P 1 (oneParticleCoordinate (Spatial.HilbertSpace.WeightedL2.coordinates f)),
    hf, hg, hw] with K he hf hg hw
  simp only [smul_eq_mul] at he hw
  rw [energyWeight_one] at he
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr
    (ne_of_gt (zero_lt_one.trans_le (oneParticleInheritedWeight_ge_one P (K 0)))))
  calc
    _ = physicalSector 1 (oneParticleCoordinate (Spatial.HilbertSpace.WeightedL2.coordinates f)) K := he
    _ = Spatial.HilbertSpace.WeightedL2.coordinates f (K 0) := hf
    _ = (oneParticleInheritedWeight P (K 0) : ℂ) * oneParticleInheritedEmbedding P f (K 0) := hw.symm
    _ = _ := congrArg ((oneParticleInheritedWeight P (K 0) : ℂ) * ·) hg.symm

def oneParticleInheritedFockLift (P : Spatial.EuclideanSpace3) : OneParticleInheritedSpace P →L[ℂ] EnergySpace P :=
  (energyCoordinates P).symm.toLinearIsometry.toContinuousLinearMap.comp
    (oneParticleInclusion.comp Spatial.HilbertSpace.WeightedL2.coordinates.toLinearIsometry.toContinuousLinearMap)

theorem oneParticleInheritedFockLift_norm (P : Spatial.EuclideanSpace3) (f : OneParticleInheritedSpace P) :
    ‖oneParticleInheritedFockLift P f‖ = ‖f‖ := by
  change ‖(energyCoordinates P).symm (oneParticleInclusion (Spatial.HilbertSpace.WeightedL2.coordinates f))‖ = _
  rw [LinearIsometryEquiv.norm_map, oneParticleInclusion_norm, LinearIsometryEquiv.norm_map]

theorem oneParticleInheritedFockLift_intertwines (P : Spatial.EuclideanSpace3) (f : OneParticleInheritedSpace P) :
    energyEmbedding P (oneParticleInheritedFockLift P f) =
      oneParticleInclusion (oneParticleInheritedEmbedding P f) := by
  apply lp.ext
  funext n
  rw [energyEmbedding_apply]
  change sectorEnergyEmbedding P n (oneParticleInclusion (Spatial.HilbertSpace.WeightedL2.coordinates f) n) = _
  rw [oneParticleInclusion_apply, oneParticleInclusion_apply]
  by_cases h : n = 1
  · subst n
    rw [lp.single_apply_self, lp.single_apply_self]
    exact sectorEnergyEmbedding_oneParticle P f
  · rw [lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ h, map_zero]

/-- The inherited energy coordinate of the actual one-particle projection. -/
def oneParticleInheritedExtraction (P : Spatial.EuclideanSpace3) : EnergySpace P →L[ℂ] OneParticleInheritedSpace P :=
  Spatial.HilbertSpace.WeightedL2.coordinates.symm.toLinearIsometry.toContinuousLinearMap.comp
    (oneParticleExtraction.comp (energyCoordinates P).toLinearIsometry.toContinuousLinearMap)

theorem oneParticleInheritedExtraction_norm_le (P : Spatial.EuclideanSpace3) (x : EnergySpace P) :
    ‖oneParticleInheritedExtraction P x‖ ≤ ‖x‖ := by
  change ‖Spatial.HilbertSpace.WeightedL2.coordinates.symm
    (oneParticleCoordinate.symm (energyCoordinates P x 1))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  exact (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) (energyCoordinates P x) 1).trans_eq
    ((energyCoordinates P).norm_map x)

def oneParticleEnergyProjection (P : Spatial.EuclideanSpace3) : EnergySpace P →L[ℂ] OneParticleEnergySpace P :=
  (inheritedToIsolated P).comp (oneParticleInheritedExtraction P)

theorem oneParticleEnergyProjection_norm_le (P : Spatial.EuclideanSpace3) (x : EnergySpace P) :
    ‖oneParticleEnergyProjection P x‖ ≤ ‖x‖ := by
  change ‖inheritedToIsolated P (oneParticleInheritedExtraction P x)‖ ≤ _
  calc
    _ ≤ ‖inheritedToIsolated P‖ * ‖oneParticleInheritedExtraction P x‖ := (inheritedToIsolated P).le_opNorm _
    _ ≤ 1 * ‖oneParticleInheritedExtraction P x‖ :=
      mul_le_mul_of_nonneg_right (inheritedToIsolated_norm P) (norm_nonneg _)
    _ ≤ ‖x‖ := by simpa only [one_mul] using oneParticleInheritedExtraction_norm_le P x

theorem oneParticleEnergyProjection_intertwines (P : Spatial.EuclideanSpace3) (x : EnergySpace P) :
    oneParticleEnergyEmbedding P (oneParticleEnergyProjection P x) =
      oneParticleExtraction (energyEmbedding P x) := by
  change oneParticleEnergyEmbedding P (inheritedToIsolated P (oneParticleInheritedExtraction P x)) = _
  rw [inheritedToIsolated_intertwines]
  apply oneParticleCoordinate.injective
  rw [oneParticleExtraction_apply, LinearIsometryEquiv.apply_symm_apply,
    ← sectorEnergyEmbedding_oneParticle]
  change sectorEnergyEmbedding P 1
    (oneParticleCoordinate (oneParticleCoordinate.symm (energyCoordinates P x 1))) = energyEmbedding P x 1
  rw [LinearIsometryEquiv.apply_symm_apply, energyEmbedding_apply]

end SpatialInteraction

end
end
