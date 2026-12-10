module
public import StrongCoupling.Spatial.Fock.HilbertValuedSectors
@[expose] public section
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal

namespace SpatialInteraction
open Spatial

/-- The one-variable coordinate map prescribed in OneParticleCoordinates, with no normalization factor. -/
def oneParticleCoordinate : Spatial.OnePhonon ≃ₗᵢ[ℂ] Spatial.Bosons.Sector 1 :=
  (Spatial.Bosons.kernelOneBoson (E := ℂ)).trans (Spatial.Bosons.ordinarySectorKernel 1).symm

theorem oneParticleCoordinate_representative (f : Spatial.OnePhonon) :
    Spatial.Bosons.sectorInclusion 0 (oneParticleCoordinate f) =
      Lp.compMeasurePreserving (fun k : Spatial.Bosons.Coordinates 1 => k 0)
        Spatial.Bosons.oneBosonCoordinate_preserving f := by
  have h : Spatial.Bosons.ordinarySectorKernel 1 (oneParticleCoordinate f) =
      Spatial.Bosons.kernelOneBoson f :=
    (Spatial.Bosons.ordinarySectorKernel 1).apply_symm_apply _
  have hc := congrArg (fun v : Spatial.Bosons.kernelFixed (E := ℂ) 1 =>
    (v : Spatial.Bosons.KernelSector ℂ 1)) h
  change Spatial.Bosons.sectorInclusion 0 (oneParticleCoordinate f) =
    (Spatial.Bosons.kernelOneBoson f : Spatial.Bosons.KernelSector ℂ 1) at hc
  rw [Spatial.Bosons.kernelOneBoson_coe, Spatial.Bosons.kernelSplit_vacuum_one] at hc
  exact hc

/-- Scalar vacuum inclusion into the retained Spatial Hilbert sum. -/
def vacuumInclusion : ℂ →L[ℂ] Spatial.Bosons.BosonicFockSpace :=
  lp.singleContinuousLinearMap ℂ Spatial.Bosons.Sector 2 0

/-- The one-particle inclusion into the retained Spatial Hilbert sum. -/
def oneParticleInclusion : Spatial.OnePhonon →L[ℂ] Spatial.Bosons.BosonicFockSpace :=
  (lp.singleContinuousLinearMap ℂ Spatial.Bosons.Sector 2 1).comp
    oneParticleCoordinate.toLinearIsometry.toContinuousLinearMap

/-- The physical one-particle coordinate extracted from the retained Spatial Hilbert sum. -/
def oneParticleExtraction : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.OnePhonon :=
  oneParticleCoordinate.symm.toLinearIsometry.toContinuousLinearMap.comp
    (lp.evalCLM ℂ Spatial.Bosons.Sector 2 1)

theorem vacuumInclusion_one : vacuumInclusion 1 = Spatial.Bosons.vacuum := rfl

theorem vacuumInclusion_norm (z : ℂ) : ‖vacuumInclusion z‖ = ‖z‖ :=
  lp.norm_single (E := Spatial.Bosons.Sector) (by norm_num : (0 : ℝ≥0∞) < 2) 0 z

theorem oneParticleInclusion_apply (f : Spatial.OnePhonon) :
    oneParticleInclusion f = lp.single 2 1 (oneParticleCoordinate f) := rfl

theorem oneParticleExtraction_apply (u : Spatial.Bosons.BosonicFockSpace) :
    oneParticleExtraction u = oneParticleCoordinate.symm (u 1) := rfl

theorem oneParticleInclusion_norm (f : Spatial.OnePhonon) :
    ‖oneParticleInclusion f‖ = ‖f‖ := by
  rw [oneParticleInclusion_apply,
    lp.norm_single (E := Spatial.Bosons.Sector) (by norm_num : (0 : ℝ≥0∞) < 2)]
  exact oneParticleCoordinate.norm_map f

theorem oneParticleExtraction_inclusion (f : Spatial.OnePhonon) :
    oneParticleExtraction (oneParticleInclusion f) = f := by
  change oneParticleCoordinate.symm ((lp.single 2 1 (oneParticleCoordinate f)) 1) = f
  rw [lp.single_apply_self, LinearIsometryEquiv.symm_apply_apply]

theorem oneParticleInclusion_pairing (f : Spatial.OnePhonon) (u : Spatial.Bosons.BosonicFockSpace) :
    ⟪oneParticleInclusion f, u⟫_ℂ = ⟪f, oneParticleExtraction u⟫_ℂ := by
  rw [oneParticleInclusion_apply, lp.inner_single_left]
  exact oneParticleCoordinate.inner_map_eq_flip f (u 1)

theorem oneParticleInclusion_adjoint :
    oneParticleInclusion.adjoint = oneParticleExtraction := by
  apply Eq.symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro u f
  simpa only [inner_conj_symm] using
    congrArg (starRingEnd ℂ) (oneParticleInclusion_pairing f u).symm

theorem vacuumInclusion_pairing (z : ℂ) (u : Spatial.Bosons.BosonicFockSpace) :
    ⟪vacuumInclusion z, u⟫_ℂ = ⟪z, u 0⟫_ℂ :=
  lp.inner_single_left 0 z u

/-- Exact particle-number projection, on the canonical Spatial carrier. -/
def sectorProjection (n : ℕ) : Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace :=
  (lp.singleContinuousLinearMap ℂ Spatial.Bosons.Sector 2 n).comp
    (lp.evalCLM ℂ Spatial.Bosons.Sector 2 n)

theorem sectorProjection_apply (n : ℕ) (u : Spatial.Bosons.BosonicFockSpace) :
    sectorProjection n u = lp.single 2 n (u n) := rfl

theorem sectorProjection_norm_le (n : ℕ) (u : Spatial.Bosons.BosonicFockSpace) :
    ‖sectorProjection n u‖ ≤ ‖u‖ := by
  rw [sectorProjection_apply,
    lp.norm_single (E := Spatial.Bosons.Sector) (by norm_num : (0 : ℝ≥0∞) < 2)]
  exact lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) u n

theorem sectorProjection_opNorm_le (n : ℕ) : ‖sectorProjection n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  simpa only [one_mul] using sectorProjection_norm_le n u

theorem sectorProjection_idempotent (n : ℕ) :
    (sectorProjection n).comp (sectorProjection n) = sectorProjection n := by
  ext u k
  change (lp.single 2 n ((lp.single 2 n (u n)) n)) k = (lp.single 2 n (u n)) k
  rw [lp.single_apply_self]

theorem sectorProjection_pairing (n : ℕ) (u v : Spatial.Bosons.BosonicFockSpace) :
    ⟪sectorProjection n u, v⟫_ℂ = ⟪u, sectorProjection n v⟫_ℂ := by
  rw [sectorProjection_apply, sectorProjection_apply, lp.inner_single_left,
    lp.inner_single_right]

theorem sectorProjection_adjoint (n : ℕ) :
    (sectorProjection n).adjoint = sectorProjection n := by
  apply Eq.symm
  exact (ContinuousLinearMap.eq_adjoint_iff _ _).mpr (sectorProjection_pairing n)

theorem oneParticleInclusion_extraction (u : Spatial.Bosons.BosonicFockSpace) :
    oneParticleInclusion (oneParticleExtraction u) = sectorProjection 1 u := by
  change lp.single 2 1 (oneParticleCoordinate (oneParticleCoordinate.symm (u 1))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- The prescribed finite particle cutoff is reused unchanged. -/
abbrev lowSectorProjection (m : ℕ) := Spatial.Bosons.P m

theorem lowSectorProjection_norm_le (m : ℕ) (u : Spatial.Bosons.BosonicFockSpace) :
    ‖lowSectorProjection m u‖ ≤ ‖u‖ := Spatial.Bosons.cutoff_norm_le Spatial.Bosons.Sector m u

theorem lowSectorProjection_idempotent (m : ℕ) :
    (lowSectorProjection m).comp (lowSectorProjection m) = lowSectorProjection m :=
  Spatial.Bosons.cutoff_idempotent Spatial.Bosons.Sector m

theorem lowSectorProjection_pairing (m : ℕ) (u v : Spatial.Bosons.BosonicFockSpace) :
    ⟪lowSectorProjection m u, v⟫_ℂ = ⟪u, lowSectorProjection m v⟫_ℂ :=
  Spatial.Bosons.cutoff_pairing Spatial.Bosons.Sector m u v

/-- Complementary particle projection, including the special case `m = 0`. -/
def highSectorProjection : ℕ → (Spatial.Bosons.BosonicFockSpace →L[ℂ] Spatial.Bosons.BosonicFockSpace)
  | 0 => ContinuousLinearMap.id ℂ Spatial.Bosons.BosonicFockSpace
  | m + 1 => ContinuousLinearMap.id ℂ Spatial.Bosons.BosonicFockSpace - Spatial.Bosons.P m

theorem highSectorProjection_apply (m : ℕ) (u : Spatial.Bosons.BosonicFockSpace) (n : ℕ) :
    highSectorProjection m u n = if m ≤ n then u n else 0 := by
  cases m with
  | zero => simp [highSectorProjection]
  | succ m =>
    change u n - Spatial.Bosons.cutoff Spatial.Bosons.Sector m u n = _
    rw [Spatial.Bosons.cutoff_apply]
    by_cases hn : n ≤ m
    · simp [hn, show ¬m + 1 ≤ n by omega]
    · simp [hn, show m + 1 ≤ n by omega]

theorem highSectorProjection_norm_le (m : ℕ) (u : Spatial.Bosons.BosonicFockSpace) :
    ‖highSectorProjection m u‖ ≤ ‖u‖ := by
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro n
  rw [highSectorProjection_apply]
  split_ifs <;> simp only [le_refl, norm_zero, norm_nonneg]

theorem highSectorProjection_opNorm_le (m : ℕ) : ‖highSectorProjection m‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  simpa only [one_mul] using highSectorProjection_norm_le m u

theorem highSectorProjection_idempotent (m : ℕ) :
    (highSectorProjection m).comp (highSectorProjection m) = highSectorProjection m := by
  ext u n
  change highSectorProjection m (highSectorProjection m u) n = highSectorProjection m u n
  by_cases hn : m ≤ n <;> simp [highSectorProjection_apply, hn]

theorem highSectorProjection_pairing (m : ℕ) (u v : Spatial.Bosons.BosonicFockSpace) :
    ⟪highSectorProjection m u, v⟫_ℂ = ⟪u, highSectorProjection m v⟫_ℂ := by
  cases m with
  | zero => rfl
  | succ m =>
    change ⟪u - Spatial.Bosons.P m u, v⟫_ℂ = ⟪u, v - Spatial.Bosons.P m v⟫_ℂ
    rw [inner_sub_left, inner_sub_right, Spatial.Bosons.cutoff_pairing]

theorem highSectorProjection_adjoint (m : ℕ) :
    (highSectorProjection m).adjoint = highSectorProjection m := by
  apply Eq.symm
  exact (ContinuousLinearMap.eq_adjoint_iff _ _).mpr (highSectorProjection_pairing m)

end SpatialInteraction
