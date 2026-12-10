import StrongCoupling.Analysis.Riesz.PowerBounds
import StrongCoupling.Spatial.Analysis.SmoothTestDensity
import StrongCoupling.Spatial.Fourier.BoundedMomentum
import StrongCoupling.Spatial.Fourier.PhononMomentum
import StrongCoupling.Spatial.Interaction.Model.FormFactorBounds

/-!
# Multiplier Symmetry
-/

section

/-! CutoffFormFactor: signed coupling on the retained coefficient, with the same closed UV balls. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal

namespace SpatialInteraction
open Spatial Spatial.Analysis Spatial.Bosons

def couplingSign (g : ℝ) : ℝ := if 0 ≤ g then 1 else -1

theorem couplingSign_abs (g : ℝ) : |couplingSign g| = 1 := by
  by_cases hg : 0 ≤ g <;> simp [couplingSign, hg]

theorem couplingSign_mul_abs (g : ℝ) : couplingSign g * |g| = g := by
  by_cases hg : 0 ≤ g
  · simp [couplingSign, hg, abs_of_nonneg hg]
  · simp [couplingSign, hg, abs_of_neg (lt_of_not_ge hg)]

theorem couplingSign_complex_norm (g : ℝ) : ‖(couplingSign g : ℂ)‖ = 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, couplingSign_abs]

def fiberFormFactor (g : ℝ) (k : Spatial.EuclideanSpace3) : ℝ := g / ‖k‖

theorem fiberFormFactor_zero (g : ℝ) : fiberFormFactor g 0 = 0 := by
  simp [fiberFormFactor]

theorem fiberFormFactor_zero_coupling (k : Spatial.EuclideanSpace3) : fiberFormFactor 0 k = 0 := by
  simp [fiberFormFactor]

theorem fiberFormFactor_measurable (g : ℝ) : Measurable (fiberFormFactor g) := by
  unfold fiberFormFactor
  fun_prop

theorem fiberFormFactor_even (g : ℝ) (k : Spatial.EuclideanSpace3) :
    fiberFormFactor g (-k) = fiberFormFactor g k := by simp [fiberFormFactor]

/-- Exact everywhere, including the origin and zero coupling. -/
theorem fiberFormFactor_eq_signed_gw (g : ℝ) (k : Spatial.EuclideanSpace3) :
    fiberFormFactor g k = couplingSign g * SpatialInteraction.Model.v (g^2) k := by
  unfold fiberFormFactor SpatialInteraction.Model.v
  rw [Real.sqrt_sq_eq_abs, ← mul_div_assoc, couplingSign_mul_abs]

def cutoffFormFactor (g Λ : ℝ) (k : Spatial.EuclideanSpace3) : ℝ :=
  if ‖k‖ ≤ Λ then fiberFormFactor g k else 0

theorem cutoffFormFactor_eq_signed_gw (g Λ : ℝ) (k : Spatial.EuclideanSpace3) :
    cutoffFormFactor g Λ k = couplingSign g * SpatialInteraction.Model.cutoff (g^2) Λ k := by
  unfold cutoffFormFactor SpatialInteraction.Model.cutoff
  by_cases hk : ‖k‖ ≤ Λ
  · simp only [ite_eq_left hk]
    exact fiberFormFactor_eq_signed_gw g k
  · simp only [ite_eq_right hk, mul_zero]

theorem cutoffFormFactor_zero (g Λ : ℝ) : cutoffFormFactor g Λ 0 = 0 := by
  simp [cutoffFormFactor, fiberFormFactor_zero]

theorem cutoffFormFactor_zero_coupling (Λ : ℝ) (k : Spatial.EuclideanSpace3) :
    cutoffFormFactor 0 Λ k = 0 := by simp [cutoffFormFactor, fiberFormFactor_zero_coupling]

/-- The source cutoff class is exactly the signed retained closed-ball cutoff class. -/
def cutoffFormFactorL2 (g Λ : ℝ) (hΛ : 0 < Λ) : Spatial.OnePhonon :=
  (couplingSign g : ℂ) • SpatialInteraction.Model.cutoffL2 (g^2) Λ (sq_nonneg g) hΛ

theorem cutoffFormFactorL2_ae (g Λ : ℝ) (hΛ : 0 < Λ) :
    cutoffFormFactorL2 g Λ hΛ =ᵐ[(volume : Measure Spatial.EuclideanSpace3)]
      (fun k => (cutoffFormFactor g Λ k : ℂ)) := by
  filter_upwards [Lp.coeFn_smul (couplingSign g : ℂ)
    (SpatialInteraction.Model.cutoffL2 (g^2) Λ (sq_nonneg g) hΛ),
    SpatialInteraction.Model.cutoffL2_ae (g^2) Λ (sq_nonneg g) hΛ] with k hs hg
  change ((couplingSign g : ℂ) • SpatialInteraction.Model.cutoffL2 (g^2) Λ (sq_nonneg g) hΛ) k =
    (cutoffFormFactor g Λ k : ℂ)
  rw [hs, Pi.smul_apply, hg]
  change (couplingSign g : ℂ) * (SpatialInteraction.Model.cutoff (g^2) Λ k : ℂ) = (cutoffFormFactor g Λ k : ℂ)
  rw [← Complex.ofReal_mul, ← cutoffFormFactor_eq_signed_gw]

theorem cutoffFormFactor_memLp (g Λ : ℝ) (hΛ : 0 < Λ) :
    MemLp (fun k => (cutoffFormFactor g Λ k : ℂ)) 2 (volume : Measure Spatial.EuclideanSpace3) :=
  (Lp.memLp (cutoffFormFactorL2 g Λ hΛ)).ae_eq (cutoffFormFactorL2_ae g Λ hΛ)

theorem cutoffFormFactorL2_norm_sq (g Λ : ℝ) (hΛ : 0 < Λ) :
    ‖cutoffFormFactorL2 g Λ hΛ‖ ^ 2 ≤ 7 * Spatial.Analysis.unitBallVolume * g^2 * Λ := by
  change ‖(couplingSign g : ℂ) • SpatialInteraction.Model.cutoffL2 (g^2) Λ (sq_nonneg g) hΛ‖ ^ 2 ≤ _
  rw [norm_smul, mul_pow, couplingSign_complex_norm, one_pow, one_mul]
  exact SpatialInteraction.Model.cutoffL2_norm_sq (g^2) Λ (sq_nonneg g) hΛ

theorem ordinaryKernel_smul (c : ℂ) (f : Spatial.OnePhonon) :
    Spatial.Bosons.ordinaryKernel (c • f) = c • Spatial.Bosons.ordinaryKernel f := by
  apply ContinuousLinearMap.ext
  intro z
  change z • (c • f) = c • (z • f)
  exact smul_comm z c f

theorem kernelCreationRaw_smul (c : ℂ) (F : Spatial.Bosons.BosonKernel ℂ) (n : ℕ)
    (u : Spatial.Bosons.KernelSector ℂ n) :
    Spatial.Bosons.kernelCreationRaw (c • F) n u = c • Spatial.Bosons.kernelCreationRaw F n u := by
  change (Spatial.Bosons.kernelSplit (E := ℂ) n).symm
    (Spatial.Bosons.amplify (Spatial.Bosons.sectorMeasure n) (c • F) u) =
      c • (Spatial.Bosons.kernelSplit (E := ℂ) n).symm
        (Spatial.Bosons.amplify (Spatial.Bosons.sectorMeasure n) F u)
  have hs : Spatial.Bosons.amplify (Spatial.Bosons.sectorMeasure n) (c • F) =
      c • Spatial.Bosons.amplify (Spatial.Bosons.sectorMeasure n) F :=
    (Spatial.Bosons.amplificationLinear (Spatial.Bosons.sectorMeasure n)).map_smul c F
  rw [hs]
  change (Spatial.Bosons.kernelSplit (E := ℂ) n).symm
    (c • Spatial.Bosons.amplify (Spatial.Bosons.sectorMeasure n) F u) = _
  exact map_smul _ c _

theorem kernelCreation_smul (c : ℂ) (F : Spatial.Bosons.BosonKernel ℂ) (n : ℕ)
    (u : Spatial.Bosons.kernelFixed (E := ℂ) n) :
    Spatial.Bosons.kernelCreation (c • F) n u = c • Spatial.Bosons.kernelCreation F n u := by
  apply Subtype.ext
  change (Spatial.Bosons.kernelCreation (c • F) n u : Spatial.Bosons.KernelSector ℂ (n+1)) =
    c • (Spatial.Bosons.kernelCreation F n u : Spatial.Bosons.KernelSector ℂ (n+1))
  rw [Spatial.Bosons.kernelCreation_value, Spatial.Bosons.kernelCreation_value, kernelCreationRaw_smul, map_smul]
  exact smul_comm (Real.sqrt (n+1 : ℕ) : ℂ) c _

theorem ordinarySectorCreation_smul (c : ℂ) (f : Spatial.OnePhonon) (n : ℕ)
    (u : Spatial.Bosons.Sector n) :
    Spatial.Bosons.sectorCreation Spatial.Bosons.ordinarySectorKernel (Spatial.Bosons.ordinaryKernel (c • f)) n u =
      c • Spatial.Bosons.sectorCreation Spatial.Bosons.ordinarySectorKernel (Spatial.Bosons.ordinaryKernel f) n u := by
  change (Spatial.Bosons.ordinarySectorKernel (n+1)).symm
    (Spatial.Bosons.kernelCreation (Spatial.Bosons.ordinaryKernel (c • f)) n (Spatial.Bosons.ordinarySectorKernel n u)) =
      c • (Spatial.Bosons.ordinarySectorKernel (n+1)).symm
        (Spatial.Bosons.kernelCreation (Spatial.Bosons.ordinaryKernel f) n (Spatial.Bosons.ordinarySectorKernel n u))
  rw [ordinaryKernel_smul, kernelCreation_smul, map_smul]

theorem creationRestriction_smul_kernel (c : ℂ) (f : Spatial.OnePhonon) (x : NumberFormSpace) :
    creationRestriction (c • f) x = c • creationRestriction f x := by
  apply lp.ext
  funext n
  change Spatial.Bosons.ordinaryCreation (c • f)
    (Spatial.Bosons.ordinaryCreationRootInput (c • f) (numberFormRootInput x)) n =
      c • Spatial.Bosons.ordinaryCreation f
        (Spatial.Bosons.ordinaryCreationRootInput f (numberFormRootInput x)) n
  cases n with
  | zero => rw [Spatial.Bosons.ordinaryCreation_zero, Spatial.Bosons.ordinaryCreation_zero, smul_zero]
  | succ n =>
    rw [Spatial.Bosons.ordinaryCreation_succ, Spatial.Bosons.ordinaryCreation_succ]
    exact ordinarySectorCreation_smul c f n (numberFormEmbedding x n)

/-- The annihilation restriction is conjugate-linear in its smearing function. -/
theorem annihilationRestriction_smul_kernel (c : ℂ) (f : Spatial.OnePhonon) (x : NumberFormSpace) :
    annihilationRestriction (c • f) x = (starRingEnd ℂ) c • annihilationRestriction f x := by
  rw [annihilationRestriction_integral, annihilationRestriction_integral]
  calc
    _ = ∫ k, (starRingEnd ℂ) c • ((starRingEnd ℂ) (f k) • annihilationField x k) := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul c f] with k hk
      simp only [Pi.smul_apply] at hk
      rw [hk]
      change (starRingEnd ℂ) (c * f k) • annihilationField x k =
        (starRingEnd ℂ) c • ((starRingEnd ℂ) (f k) • annihilationField x k)
      rw [map_mul, smul_smul]
    _ = _ := integral_smul _ _

theorem fieldRestriction_real_smul_kernel (r : ℝ) (f : Spatial.OnePhonon) (x : NumberFormSpace) :
    fieldRestriction ((r : ℂ) • f) x = (r : ℂ) • fieldRestriction f x := by
  change annihilationRestriction ((r : ℂ) • f) x + creationRestriction ((r : ℂ) • f) x =
    (r : ℂ) • (annihilationRestriction f x + creationRestriction f x)
  rw [annihilationRestriction_smul_kernel, creationRestriction_smul_kernel]
  have hs : (starRingEnd ℂ) (r : ℂ) = (r : ℂ) := by
    exact Complex.conj_ofReal r
  rw [hs, smul_add]

theorem ordinaryField_real_smul_kernel (r : ℝ) (f : Spatial.OnePhonon) (x : NumberFormSpace) :
    Spatial.Bosons.ordinaryField ((r : ℂ) • f) (numberFormRootInput x) =
      (r : ℂ) • Spatial.Bosons.ordinaryField f (numberFormRootInput x) := by
  calc
    _ = fieldRestriction ((r : ℂ) • f) x := (fieldRestriction_eq_ordinaryField _ x).symm
    _ = (r : ℂ) • fieldRestriction f x := fieldRestriction_real_smul_kernel r f x
    _ = _ := congrArg ((r : ℂ) • ·) (fieldRestriction_eq_ordinaryField f x)

theorem cutoffField_eq_signed_gw (g Λ : ℝ) (hΛ : 0 < Λ) (x : NumberFormSpace) :
    Spatial.Bosons.ordinaryField (cutoffFormFactorL2 g Λ hΛ) (numberFormRootInput x) =
      (couplingSign g : ℂ) • Spatial.Bosons.ordinaryField
        (SpatialInteraction.Model.cutoffL2 (g^2) Λ (sq_nonneg g) hΛ) (numberFormRootInput x) :=
  ordinaryField_real_smul_kernel (couplingSign g)
    (SpatialInteraction.Model.cutoffL2 (g^2) Λ (sq_nonneg g) hΛ) x

end SpatialInteraction

end
end

section

/-! The radial majorant for the finite-cutoff Lieb--Yamazaki vectors.
The retained exterior fourth-power estimate supplies its actual L² bound. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace SpatialInteraction
open Spatial Spatial.Analysis Spatial.Bosons

def lyRadialTail (g L : ℝ) (k : Spatial.EuclideanSpace3) : ℂ :=
  if L < ‖k‖ then ((g / ‖k‖^2 : ℝ) : ℂ) else 0

theorem lyRadialTail_measurable (g L : ℝ) : Measurable (lyRadialTail g L) := by
  unfold lyRadialTail
  exact Measurable.ite (measurableSet_lt measurable_const measurable_norm)
    (Complex.continuous_ofReal.measurable.comp (measurable_const.div (measurable_norm.pow_const 2))) measurable_const

theorem lyRadialTail_lintegral (g L : ℝ) :
    (∫⁻ k : Spatial.EuclideanSpace3, ENNReal.ofReal (‖lyRadialTail g L k‖^2) ∂volume) =
      SpatialInteraction.Model.coefficientDTailENN (g^2) L := by
  unfold SpatialInteraction.Model.coefficientDTailENN
  rw [← lintegral_indicator (SpatialInteraction.Model.highRegion_measurable L)]
  apply lintegral_congr
  intro k
  by_cases hk : L < ‖k‖
  · rw [Set.indicator_of_mem hk]
    simp only [lyRadialTail, ite_eq_left hk, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      SpatialInteraction.Model.v_sq (sq_nonneg g)]
    congr 1
    rw [div_pow, div_div, ← pow_add, ← pow_mul]
  · rw [Set.indicator_of_notMem hk]
    simp only [lyRadialTail, ite_eq_right hk, norm_zero, zero_pow (by decide : 2 ≠ 0), ENNReal.ofReal_zero]

theorem lyRadialTail_memLp (g L : ℝ) (hL : 0 < L) :
    MemLp (lyRadialTail g L) 2 (volume : Measure Spatial.EuclideanSpace3) := by
  have hm : AEStronglyMeasurable (lyRadialTail g L) (volume : Measure Spatial.EuclideanSpace3) :=
    (lyRadialTail_measurable g L).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  refine ⟨hm.norm.pow 2, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun _ => sq_nonneg _))).mpr
  rw [lyRadialTail_lintegral]
  exact lt_top_iff_ne_top.mpr (SpatialInteraction.Model.coefficientDTailENN_finite (g^2) L (sq_nonneg g) hL)

def lyRadialTailL2 (g L : ℝ) (hL : 0 < L) : Spatial.OnePhonon :=
  (lyRadialTail_memLp g L hL).toLp _

theorem lyRadialTailL2_ae (g L : ℝ) (hL : 0 < L) :
    lyRadialTailL2 g L hL =ᵐ[volume] lyRadialTail g L :=
  (lyRadialTail_memLp g L hL).coeFn_toLp

theorem lyRadialTailL2_norm_sq (g L : ℝ) (hL : 0 < L) :
    ‖lyRadialTailL2 g L hL‖^2 ≤ 14 * Spatial.Analysis.unitBallVolume * g^2 / L := by
  have hB : 0 ≤ 14 * Spatial.Analysis.unitBallVolume * g^2 / L :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) Spatial.Analysis.unitBallVolume_pos.le)
      (sq_nonneg g)) hL.le
  apply (ENNReal.ofReal_le_ofReal_iff hB).mp
  rw [Spatial.Analysis.l2_norm_sq (𝕜 := ℂ), ofReal_integral_eq_lintegral_ofReal
    ((Lp.memLp (lyRadialTailL2 g L hL)).integrable_norm_pow (p := 2) (by norm_num))
    (Eventually.of_forall (fun _ => sq_nonneg _))]
  calc
    _ = ∫⁻ k : Spatial.EuclideanSpace3, ENNReal.ofReal (‖lyRadialTail g L k‖^2) ∂volume :=
      lintegral_congr_ae ((lyRadialTailL2_ae g L hL).mono (fun k hk =>
        congrArg (fun z : ℂ => ENNReal.ofReal (‖z‖^2)) hk))
    _ = SpatialInteraction.Model.coefficientDTailENN (g^2) L := lyRadialTail_lintegral g L
    _ ≤ _ := SpatialInteraction.Model.coefficientDTailENN_bound (g^2) L (sq_nonneg g) hL

end SpatialInteraction

end
end

section

noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace SpatialInteraction
open Spatial Spatial.Analysis Spatial.Bosons

def lyDirection (j : Fin 3) (k : Spatial.EuclideanSpace3) : ℂ := ((k j / ‖k‖ : ℝ) : ℂ)

theorem lyDirection_measurable (j : Fin 3) : Measurable (lyDirection j) :=
  Complex.continuous_ofReal.measurable.comp
    ((PiLp.continuous_apply (p := 2) (β := fun _ : Fin 3 => ℝ) j).measurable.div measurable_norm)

theorem lyDirection_bound (j : Fin 3) (k : Spatial.EuclideanSpace3) : ‖lyDirection j k‖ ≤ 1 := by
  simp only [lyDirection, Complex.norm_real, Real.norm_eq_abs, abs_div,
    abs_of_nonneg (norm_nonneg k)]
  by_cases hk : ‖k‖ = 0
  · simp only [hk, div_zero, zero_le_one]
  · have hp : 0 < ‖k‖ := lt_of_le_of_ne (norm_nonneg k) (Ne.symm hk)
    apply (div_le_one hp).mpr
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le k j

def lyVectorCoefficient (Λ : ℝ) (j : Fin 3) (k : Spatial.EuclideanSpace3) : ℂ :=
  if ‖k‖ ≤ Λ then lyDirection j k else 0

theorem lyVectorCoefficient_measurable (Λ : ℝ) (j : Fin 3) :
    Measurable (lyVectorCoefficient Λ j) :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const)
    (lyDirection_measurable j) measurable_const

theorem lyVectorCoefficient_bound (Λ : ℝ) (j : Fin 3) (k : Spatial.EuclideanSpace3) :
    ‖lyVectorCoefficient Λ j k‖ ≤ 1 := by
  unfold lyVectorCoefficient
  split_ifs
  · exact lyDirection_bound j k
  · simp

def lyVectorL2 (g L Λ : ℝ) (hL : 0 < L) (j : Fin 3) : Spatial.OnePhonon :=
  Spatial.Analysis.boundedMultiplier (lyVectorCoefficient Λ j) (lyVectorCoefficient_measurable Λ j)
    (Eventually.of_forall (lyVectorCoefficient_bound Λ j)) (lyRadialTailL2 g L hL)

def lyVectorFunction (g L Λ : ℝ) (j : Fin 3) (k : Spatial.EuclideanSpace3) : ℂ :=
  if L < ‖k‖ ∧ ‖k‖ ≤ Λ then ((g * k j / ‖k‖^3 : ℝ) : ℂ) else 0

theorem lyVectorL2_ae (g L Λ : ℝ) (hL : 0 < L) (j : Fin 3) :
    lyVectorL2 g L Λ hL j =ᵐ[volume] lyVectorFunction g L Λ j := by
  have ha := Spatial.Analysis.boundedMultiplier_ae (lyVectorCoefficient Λ j)
    (lyVectorCoefficient_measurable Λ j)
    (Eventually.of_forall (lyVectorCoefficient_bound Λ j)) (lyRadialTailL2 g L hL)
  filter_upwards [ha, lyRadialTailL2_ae g L hL] with k hk hb
  change lyVectorL2 g L Λ hL j k = _
  have he : lyVectorL2 g L Λ hL j k = lyVectorCoefficient Λ j k • lyRadialTail g L k :=
    hk.symm.trans (congrArg (lyVectorCoefficient Λ j k • ·) hb)
  rw [he]
  by_cases hlo : L < ‖k‖ <;> by_cases hhi : ‖k‖ ≤ Λ
  · have hin : L < ‖k‖ ∧ ‖k‖ ≤ Λ := ⟨hlo,hhi⟩
    simp only [lyVectorCoefficient, ite_eq_left hhi, lyDirection, lyRadialTail, ite_eq_left hlo,
      lyVectorFunction, ite_eq_left hin, smul_eq_mul, ← Complex.ofReal_mul]
    congr 1
    have hn : ‖k‖ ≠ 0 := ne_of_gt (hL.trans hlo)
    field_simp [hn]

  · simp [lyVectorCoefficient, lyRadialTail, lyVectorFunction, hlo, hhi]
  · simp [lyVectorCoefficient, lyRadialTail, lyVectorFunction, hlo, hhi]
  · simp [lyVectorCoefficient, lyRadialTail, lyVectorFunction, hlo, hhi]

theorem lyVectorL2_norm_le (g L Λ : ℝ) (hL : 0 < L) (j : Fin 3) :
    ‖lyVectorL2 g L Λ hL j‖ ≤ ‖lyRadialTailL2 g L hL‖ := by
  let T : Spatial.OnePhonon →L[ℂ] Spatial.OnePhonon :=
    Spatial.Analysis.boundedMultiplier (lyVectorCoefficient Λ j) (lyVectorCoefficient_measurable Λ j)
      (Eventually.of_forall (lyVectorCoefficient_bound Λ j))
  have hT : ‖T‖ ≤ 1 := Spatial.Analysis.boundedMultiplier_opNorm_le _ _ zero_le_one _
  have hb : ‖T‖ * ‖lyRadialTailL2 g L hL‖ ≤ ‖lyRadialTailL2 g L hL‖ := by
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hT (norm_nonneg (lyRadialTailL2 g L hL)))
  exact (T.le_opNorm (lyRadialTailL2 g L hL)).trans hb

theorem lyVectorL2_norm_sq (g L Λ : ℝ) (hL : 0 < L) (j : Fin 3) :
    ‖lyVectorL2 g L Λ hL j‖^2 ≤ 14 * Spatial.Analysis.unitBallVolume * g^2 / L :=
  ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (lyVectorL2_norm_le g L Λ hL j)).trans
    (lyRadialTailL2_norm_sq g L hL)

theorem lyVectorL2_bounded_support (g L Λ : ℝ) (hL : 0 < L) (j : Fin 3) :
    ∀ᵐ k ∂(volume : Measure Spatial.EuclideanSpace3), Λ < ‖k‖ → lyVectorL2 g L Λ hL j k = 0 := by
  filter_upwards [lyVectorL2_ae g L Λ hL j] with k hk
  intro hout
  rw [hk]
  simp only [lyVectorFunction, show ¬(L < ‖k‖ ∧ ‖k‖ ≤ Λ) from fun h => (not_le.mpr hout) h.2,
    ite_false]

theorem lyVectorL2_sum_norm_sq (g L Λ : ℝ) (hL : 0 < L) :
    (∑ j : Fin 3, ‖lyVectorL2 g L Λ hL j‖^2) ≤
      42 * Spatial.Analysis.unitBallVolume * g^2 / L := by
  calc
    _ ≤ ∑ _j : Fin 3, (14 * Spatial.Analysis.unitBallVolume * g^2 / L) :=
      Finset.sum_le_sum (fun j _ => lyVectorL2_norm_sq g L Λ hL j)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

end SpatialInteraction

end
end

section

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace SpatialInteraction
open Spatial Spatial.Bosons Spatial.Forms

theorem sectorRealMultiplier_graph_pairing (n : ℕ) (m : Spatial.Bosons.Coordinates n → ℝ)
    (u f v g : Spatial.Bosons.AmbientSector n)
    (hu : (u,f) ∈ (Spatial.Analysis.realMultiplier (H := ℂ) m (Spatial.Bosons.sectorMeasure n)).graph)
    (hv : (v,g) ∈ (Spatial.Analysis.realMultiplier (H := ℂ) m (Spatial.Bosons.sectorMeasure n)).graph) :
    ⟪f,v⟫_ℂ = ⟪u,g⟫_ℂ := by
  obtain ⟨a,rfl,rfl⟩ := (Spatial.Analysis.realMultiplier (H := ℂ) m (Spatial.Bosons.sectorMeasure n)).mem_graph_iff.mp hu
  obtain ⟨b,rfl,rfl⟩ := (Spatial.Analysis.realMultiplier (H := ℂ) m (Spatial.Bosons.sectorMeasure n)).mem_graph_iff.mp hv
  exact Spatial.Analysis.realMultiplier_symmetric m a b

/-- Formal symmetry needs real symbols and actual symmetric output graphs,
not a density or permutation-invariance hypothesis. -/
theorem fockRealMultiplier_symmetric (m : ∀ n, Spatial.Bosons.Coordinates n → ℝ) :
    (fockRealMultiplier m).IsFormalAdjoint (fockRealMultiplier m) := by
  intro u v
  have hu := (fockRealMultiplier_graph_ae_iff m _ _).mp ((fockRealMultiplier m).mem_graph u)
  have hv := (fockRealMultiplier_graph_ae_iff m _ _).mp ((fockRealMultiplier m).mem_graph v)
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  have hgu := (realMultiplier_graph_ae_iff (m n) _ _).mpr (hu n)
  have hgv := (realMultiplier_graph_ae_iff (m n) _ _).mpr (hv n)
  have h := sectorRealMultiplier_graph_pairing n (m n) _ _ _ _ hgu hgv
  simpa only [LinearIsometry.inner_map_map] using h

end SpatialInteraction

end
end
