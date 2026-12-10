import StrongCoupling.Spatial.Coherent.CoherentResolution

/-!
# Coherent Radial Resolution
-/

section

/-! Weighted coherent resolution, using precisely the polynomial radial
weights and the occupation factors in the manuscript. -/
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate InnerProductSpace NNReal ENNReal Topology
namespace Spatial.Analysis

def coherentRadialDensity {d : ℕ} (m : ℕ) (w : Fin d → ℂ) : ℝ≥0 :=
  ⟨(∑ j, ‖w j‖^2)^m, pow_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) m⟩

theorem continuous_coherentRadialDensity {d : ℕ} (m : ℕ) :
    Continuous (coherentRadialDensity (d := d) m) := by
  unfold coherentRadialDensity
  exact (by fun_prop : Continuous (fun w : Fin d → ℂ => (∑ j, ‖w j‖^2)^m)).subtype_mk _

def coherentRadialMeasure (d m : ℕ) : Measure (Fin d → ℂ) :=
  volume.withDensity (fun w => (coherentRadialDensity m w : ℝ≥0∞))

def coherentRadialOccupationFactor {d : ℕ} (m : ℕ) (h : Fin d → ℕ) : ℝ :=
  ∏ l ∈ Finset.range m, (gaussianOccupationMass h+l)

theorem coherentRadialOccupationFactor_pos {d : ℕ} (hd : 0 < d)
    (m : ℕ) (h : Fin d → ℕ) : 0 < coherentRadialOccupationFactor m h := by
  have hH : 0 < gaussianOccupationMass h := by
    rw [gaussianOccupationMass_eq]
    exact_mod_cast (show 0 < (∑ j, h j)+d by omega)
  exact Finset.prod_pos (fun l _ => add_pos_of_pos_of_nonneg hH (Nat.cast_nonneg l))

theorem coherentRadialAmplitude_pair_integrable (m : ℕ) {d : ℕ} (r s : Fin d → ℕ) :
    Integrable (fun w : Fin d → ℂ => starRingEnd ℂ (finiteGaussianOccupationAmplitude r w) *
      finiteGaussianOccupationAmplitude s w) (coherentRadialMeasure d m) := by
  apply (integrable_withDensity_iff_integrable_smul
    (continuous_coherentRadialDensity m).measurable).mpr
  convert coherentRadialPair_integrable m r s using 1
  funext w
  change ((∑ j, ‖w j‖^2)^m:ℝ) •
    (starRingEnd ℂ (finiteGaussianOccupationAmplitude r w) * finiteGaussianOccupationAmplitude s w) = _
  rw [Complex.real_smul]
  simp only [coherentRadialPair,Complex.ofReal_pow]

theorem integral_coherentRadialAmplitude_pair (m : ℕ) {d : ℕ} (r s : Fin d → ℕ) :
    (∫ w : Fin d → ℂ, starRingEnd ℂ (finiteGaussianOccupationAmplitude r w) *
      finiteGaussianOccupationAmplitude s w ∂coherentRadialMeasure d m) =
      if r=s then Complex.ofReal (Real.pi^d * coherentRadialOccupationFactor m r) else 0 := by
  unfold coherentRadialMeasure
  rw [integral_withDensity_eq_integral_smul (continuous_coherentRadialDensity m).measurable]
  have he : (fun w : Fin d → ℂ => coherentRadialDensity m w •
      (starRingEnd ℂ (finiteGaussianOccupationAmplitude r w) * finiteGaussianOccupationAmplitude s w)) =
      coherentRadialPair m r s := by
    funext w
    change ((∑ j, ‖w j‖^2)^m:ℝ) •
      (starRingEnd ℂ (finiteGaussianOccupationAmplitude r w) * finiteGaussianOccupationAmplitude s w) = _
    rw [Complex.real_smul]
    simp only [coherentRadialPair,Complex.ofReal_pow]
  rw [he]
  exact integral_coherentRadialPair m r s

private def coherentRadialScale {d : ℕ} (m : ℕ) (h : Fin d → ℕ) : ℝ :=
  (Real.sqrt (Real.pi^d * coherentRadialOccupationFactor m h))⁻¹

private theorem coherentRadialScale_nonneg {d : ℕ} (m : ℕ) (h : Fin d → ℕ) :
    0 ≤ coherentRadialScale m h := by unfold coherentRadialScale; positivity

private theorem coherentRadialScale_sq {d : ℕ} (hd : 0 < d) (m : ℕ) (h : Fin d → ℕ) :
    coherentRadialScale m h ^ 2 * (Real.pi^d * coherentRadialOccupationFactor m h) = 1 := by
  have hp : 0 < Real.pi^d * coherentRadialOccupationFactor m h :=
    mul_pos (pow_pos Real.pi_pos d) (coherentRadialOccupationFactor_pos hd m h)
  unfold coherentRadialScale
  rw [inv_pow,Real.sq_sqrt hp.le]
  exact inv_mul_cancel₀ hp.ne'

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private def coherentRadialSliceFunction {d : ℕ} (m : ℕ) (h : Fin d → ℕ) (v : E)
    (w : Fin d → ℂ) : E :=
  (coherentRadialScale m h:ℂ) • (finiteGaussianOccupationAmplitude h w • v)

omit [CompleteSpace E] in
private theorem coherentRadialSliceFunction_memLp {d : ℕ} (m : ℕ) (h : Fin d → ℕ) (v : E) :
    MemLp (coherentRadialSliceFunction m h v) 2 (coherentRadialMeasure d m) := by
  have hc : Continuous (coherentRadialSliceFunction m h v) := by
    unfold coherentRadialSliceFunction
    exact continuous_const.smul ((continuous_finiteGaussianOccupationAmplitude h).smul continuous_const)
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  apply (integrable_withDensity_iff_integrable_smul
    (continuous_coherentRadialDensity m).measurable).mpr
  have hi := ((finiteGaussianOccupationAmplitude_radial_norm_sq_integrable m h).const_mul
    (coherentRadialScale m h ^ 2)).mul_const (‖v‖^2)
  convert hi using 1
  funext w
  simp only [coherentRadialSliceFunction,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (coherentRadialScale_nonneg m h),mul_pow,
    coherentRadialDensity]
  change (∑ j, ‖w j‖^2)^m *
    (coherentRadialScale m h ^ 2 * (‖finiteGaussianOccupationAmplitude h w‖^2 * ‖v‖^2)) = _
  ring

private def coherentRadialSliceLp {d : ℕ} (m : ℕ) (h : Fin d → ℕ) (v : E) :
    Lp E 2 (coherentRadialMeasure d m) :=
  (coherentRadialSliceFunction_memLp m h v).toLp (coherentRadialSliceFunction m h v)

private theorem coherentRadialSliceLp_inner {d : ℕ} (hd : 0 < d) (m : ℕ)
    (r s : Fin d → ℕ) (v t : E) :
    ⟪coherentRadialSliceLp m r v,coherentRadialSliceLp m s t⟫_ℂ =
      if r=s then ⟪v,t⟫_ℂ else 0 := by
  classical
  rw [L2.inner_def]
  have he : (fun w : Fin d → ℂ =>
      ⟪coherentRadialSliceFunction m r v w,coherentRadialSliceFunction m s t w⟫_ℂ) =
      fun w => (((coherentRadialScale m r:ℂ)*(coherentRadialScale m s:ℂ)) *
        (starRingEnd ℂ (finiteGaussianOccupationAmplitude r w) *
          finiteGaussianOccupationAmplitude s w)) * ⟪v,t⟫_ℂ := by
    funext w
    unfold coherentRadialSliceFunction
    simp only [inner_smul_left,inner_smul_right,Complex.conj_ofReal]
    ring
  calc
    _ = ∫ w : Fin d → ℂ,
        ⟪coherentRadialSliceFunction m r v w,coherentRadialSliceFunction m s t w⟫_ℂ
          ∂coherentRadialMeasure d m := by
      apply integral_congr_ae
      filter_upwards [(coherentRadialSliceFunction_memLp m r v).coeFn_toLp,
        (coherentRadialSliceFunction_memLp m s t).coeFn_toLp] with w hr hs
      rw [show coherentRadialSliceLp m r v w = coherentRadialSliceFunction m r v w from hr,
        show coherentRadialSliceLp m s t w = coherentRadialSliceFunction m s t w from hs]
    _ = _ := by
      rw [he,integral_mul_const,integral_const_mul,integral_coherentRadialAmplitude_pair]
      by_cases hrs : r=s
      · subst s
        rw [ite_eq_left rfl,ite_eq_left rfl]
        have hscale : ((coherentRadialScale m r:ℂ)*(coherentRadialScale m r:ℂ)) *
            Complex.ofReal (Real.pi^d * coherentRadialOccupationFactor m r) = 1 := by
          have hh := coherentRadialScale_sq hd m r
          rw [pow_two] at hh
          exact_mod_cast hh
        rw [hscale,one_mul]
      · rw [ite_eq_right hrs,ite_eq_right hrs,mul_zero,zero_mul]

private def coherentRadialSliceIsometry {d : ℕ} (hd : 0 < d) (m : ℕ) (h : Fin d → ℕ) :
    E →ₗᵢ[ℂ] Lp E 2 (coherentRadialMeasure d m) where
  toFun := coherentRadialSliceLp m h
  map_add' v t := by
    apply Lp.ext
    filter_upwards [(coherentRadialSliceFunction_memLp m h (v+t)).coeFn_toLp,
      (coherentRadialSliceFunction_memLp m h v).coeFn_toLp,
      (coherentRadialSliceFunction_memLp m h t).coeFn_toLp,
      Lp.coeFn_add (coherentRadialSliceLp m h v) (coherentRadialSliceLp m h t)] with w hvt hv ht hadd
    change coherentRadialSliceLp m h (v+t) w = (coherentRadialSliceLp m h v+coherentRadialSliceLp m h t) w
    rw [hadd,Pi.add_apply,
      show coherentRadialSliceLp m h (v+t) w = coherentRadialSliceFunction m h (v+t) w from hvt,
      show coherentRadialSliceLp m h v w = coherentRadialSliceFunction m h v w from hv,
      show coherentRadialSliceLp m h t w = coherentRadialSliceFunction m h t w from ht]
    simp only [coherentRadialSliceFunction,smul_add]
  map_smul' c v := by
    apply Lp.ext
    filter_upwards [(coherentRadialSliceFunction_memLp m h (c • v)).coeFn_toLp,
      (coherentRadialSliceFunction_memLp m h v).coeFn_toLp,
      Lp.coeFn_smul c (coherentRadialSliceLp m h v)] with w hcv hv hsmul
    change coherentRadialSliceLp m h (c • v) w = (c • coherentRadialSliceLp m h v) w
    rw [hsmul,Pi.smul_apply,
      show coherentRadialSliceLp m h (c • v) w = coherentRadialSliceFunction m h (c • v) w from hcv,
      show coherentRadialSliceLp m h v w = coherentRadialSliceFunction m h v w from hv]
    simp only [coherentRadialSliceFunction,smul_smul]
    congr 1
    ring
  norm_map' v := by
    have hi := coherentRadialSliceLp_inner hd m h h v v
    rw [ite_eq_left rfl] at hi
    have hn : ‖coherentRadialSliceLp m h v‖^2 = ‖v‖^2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ),hi,← norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hn

private theorem coherentRadialSliceIsometry_orthogonal {d : ℕ} (hd : 0 < d) (m : ℕ) :
    OrthogonalFamily ℂ (fun _ : Fin d → ℕ => E) (coherentRadialSliceIsometry (E := E) hd m) := by
  intro r s hrs v t
  exact (coherentRadialSliceLp_inner hd m r s v t).trans (ite_eq_right hrs)

/-- Weighted L² synthesis of the normalized occupation family. The weighting
of the input occupations is supplied explicitly when applied to a Fock vector. -/
def coherentRadialResolutionIsometry {d : ℕ} (hd : 0 < d) (m : ℕ) :
    lp (fun _ : Fin d → ℕ => E) 2 →ₗᵢ[ℂ] Lp E 2 (coherentRadialMeasure d m) :=
  (coherentRadialSliceIsometry_orthogonal hd m).linearIsometry

private def coherentRadialWeightedCoordinates {d : ℕ} (hd : 0 < d) (m : ℕ)
    (u : lp (fun _ : Fin d → ℕ => E) 2)
    (hu : Summable (fun h => coherentRadialOccupationFactor m h * ‖u h‖^2)) :
    lp (fun _ : Fin d → ℕ => E) 2 := by
  refine ⟨fun h => (Real.sqrt (Real.pi^d * coherentRadialOccupationFactor m h):ℂ) • u h, ?_⟩
  apply (memℓp_gen_iff (by norm_num : 0 < (2:ℝ≥0∞).toReal)).mpr
  have hi := hu.mul_left (Real.pi^d)
  convert hi using 1
  funext h
  have hp : 0 ≤ Real.pi^d * coherentRadialOccupationFactor m h :=
    (mul_pos (pow_pos Real.pi_pos d) (coherentRadialOccupationFactor_pos hd m h)).le
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,norm_smul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hp]
  ring

omit [CompleteSpace E] in
private theorem coherentRadialWeightedCoordinates_norm_sq {d : ℕ} (hd : 0 < d) (m : ℕ)
    (u : lp (fun _ : Fin d → ℕ => E) 2)
    (hu : Summable (fun h => coherentRadialOccupationFactor m h * ‖u h‖^2)) :
    ‖coherentRadialWeightedCoordinates hd m u hu‖^2 =
      Real.pi^d * ∑' h, coherentRadialOccupationFactor m h * ‖u h‖^2 := by
  have hs := lp.hasSum_norm (by norm_num : 0 < (2:ℝ≥0∞).toReal)
    (coherentRadialWeightedCoordinates hd m u hu)
  have he (h : Fin d → ℕ) : ‖coherentRadialWeightedCoordinates hd m u hu h‖^2 =
      Real.pi^d * (coherentRadialOccupationFactor m h * ‖u h‖^2) := by
    change ‖(Real.sqrt (Real.pi^d * coherentRadialOccupationFactor m h):ℂ) • u h‖^2 = _
    have hp : 0 ≤ Real.pi^d * coherentRadialOccupationFactor m h :=
      (mul_pos (pow_pos Real.pi_pos d) (coherentRadialOccupationFactor_pos hd m h)).le
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow,Real.sq_sqrt hp]
    ring
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,he] at hs
  exact hs.unique (hu.hasSum.mul_left (Real.pi^d))

omit [CompleteSpace E] in
private theorem coherentRadialSliceFunction_weighted {d : ℕ} (hd : 0 < d) (m : ℕ)
    (u : lp (fun _ : Fin d → ℕ => E) 2)
    (hu : Summable (fun h => coherentRadialOccupationFactor m h * ‖u h‖^2))
    (h : Fin d → ℕ) (w : Fin d → ℂ) :
    coherentRadialSliceFunction m h (coherentRadialWeightedCoordinates hd m u hu h) w =
      finiteGaussianOccupationAmplitude h w • u h := by
  have hp : 0 < Real.pi^d * coherentRadialOccupationFactor m h :=
    mul_pos (pow_pos Real.pi_pos d) (coherentRadialOccupationFactor_pos hd m h)
  have hs : (Real.sqrt (Real.pi^d * coherentRadialOccupationFactor m h):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hp)
  change (coherentRadialScale m h:ℂ) •
    (finiteGaussianOccupationAmplitude h w •
      ((Real.sqrt (Real.pi^d * coherentRadialOccupationFactor m h):ℂ) • u h)) = _
  unfold coherentRadialScale
  rw [Complex.ofReal_inv]
  simp only [smul_smul]
  congr 1
  rw [mul_left_comm,inv_mul_cancel₀ hs,mul_one]

private theorem coherentRadialResolutionIsometry_weighted_ae {d : ℕ} (hd : 0 < d) (m : ℕ)
    (u : lp (fun _ : Fin d → ℕ => E) 2)
    (hu : Summable (fun h => coherentRadialOccupationFactor m h * ‖u h‖^2)) :
    (coherentRadialResolutionIsometry hd m (coherentRadialWeightedCoordinates hd m u hu) :
      (Fin d → ℂ) → E) =ᵐ[coherentRadialMeasure d m] fun w => coherentOccupationEvaluation w u := by
  let V := coherentRadialWeightedCoordinates hd m u hu
  have hlp := (coherentRadialSliceIsometry_orthogonal (E := E) hd m).hasSum_linearIsometry V
  have hm := tendstoInMeasure_of_tendsto_Lp hlp
  obtain ⟨ns,hns,hns_ae⟩ := hm.exists_seq_tendsto_ae'
  have hcoeff : ∀ᵐ w ∂coherentRadialMeasure d m, ∀ h : Fin d → ℕ,
      coherentRadialSliceLp m h (V h) w = finiteGaussianOccupationAmplitude h w • u h := by
    apply ae_all_iff.mpr
    intro h
    filter_upwards [(coherentRadialSliceFunction_memLp m h (V h)).coeFn_toLp] with w hw
    exact hw.trans (coherentRadialSliceFunction_weighted hd m u hu h w)
  have hall : ∀ᵐ w ∂coherentRadialMeasure d m, ∀ n : ℕ,
      (∑ h ∈ ns n, coherentRadialSliceLp m h (V h)) w =
        finiteCoherentExpansion (ns n) (fun h => u h) w := by
    apply ae_all_iff.mpr
    intro n
    filter_upwards [Lp.coeFn_finsetSum (ns n) (fun h => coherentRadialSliceLp m h (V h)),hcoeff]
      with w hsum hw
    rw [hsum]
    simp only [Finset.sum_apply]
    simp_rw [hw]
    rfl
  filter_upwards [hns_ae,hall] with w hw he
  have hp := (finiteCoherentExpansion_tendsto w u).comp hns
  have hp' : Filter.Tendsto (fun n => (∑ h ∈ ns n, coherentRadialSliceLp m h (V h)) w)
      Filter.atTop (𝓝 (coherentOccupationEvaluation w u)) :=
    hp.congr' (Filter.Eventually.of_forall (fun n => (he n).symm))
  exact tendsto_nhds_unique hw hp'

private theorem coherentRadialResolutionIsometry_integral_norm_sq {d : ℕ} (hd : 0 < d) (m : ℕ)
    (v : lp (fun _ : Fin d → ℕ => E) 2) :
    (∫ w : Fin d → ℂ, ‖coherentRadialResolutionIsometry hd m v w‖^2
      ∂coherentRadialMeasure d m) = ‖v‖^2 := by
  calc
    _ = ∫ w : Fin d → ℂ,
        (⟪coherentRadialResolutionIsometry hd m v w,coherentRadialResolutionIsometry hd m v w⟫_ℂ).re
          ∂coherentRadialMeasure d m := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun w => by
        change ‖coherentRadialResolutionIsometry hd m v w‖^2 =
          (⟪coherentRadialResolutionIsometry hd m v w,coherentRadialResolutionIsometry hd m v w⟫_ℂ).re
        rw [norm_sq_eq_re_inner (𝕜 := ℂ),RCLike.re_eq_complex_re])
    _ = (∫ w : Fin d → ℂ,
        ⟪coherentRadialResolutionIsometry hd m v w,coherentRadialResolutionIsometry hd m v w⟫_ℂ
          ∂coherentRadialMeasure d m).re :=
      integral_re (𝕜 := ℂ) (L2.integrable_inner _ _)
    _ = (⟪coherentRadialResolutionIsometry hd m v,coherentRadialResolutionIsometry hd m v⟫_ℂ).re :=
      congrArg Complex.re (L2.inner_def _ _).symm
    _ = ‖coherentRadialResolutionIsometry hd m v‖^2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ),RCLike.re_eq_complex_re]
    _ = _ := by rw [LinearIsometry.norm_map]

/-- The radial identity for a summable weighted series. -/
theorem coherentOccupationEvaluation_radial_of_summable {d : ℕ} (hd : 0 < d) (m : ℕ)
    (u : lp (fun _ : Fin d → ℕ => E) 2)
    (hu : Summable (fun h => coherentRadialOccupationFactor m h * ‖u h‖^2)) :
    Integrable (fun w : Fin d → ℂ => (∑ j, ‖w j‖^2)^m * ‖coherentOccupationEvaluation w u‖^2) ∧
      (Real.pi^d)⁻¹ * (∫ w : Fin d → ℂ,
        (∑ j, ‖w j‖^2)^m * ‖coherentOccupationEvaluation w u‖^2) =
          ∑' h, coherentRadialOccupationFactor m h * ‖u h‖^2 := by
  let V := coherentRadialWeightedCoordinates hd m u hu
  let G := coherentRadialResolutionIsometry hd m V
  have hae : (G : (Fin d → ℂ) → E) =ᵐ[coherentRadialMeasure d m]
      fun w => coherentOccupationEvaluation w u :=
    coherentRadialResolutionIsometry_weighted_ae hd m u hu
  have hm : MemLp (fun w : Fin d → ℂ => coherentOccupationEvaluation w u) 2
      (coherentRadialMeasure d m) := MemLp.ae_eq hae (Lp.memLp G)
  have hi : Integrable (fun w : Fin d → ℂ => ‖coherentOccupationEvaluation w u‖^2)
      (coherentRadialMeasure d m) := hm.integrable_norm_pow (by norm_num)
  have hefun : (fun w : Fin d → ℂ => coherentRadialDensity m w • ‖coherentOccupationEvaluation w u‖^2) =
      fun w => (∑ j, ‖w j‖^2)^m * ‖coherentOccupationEvaluation w u‖^2 := by
    funext w
    rfl
  have hiv := (integrable_withDensity_iff_integrable_smul
    (continuous_coherentRadialDensity m).measurable).mp hi
  rw [hefun] at hiv
  refine ⟨hiv, ?_⟩
  have he : (∫ w : Fin d → ℂ, ‖coherentOccupationEvaluation w u‖^2
      ∂coherentRadialMeasure d m) = Real.pi^d *
        ∑' h, coherentRadialOccupationFactor m h * ‖u h‖^2 := by
    calc
      _ = ∫ w : Fin d → ℂ, ‖G w‖^2 ∂coherentRadialMeasure d m := by
        apply integral_congr_ae
        filter_upwards [hae] with w hw
        rw [hw]
      _ = ‖V‖^2 := coherentRadialResolutionIsometry_integral_norm_sq hd m V
      _ = _ := coherentRadialWeightedCoordinates_norm_sq hd m u hu
  change (∫ w : Fin d → ℂ, ‖coherentOccupationEvaluation w u‖^2
    ∂volume.withDensity (fun w => (coherentRadialDensity m w:ℝ≥0∞))) = _ at he
  rw [integral_withDensity_eq_integral_smul (continuous_coherentRadialDensity m).measurable,
    hefun] at he
  rw [he,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero d Real.pi_ne_zero),one_mul]

/-- In dimension zero every positive radial moment vanishes, with the vacuum
occupation retained. This is handled separately from positive-rank normalization. -/
theorem coherentOccupationEvaluation_radial_dimension_zero (m : ℕ) (hm : 0 < m)
    (u : lp (fun _ : Fin 0 → ℕ => E) 2) :
    (∫ w : Fin 0 → ℂ, (∑ j, ‖w j‖^2)^m * ‖coherentOccupationEvaluation w u‖^2) = 0 ∧
      (∑' h : Fin 0 → ℕ, coherentRadialOccupationFactor m h * ‖u h‖^2) = 0 := by
  have hf (h : Fin 0 → ℕ) : coherentRadialOccupationFactor m h = 0 := by
    unfold coherentRadialOccupationFactor
    apply Finset.prod_eq_zero (Finset.mem_range.mpr hm)
    simp [gaussianOccupationMass]
  constructor
  · simp only [Finset.univ_eq_empty,Finset.sum_empty,zero_pow hm.ne',zero_mul,integral_zero]
  · simp only [hf,zero_mul,tsum_zero]

end Spatial.Analysis

end
end
