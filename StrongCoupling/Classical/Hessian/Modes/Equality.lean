module

public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Hessian.Modes.Approximants

/-!
# Equality in the half-space ground-state inequality

Fatou’s lemma forces the limiting two-point remainder to vanish almost everywhere.
Strict positivity of the kernel then makes the ratio constant.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter
open scoped Topology
namespace StrongCoupling.Pekar

theorem halfSpaceGround_equality_measurable_limit
    (n : ℝ³) (hn : ‖n‖ = 1)
    (v : HalfSpaceRealZeroBoundarySpace n)
    (hv : halfSpaceForm n hn v = 0) :
    ∃ (φ : ℕ → HalfSpaceCompactTest n) (σ : ℕ → ℕ)
      (F : ℝ³ → ℂ),
      (∀ k x, ((φ k).val.val x).im = 0) ∧ StrictMono σ ∧
      Measurable F ∧
      (F =ᵐ[((volume : Measure ℝ³).restrict
        (positiveNormalHalfSpace n))]
        v.val.val (MultiIndex.zero 1)) ∧
      (∀ᵐ x ∂((volume : Measure ℝ³).restrict
        (positiveNormalHalfSpace n)),
        Tendsto (fun k => (φ (σ k)).val.val x) atTop (𝓝 (F x))) ∧
      Tendsto (fun k => unitLinearizedRealForm
        (oddRealTestExtension n (φ (σ k)))
        (oddRealTestExtension n (φ (σ k)))) atTop (𝓝 0) := by
  obtain ⟨φ, σ, hreal, hσ, hpoint, henergy⟩ :=
    halfSpaceGround_equality_ae_sequence n hn v hv
  let μ : Measure ℝ³ :=
    (volume : Measure ℝ³).restrict (positiveNormalHalfSpace n)
  let u : ℝ³ → ℂ :=
    v.val.val (MultiIndex.zero 1)
  have hu : AEMeasurable u μ :=
    (Lp.aestronglyMeasurable (v.val.val (MultiIndex.zero 1))).aemeasurable
  let F := hu.mk u
  refine ⟨φ, σ, F, hreal, hσ, hu.measurable_mk, hu.ae_eq_mk.symm, ?_, henergy⟩
  filter_upwards [hpoint, hu.ae_eq_mk] with x hx he
  change Tendsto (fun k => (φ (σ k)).val.val x) atTop (𝓝 (u x)) at hx
  have he' : u x = F x := he
  rw [← he']
  exact hx

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped Topology
namespace StrongCoupling.Pekar

def halfSpaceGroundLimitKernel
    (n : ℝ³) (F : ℝ³ → ℂ)
    (t : ℝ³ × ℝ³) : ℝ :=
  halfSpaceModeKernel n t.1 t.2 *
    (halfSpaceModeRepresentative n t.1).re *
    (halfSpaceModeRepresentative n t.2).re *
    ((F t.1).re / (halfSpaceModeRepresentative n t.1).re -
      (F t.2).re / (halfSpaceModeRepresentative n t.2).re) ^ 2

theorem halfSpaceGround_differenceKernel_tendsto_ae_prod
    (n : ℝ³)
    (φ : ℕ → HalfSpaceCompactTest n) (σ : ℕ → ℕ)
    (F : ℝ³ → ℂ) (hF : Measurable F)
    (hφ : ∀ᵐ x ∂((volume : Measure ℝ³).restrict
      (positiveNormalHalfSpace n)),
        Tendsto (fun k => (φ (σ k)).val.val x) atTop (𝓝 (F x))) :
    ∀ᵐ t ∂(((volume : Measure ℝ³).restrict
      (positiveNormalHalfSpace n)).prod
      ((volume : Measure ℝ³).restrict
        (positiveNormalHalfSpace n))),
      Tendsto (fun k => halfSpaceGroundDifferenceKernel n (φ (σ k)) t)
        atTop (𝓝 (halfSpaceGroundLimitKernel n F t)) := by
  let H := positiveNormalHalfSpace n
  let ν : Measure ℝ³ := volume.restrict H
  let G : Set ℝ³ :=
    {x | Tendsto (fun k => (φ (σ k)).val.val x) atTop (𝓝 (F x))}
  have hGm : MeasurableSet G :=
    measurableSet_tendsto_fun (fun k => (φ (σ k)).val.val.continuous.measurable) hF
  have hG : ∀ᵐ x ∂ν, x ∈ G := hφ
  have hGG : ∀ᵐ t ∂(ν.prod ν), t ∈ G ×ˢ G := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (hGm.prod hGm)).mpr
    filter_upwards [hG] with x hx
    filter_upwards [hG] with y hy
    exact ⟨hx, hy⟩
  have hHm : MeasurableSet H := (isOpen_affinePositiveHalfSpace n 0).measurableSet
  have hHH : ∀ᵐ t ∂(ν.prod ν), t ∈ H ×ˢ H := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (hHm.prod hHm)).mpr
    filter_upwards [ae_restrict_mem hHm] with x hx
    filter_upwards [ae_restrict_mem hHm] with y hy
    exact ⟨hx, hy⟩
  filter_upwards [hGG, hHH] with t ht hH
  have hc : Continuous (fun z : ℂ × ℂ =>
      halfSpaceModeKernel n t.1 t.2 *
        (halfSpaceModeRepresentative n t.1).re *
        (halfSpaceModeRepresentative n t.2).re *
        (z.1.re / (halfSpaceModeRepresentative n t.1).re -
          z.2.re / (halfSpaceModeRepresentative n t.2).re) ^ 2) := by
    fun_prop
  have hp := (hc.tendsto (F t.1, F t.2)).comp ((ht.1).prodMk_nhds ht.2)
  change Tendsto (fun k =>
      halfSpaceModeKernel n t.1 t.2 *
        (halfSpaceModeRepresentative n t.1).re *
        (halfSpaceModeRepresentative n t.2).re *
        (((φ (σ k)).val.val t.1).re /
          (halfSpaceModeRepresentative n t.1).re -
          ((φ (σ k)).val.val t.2).re /
            (halfSpaceModeRepresentative n t.2).re) ^ 2)
      atTop (𝓝 (halfSpaceGroundLimitKernel n F t)) at hp
  have hx : t.1 ∈ positiveNormalHalfSpace n := hH.1
  have hy : t.2 ∈ positiveNormalHalfSpace n := hH.2
  simpa only [halfSpaceGroundDifferenceKernel,
    halfSpaceGroundLimitKernel, halfSpaceGroundRatioFunction,
    ite_eq_left hx, ite_eq_left hy, Function.comp_apply] using hp

end StrongCoupling.Pekar

end

section

open MeasureTheory
namespace StrongCoupling.Pekar

private theorem halfSpaceGround_kernel_measurable
    (n : ℝ³) :
    Measurable (fun t : ℝ³ × ℝ³ =>
      halfSpaceModeKernel n t.1 t.2) := by
  have hρ : Measurable unitChoquardRadialProfile :=
    unitChoquardRadialProfile_continuous.measurable
  have hx : Measurable (fun t : ℝ³ × ℝ³ =>
      ‖t.1‖) := measurable_norm.comp measurable_fst
  have hy : Measurable (fun t : ℝ³ × ℝ³ =>
      ‖t.2‖) := measurable_norm.comp measurable_snd
  have hd : Measurable (fun t : ℝ³ × ℝ³ =>
      ‖t.1 - t.2‖) := measurable_norm.comp (measurable_fst.sub measurable_snd)
  have hr : Measurable (fun t : ℝ³ × ℝ³ =>
      ‖t.1 - normalReflection n t.2‖) :=
    measurable_norm.comp (measurable_fst.sub
      ((normalReflection n).continuous.measurable.comp measurable_snd))
  change Measurable (fun t : ℝ³ × ℝ³ =>
    2 * unitChoquardRadialProfile ‖t.1‖ *
      unitChoquardRadialProfile ‖t.2‖ *
      (‖t.1 - t.2‖⁻¹ - ‖t.1 - normalReflection n t.2‖⁻¹))
  exact (((measurable_const.mul (hρ.comp hx)).mul (hρ.comp hy)).mul
    (hd.inv.sub hr.inv))

theorem halfSpaceGround_differenceKernel_measurable
    (n : ℝ³) (φ : HalfSpaceCompactTest n) :
    Measurable (halfSpaceGroundDifferenceKernel n φ) := by
  have hK := halfSpaceGround_kernel_measurable n
  have hp : Measurable (fun x : ℝ³ =>
      (halfSpaceModeRepresentative n x).re) :=
    Complex.continuous_re.measurable.comp
      (halfSpaceModeRepresentative_contDiff n).continuous.measurable
  have hz : Measurable (halfSpaceGroundRatioFunction n φ) :=
    (halfSpaceGroundRatioFunction_smooth n φ).continuous.measurable
  change Measurable (fun t : ℝ³ × ℝ³ =>
    halfSpaceModeKernel n t.1 t.2 *
      (halfSpaceModeRepresentative n t.1).re *
      (halfSpaceModeRepresentative n t.2).re *
      (halfSpaceGroundRatioFunction n φ t.1 -
        halfSpaceGroundRatioFunction n φ t.2) ^ 2)
  exact (((hK.mul (hp.comp measurable_fst)).mul (hp.comp measurable_snd)).mul
    (((hz.comp measurable_fst).sub (hz.comp measurable_snd)).pow_const (2 : ℕ)))

theorem halfSpaceGround_limitKernel_measurable
    (n : ℝ³) (F : ℝ³ → ℂ)
    (hF : Measurable F) :
    Measurable (halfSpaceGroundLimitKernel n F) := by
  have hK := halfSpaceGround_kernel_measurable n
  have hp : Measurable (fun x : ℝ³ =>
      (halfSpaceModeRepresentative n x).re) :=
    Complex.continuous_re.measurable.comp
      (halfSpaceModeRepresentative_contDiff n).continuous.measurable
  have hq : Measurable (fun x : ℝ³ =>
      (F x).re / (halfSpaceModeRepresentative n x).re) :=
    (Complex.continuous_re.measurable.comp hF).div hp
  change Measurable (fun t : ℝ³ × ℝ³ =>
    halfSpaceModeKernel n t.1 t.2 *
      (halfSpaceModeRepresentative n t.1).re *
      (halfSpaceModeRepresentative n t.2).re *
      ((F t.1).re / (halfSpaceModeRepresentative n t.1).re -
        (F t.2).re / (halfSpaceModeRepresentative n t.2).re) ^ 2)
  exact (((hK.mul (hp.comp measurable_fst)).mul (hp.comp measurable_snd)).mul
    (((hq.comp measurable_fst).sub (hq.comp measurable_snd)).pow_const (2 : ℕ)))

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped Topology ENNReal
namespace StrongCoupling.Pekar

theorem halfSpaceGround_equality_limitKernel_zero_ae
    (n : ℝ³) (hn : ‖n‖ = 1)
    (v : HalfSpaceRealZeroBoundarySpace n)
    (hv : halfSpaceForm n hn v = 0) :
    ∃ F : ℝ³ → ℂ,
      Measurable F ∧
      (F =ᵐ[((volume : Measure ℝ³).restrict
        (positiveNormalHalfSpace n))]
        v.val.val (MultiIndex.zero 1)) ∧
      (∀ᵐ t ∂(((volume : Measure ℝ³).restrict
        (positiveNormalHalfSpace n)).prod
        ((volume : Measure ℝ³).restrict
          (positiveNormalHalfSpace n))),
        ENNReal.ofReal (halfSpaceGroundLimitKernel n F t) = 0) := by
  obtain ⟨φ, σ, F, hreal, hσ, hF, hFae, hpoint, henergy⟩ :=
    halfSpaceGround_equality_measurable_limit n hn v hv
  let ν : Measure ℝ³ :=
    volume.restrict (positiveNormalHalfSpace n)
  let μ : Measure (ℝ³ × ℝ³) := ν.prod ν
  let f : ℕ → ℝ³ × ℝ³ → ℝ≥0∞ :=
    fun k t => ENNReal.ofReal (halfSpaceGroundDifferenceKernel n (φ (σ k)) t)
  let g : ℝ³ × ℝ³ → ℝ≥0∞ :=
    fun t => ENNReal.ofReal (halfSpaceGroundLimitKernel n F t)
  have hfmeas (k : ℕ) : AEMeasurable (f k) μ :=
    (ENNReal.measurable_ofReal.comp
      (halfSpaceGround_differenceKernel_measurable n (φ (σ k)))).aemeasurable
  have hgmeas : AEMeasurable g μ :=
    (ENNReal.measurable_ofReal.comp
      (halfSpaceGround_limitKernel_measurable n F hF)).aemeasurable
  have hprod := halfSpaceGround_differenceKernel_tendsto_ae_prod
    n φ σ F hF hpoint
  have hlim : ∀ᵐ t ∂μ, g t = liminf (fun k => f k t) atTop := by
    filter_upwards [hprod] with t ht
    have ho := (ENNReal.continuous_ofReal.tendsto
      (halfSpaceGroundLimitKernel n F t)).comp ht
    change Tendsto (fun k => f k t) atTop (𝓝 (g t)) at ho
    exact ho.liminf_eq.symm
  have hupper : Tendsto (fun k => ENNReal.ofReal
      (unitLinearizedRealForm
        (oddRealTestExtension n (φ (σ k)))
        (oddRealTestExtension n (φ (σ k))))) atTop (𝓝 0) := by
    have ht := (ENNReal.continuous_ofReal.tendsto 0).comp henergy
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using ht
  have hsmall : Tendsto (fun k => ∫⁻ t, f k t ∂μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hupper
    · intro k
      exact bot_le
    · intro k
      exact halfSpaceGround_differenceKernel_lintegral_le_form n hn (φ (σ k))
  have hfatou : (∫⁻ t, g t ∂μ) ≤ liminf (fun k => ∫⁻ t, f k t ∂μ) atTop := by
    calc
      _ = ∫⁻ t, liminf (fun k => f k t) atTop ∂μ := lintegral_congr_ae hlim
      _ ≤ _ := lintegral_liminf_le' hfmeas
  have hzero : (∫⁻ t, g t ∂μ) = 0 := by
    have he : liminf (fun k => ∫⁻ t, f k t ∂μ) atTop = 0 := hsmall.liminf_eq
    exact le_zero_iff.mp (hfatou.trans_eq he)
  refine ⟨F, hF, hFae, ?_⟩
  exact (lintegral_eq_zero_iff' hgmeas).mp hzero

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped ENNReal
namespace StrongCoupling.Pekar

theorem halfSpaceGround_equality_ratio_pair_ae
    (n : ℝ³) (hn : ‖n‖ = 1)
    (v : HalfSpaceRealZeroBoundarySpace n)
    (hv : halfSpaceForm n hn v = 0) :
    ∃ F : ℝ³ → ℂ,
      Measurable F ∧
      (F =ᵐ[((volume : Measure ℝ³).restrict
        (positiveNormalHalfSpace n))]
        v.val.val (MultiIndex.zero 1)) ∧
      (∀ᵐ t ∂(((volume : Measure ℝ³).restrict
        (positiveNormalHalfSpace n)).prod
        ((volume : Measure ℝ³).restrict
          (positiveNormalHalfSpace n))),
        (F t.1).re / (halfSpaceModeRepresentative n t.1).re =
          (F t.2).re / (halfSpaceModeRepresentative n t.2).re) := by
  obtain ⟨F, hF, hFae, hzero⟩ :=
    halfSpaceGround_equality_limitKernel_zero_ae n hn v hv
  let H := positiveNormalHalfSpace n
  let ν : Measure ℝ³ := volume.restrict H
  have hHm : MeasurableSet H := (isOpen_affinePositiveHalfSpace n 0).measurableSet
  have hHH : ∀ᵐ t ∂(ν.prod ν), t ∈ H ×ˢ H := by
    apply (Measure.ae_prod_mem_iff_ae_ae_mem (hHm.prod hHm)).mpr
    filter_upwards [ae_restrict_mem hHm] with x hx
    filter_upwards [ae_restrict_mem hHm] with y hy
    exact ⟨hx, hy⟩
  have hne : ∀ᵐ t : ℝ³ × ℝ³
      ∂((volume : Measure ℝ³).prod volume), t.1 ≠ t.2 := by
    apply (Measure.ae_prod_iff_ae_ae (isClosed_diagonal.measurableSet.compl)).mpr
    apply Eventually.of_forall
    intro x
    filter_upwards [ae_pos_inverse_distance x] with y hy
    intro he
    have heq : x = y := by simpa using he
    rw [heq] at hy
    simp at hy
  have hneH : ∀ᵐ t ∂(ν.prod ν), t.1 ≠ t.2 := by
    rw [show ν.prod ν =
      ((volume : Measure ℝ³).prod volume).restrict (H ×ˢ H)
      from Measure.prod_restrict H H]
    exact ae_restrict_of_ae hne
  refine ⟨F, hF, hFae, ?_⟩
  filter_upwards [hzero, hHH, hneH] with t hz ht hxy
  have hp : 0 < (halfSpaceModeRepresentative n t.1).re :=
    halfSpaceModeRepresentative_pos n ht.1
  have hq : 0 < (halfSpaceModeRepresentative n t.2).re :=
    halfSpaceModeRepresentative_pos n ht.2
  have hK : 0 < halfSpaceModeKernel n t.1 t.2 :=
    halfSpaceModeKernel_pos n hn ht.1 ht.2 hxy
  have hc : 0 < halfSpaceModeKernel n t.1 t.2 *
      (halfSpaceModeRepresentative n t.1).re *
      (halfSpaceModeRepresentative n t.2).re :=
    mul_pos (mul_pos hK hp) hq
  have hD : 0 ≤ halfSpaceGroundLimitKernel n F t := by
    dsimp only [halfSpaceGroundLimitKernel]
    positivity
  have hD0 : halfSpaceGroundLimitKernel n F t = 0 :=
    le_antisymm (ENNReal.ofReal_eq_zero.mp hz) hD
  change halfSpaceModeKernel n t.1 t.2 *
      (halfSpaceModeRepresentative n t.1).re *
      (halfSpaceModeRepresentative n t.2).re *
      ((F t.1).re / (halfSpaceModeRepresentative n t.1).re -
        (F t.2).re / (halfSpaceModeRepresentative n t.2).re) ^ 2 = 0 at hD0
  have hsq : ((F t.1).re / (halfSpaceModeRepresentative n t.1).re -
      (F t.2).re / (halfSpaceModeRepresentative n t.2).re) ^ 2 = 0 := by
    apply (mul_eq_zero.mp hD0).resolve_left hc.ne'
  nlinarith [sq_nonneg ((F t.1).re / (halfSpaceModeRepresentative n t.1).re -
    (F t.2).re / (halfSpaceModeRepresentative n t.2).re)]

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace StrongCoupling.Pekar

theorem halfSpaceForm_eq_zero_iff_mode_ae
    (n : ℝ³) (hn : ‖n‖ = 1)
    (v : HalfSpaceRealZeroBoundarySpace n)
    (hv : halfSpaceForm n hn v = 0) :
    ∃ c : ℝ,
      v.val.val (MultiIndex.zero 1) =ᵐ[
        (volume : Measure ℝ³).restrict
          (positiveNormalHalfSpace n)]
        (fun x => c • halfSpaceModeRepresentative n x) := by
  obtain ⟨F, hF, hFae, hpair⟩ :=
    halfSpaceGround_equality_ratio_pair_ae n hn v hv
  let H := positiveNormalHalfSpace n
  let ν : Measure ℝ³ := volume.restrict H
  have hnm : n ∈ H := by
    change 0 < ⟪n, n⟫_ℝ
    rw [real_inner_self_eq_norm_sq, hn]
    norm_num
  have hνpos : (0 : ℝ≥0∞) < volume H :=
    IsOpen.measure_pos volume (isOpen_affinePositiveHalfSpace n 0) ⟨n, hnm⟩
  have : (ae ν).NeBot := (ae_restrict_neBot).mpr hνpos.ne'
  let r : ℝ³ → ℝ := fun x =>
    (F x).re / (halfSpaceModeRepresentative n x).re
  have hiter : ∀ᵐ x ∂ν, ∀ᵐ y ∂ν, r x = r y :=
    Measure.ae_ae_of_ae_prod hpair
  obtain ⟨x₀, hx₀⟩ := hiter.exists
  let c : ℝ := r x₀
  have hr : ∀ᵐ x ∂ν, r x = c := hx₀.mono (fun x hx => hx.symm)
  have hmem : ∀ᵐ x ∂ν, x ∈ H :=
    ae_restrict_mem (isOpen_affinePositiveHalfSpace n 0).measurableSet
  have hvreal := halfSpaceRealZeroBoundary_coordinate_ae n v
    (MultiIndex.zero 1)
  refine ⟨c, ?_⟩
  filter_upwards [hr, hmem, hFae, hvreal] with x hx hH hF' hv'
  have hp : 0 < (halfSpaceModeRepresentative n x).re :=
    halfSpaceModeRepresentative_pos n hH
  have hFre : (F x).re = c * (halfSpaceModeRepresentative n x).re := by
    have he : (F x).re / (halfSpaceModeRepresentative n x).re = c := hx
    exact (div_eq_iff hp.ne').mp he
  rw [← hF']
  apply Complex.ext
  · change (F x).re = ((c : ℂ) * halfSpaceModeRepresentative n x).re
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact hFre
  · have hFim : (F x).im = 0 := by rw [hF']; exact hv'
    change (F x).im = ((c : ℂ) * halfSpaceModeRepresentative n x).im
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      halfSpaceModeRepresentative_im, mul_zero, zero_mul, add_zero]
    exact hFim

end StrongCoupling.Pekar

end

section

open MeasureTheory
namespace StrongCoupling.Pekar

theorem halfSpaceGroundStateIdentity
    (n : ℝ³) (hn : ‖n‖ = 1) :
    (∀ (φ : HalfSpaceCompactTest n)
      (hφ : ∀ x, (φ.val.val x).im = 0),
      halfSpaceForm n hn
        (halfSpaceGround_realCorePoint n φ hφ) =
        (∑ j : Fin 3, ∫ x in positiveNormalHalfSpace n,
          ((halfSpaceModeRepresentative n x).re) ^ 2 *
            (fderiv ℝ (halfSpaceGroundRatioFunction n φ) x
              (axis j)) ^ 2) +
        (1 / 2 : ℝ) *
          ∫ x in positiveNormalHalfSpace n,
            ∫ y in positiveNormalHalfSpace n,
              halfSpaceModeKernel n x y *
                (halfSpaceModeRepresentative n x).re *
                (halfSpaceModeRepresentative n y).re *
                (halfSpaceGroundRatioFunction n φ x -
                  halfSpaceGroundRatioFunction n φ y) ^ 2) ∧
    (∀ v : HalfSpaceRealZeroBoundarySpace n,
      0 ≤ halfSpaceForm n hn v) ∧
    (∀ v : HalfSpaceRealZeroBoundarySpace n,
      halfSpaceForm n hn v = 0 →
        ∃ c : ℝ,
          v.val.val (MultiIndex.zero 1) =ᵐ[
            (volume : Measure ℝ³).restrict
              (positiveNormalHalfSpace n)]
            (fun x => c • halfSpaceModeRepresentative n x)) := by
  refine ⟨?_, halfSpaceForm_nonneg n hn, ?_⟩
  · intro φ hφ
    rw [halfSpaceForm,
      realOddExtension_core n hn φ hφ,
      halfSpaceGround_compact_realForm_identity n hn φ]
    ring
  · intro v hv
    exact halfSpaceForm_eq_zero_iff_mode_ae n hn v hv

end StrongCoupling.Pekar

end
