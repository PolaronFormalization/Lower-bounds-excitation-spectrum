module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.CompMul
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.FDeriv.Star
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import StrongCoupling.Analysis.Sobolev.ChainRule
public import StrongCoupling.Analysis.Sobolev.Modulus

/-!
# Weak derivatives on the zero set

Smooth scalar truncations converge to zero while their derivatives converge to
the indicator of zero. The closed graph then identifies the weak derivative on
the zero set.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open Filter Set
open scoped Topology ContDiff
namespace StrongCoupling.Analysis.Sobolev

def truncationCutoff (x : ℝ) : ℝ := Real.smoothTransition ((4 - x ^ 2) / 3)

lemma truncationCutoff_contDiff : ContDiff ℝ ∞ truncationCutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const 3)

lemma truncationCutoff_nonneg (x : ℝ) : 0 ≤ truncationCutoff x := Real.smoothTransition.nonneg _
lemma truncationCutoff_le_one (x : ℝ) : truncationCutoff x ≤ 1 := Real.smoothTransition.le_one _

lemma truncationCutoff_eq_one {x : ℝ} (hx : |x| ≤ 1) : truncationCutoff x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hsq : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
  nlinarith

lemma truncationCutoff_eq_zero {x : ℝ} (hx : 2 ≤ |x|) : truncationCutoff x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hsq : 4 ≤ x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
  nlinarith

lemma truncationCutoff_support : tsupport truncationCutoff ⊆ Metric.closedBall (0 : ℝ) 2 := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  by_contra h
  exact hx (truncationCutoff_eq_zero (le_of_lt (lt_of_not_ge h)))

lemma truncationCutoff_hasCompactSupport : HasCompactSupport truncationCutoff :=
  (isCompact_closedBall (0 : ℝ) 2).of_isClosed_subset (isClosed_tsupport _) truncationCutoff_support

/-- Smooth compact function equal to the identity near zero. -/
def truncationProfile (t : ℝ) : ℝ := t * truncationCutoff t

lemma truncationProfile_contDiff : ContDiff ℝ ∞ truncationProfile :=
  contDiff_id.mul truncationCutoff_contDiff

lemma truncationProfile_hasCompactSupport : HasCompactSupport truncationProfile :=
  truncationCutoff_hasCompactSupport.mul_left

@[simp] lemma truncationProfile_zero : truncationProfile 0 = 0 := by simp [truncationProfile]

lemma truncationProfile_eq_self {t : ℝ} (ht : |t| ≤ 1) : truncationProfile t = t := by
  rw [truncationProfile, truncationCutoff_eq_one ht, mul_one]

lemma truncationProfile_eq_zero {t : ℝ} (ht : 2 ≤ |t|) : truncationProfile t = 0 := by
  rw [truncationProfile, truncationCutoff_eq_zero ht, mul_zero]

lemma norm_truncationProfile_le (t : ℝ) : ‖truncationProfile t‖ ≤ ‖t‖ := by
  rw [truncationProfile, norm_mul, Real.norm_of_nonneg (truncationCutoff_nonneg t)]
  exact mul_le_of_le_one_right (norm_nonneg _) (truncationCutoff_le_one t)

@[simp] lemma deriv_truncationProfile_zero : deriv truncationProfile 0 = 1 := by
  unfold truncationProfile
  change deriv (id * truncationCutoff) 0 = 1
  rw [deriv_mul differentiableAt_id (truncationCutoff_contDiff.differentiable (by simp) 0)]
  change deriv id 0 * truncationCutoff 0 + (0 : ℝ) * deriv truncationCutoff 0 = 1
  simp only [deriv_id, one_mul, zero_mul, add_zero]
  exact truncationCutoff_eq_one (by norm_num)

lemma deriv_truncationProfile_eq_zero {t : ℝ} (ht : 2 < |t|) : deriv truncationProfile t = 0 := by
  apply deriv_of_notMem_tsupport
  intro hmem
  have hsub : tsupport truncationProfile ⊆ tsupport truncationCutoff := tsupport_mul_subset_right
  have hb := truncationCutoff_support (hsub hmem)
  have hab : |t| ≤ 2 := by simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hb
  exact (not_le_of_gt ht) hab

lemma exists_truncationProfile_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖deriv truncationProfile t‖ ≤ C := by
  obtain ⟨C, hC⟩ := truncationProfile_hasCompactSupport.deriv.exists_bound_of_continuous
    (truncationProfile_contDiff.continuous_deriv (by simp))
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

/-- The scaled function εF(t/ε). -/
def scaledTruncation (ε t : ℝ) : ℝ := ε * truncationProfile (ε⁻¹ * t)

lemma scaledTruncation_contDiff (ε : ℝ) : ContDiff ℝ ∞ (scaledTruncation ε) :=
  contDiff_const.mul (truncationProfile_contDiff.comp (contDiff_const.mul contDiff_id))

@[simp] lemma scaledTruncation_zero (ε : ℝ) : scaledTruncation ε 0 = 0 := by
  simp [scaledTruncation]

lemma scaledTruncation_eq (ε t : ℝ) (hε : ε ≠ 0) :
    scaledTruncation ε t = t * truncationCutoff (ε⁻¹ * t) := by
  unfold scaledTruncation truncationProfile
  field_simp [hε]

lemma norm_scaledTruncation_le (ε t : ℝ) (hε : ε ≠ 0) :
    ‖scaledTruncation ε t‖ ≤ ‖t‖ := by
  rw [scaledTruncation_eq ε t hε, norm_mul,
    Real.norm_of_nonneg (truncationCutoff_nonneg _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (truncationCutoff_le_one _)

lemma deriv_scaledTruncation (ε t : ℝ) (hε : ε ≠ 0) :
    deriv (scaledTruncation ε) t = deriv truncationProfile (ε⁻¹ * t) := by
  unfold scaledTruncation
  rw [deriv_const_mul_field, deriv_comp_mul_left]
  simp only [smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hε, one_mul]

lemma scaledTruncation_eq_zero {ε t : ℝ} (hε : 0 < ε) (ht : 2 * ε ≤ |t|) :
    scaledTruncation ε t = 0 := by
  unfold scaledTruncation
  rw [truncationProfile_eq_zero, mul_zero]
  rw [abs_mul, abs_of_pos (inv_pos.mpr hε), inv_mul_eq_div]
  exact (le_div_iff₀ hε).mpr ht

lemma deriv_scaledTruncation_eq_zero {ε t : ℝ} (hε : 0 < ε) (ht : 2 * ε < |t|) :
    deriv (scaledTruncation ε) t = 0 := by
  rw [deriv_scaledTruncation ε t hε.ne']
  apply deriv_truncationProfile_eq_zero
  rw [abs_mul, abs_of_pos (inv_pos.mpr hε), inv_mul_eq_div]
  exact (lt_div_iff₀ hε).mpr ht

lemma exists_scaledTruncation_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ t : ℝ, ‖deriv (scaledTruncation ε) t‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := exists_truncationProfile_deriv_bound
  refine ⟨C, hC, ?_⟩
  intro ε hε t
  rw [deriv_scaledTruncation ε t hε.ne']
  exact hb _

lemma tendsto_scaledTruncation_zero (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hlim : Tendsto ε atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => scaledTruncation (ε n) t) atTop (𝓝 0) := by
  by_cases ht : t = 0
  · subst t
    simpa only [scaledTruncation_zero] using (tendsto_const_nhds (x := (0 : ℝ)))
  · apply tendsto_const_nhds.congr'
    filter_upwards [hlim.eventually (gt_mem_nhds (half_pos (abs_pos.mpr ht)))] with n hn
    exact (scaledTruncation_eq_zero (hε n) (by linarith)).symm

lemma tendsto_deriv_scaledTruncation (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (hlim : Tendsto ε atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => deriv (scaledTruncation (ε n)) t) atTop
      (𝓝 (if t = 0 then (1 : ℝ) else 0)) := by
  by_cases ht : t = 0
  · subst t
    have he (n : ℕ) : deriv (scaledTruncation (ε n)) 0 = 1 := by
      rw [deriv_scaledTruncation _ _ (hε n).ne', mul_zero, deriv_truncationProfile_zero]
    simp only [he, ite_true]
    exact tendsto_const_nhds
  · simp only [ht, ite_false]
    apply tendsto_const_nhds.congr'
    filter_upwards [hlim.eventually (gt_mem_nhds (half_pos (abs_pos.mpr ht)))] with n hn
    exact (deriv_scaledTruncation_eq_zero (hε n) (by linarith)).symm

/-- Real truncation acting on a complex input through its real component. -/
def complexTruncation (ε : ℝ) (z : ℂ) : ℂ := (scaledTruncation ε z.re : ℂ)

lemma complexTruncation_contDiff (ε : ℝ) : ContDiff ℝ ∞ (complexTruncation ε) :=
  Complex.ofRealCLM.contDiff.comp ((scaledTruncation_contDiff ε).comp Complex.reCLM.contDiff)

@[simp] lemma complexTruncation_zero (ε : ℝ) : complexTruncation ε 0 = 0 := by
  simp [complexTruncation]

lemma fderiv_complexTruncation_apply (ε : ℝ) (z w : ℂ) :
    fderiv ℝ (complexTruncation ε) z w =
      ((deriv (scaledTruncation ε) z.re * w.re : ℝ) : ℂ) := by
  have hd := ((scaledTruncation_contDiff ε).differentiable (by simp) z.re).hasDerivAt
  have hc := Complex.ofRealCLM.hasFDerivAt.comp z
    (hd.hasFDerivAt.comp z Complex.reCLM.hasFDerivAt)
  have he := congrArg (fun L : ℂ →L[ℝ] ℂ => L w) hc.fderiv
  change fderiv ℝ (complexTruncation ε) z w =
    ((w.re * deriv (scaledTruncation ε) z.re : ℝ) : ℂ) at he
  simpa only [mul_comm] using he

lemma exists_complexTruncation_fderiv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ z : ℂ,
      ‖fderiv ℝ (complexTruncation ε) z‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := exists_scaledTruncation_deriv_bound
  refine ⟨C, hC, ?_⟩
  intro ε hε z
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro w
  rw [fderiv_complexTruncation_apply, Complex.norm_real, norm_mul]
  exact mul_le_mul (hb ε hε z.re)
    (by simpa only [Real.norm_eq_abs] using Complex.abs_re_le_norm w) (norm_nonneg _) hC

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter Set
open scoped Topology NNReal InnerProductSpace ContDiff
namespace StrongCoupling.Analysis.Sobolev

/-- Each weak derivative vanishes almost everywhere on the zero set. -/
theorem RealWeakSpace.first_coordinate_zero_on_zeroSet
    (g : RealWeakSpace 1) (j : Fin 3) :
    ∀ᵐ x : ℝ³ ∂volume,
      g.val (MultiIndex.zero 1) x = 0 → g.val (firstIndex j) x = 0 := by
  classical
  let u := g.val (MultiIndex.zero 1)
  let ε := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hεlim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let F := fun n => complexTruncation (ε n)
  have hFs (n : ℕ) : ContDiff ℝ ∞ (F n) := complexTruncation_contDiff _
  have hF (n : ℕ) : ContDiff ℝ 1 (F n) := (hFs n).of_le (by simp)
  obtain ⟨C, hC, hbound⟩ := exists_complexTruncation_fderiv_bound
  let derivativeBound : ℝ≥0 := ⟨C, hC⟩
  have hex (n : ℕ) := exists_smoothComposition (F n) (hF n)
    (complexTruncation_zero _) derivativeBound (hbound _ (hε n))
    (RealWeakSpace.toComplex g)
  choose v hv0 hvd using hex
  have hv0' (n : ℕ) : (v n).val (MultiIndex.zero 1) =ᵐ[volume]
      (fun x => F n (u x)) := hv0 n
  have hvd' (n : ℕ) (k : Fin 3) : (v n).val (firstIndex k) =ᵐ[volume]
      (fun x => fderiv ℝ (F n) (u x) (g.val (firstIndex k) x)) := hvd n k
  have hval : Tendsto (fun n => (v n).val (MultiIndex.zero 1)) atTop
      (𝓝 (0 : L²₃)) := by
    have hm (n : ℕ) : AEStronglyMeasurable (fun x => F n (u x)) volume :=
      (hF n).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
    have hl : ∀ᵐ x : ℝ³ ∂volume,
        Tendsto (fun n => F n (u x)) atTop (𝓝 (0 : ℂ)) := by
      apply Eventually.of_forall
      intro x
      have ht := tendsto_scaledTruncation_zero ε hε hεlim (u x).re
      simpa only [Function.comp_def, F, complexTruncation,
        Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0).comp ht
    have hg : Measurable (fun x => ‖u x‖) := (Lp.stronglyMeasurable u).norm.measurable
    have hi : Integrable (fun x => ‖u x‖^2) volume :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
    have hb (n : ℕ) : ∀ᵐ x : ℝ³ ∂volume, ‖F n (u x)‖ ≤ ‖u x‖ := by
      apply Eventually.of_forall
      intro x
      change ‖(scaledTruncation (ε n) (u x).re : ℂ)‖ ≤ ‖u x‖
      rw [Complex.norm_real]
      exact (norm_scaledTruncation_le _ _ (hε n).ne').trans
        (by simpa only [Real.norm_eq_abs] using Complex.abs_re_le_norm (u x))
    obtain ⟨hs, hz, ht⟩ := MathPhys.L2.tendsto_toLp_of_dominated (𝕜 := ℂ) hm hl hg hi hb
    have he (n : ℕ) : (hs n).toLp (fun x => F n (u x)) =
        (v n).val (MultiIndex.zero 1) :=
      Lp.ext ((hs n).coeFn_toLp.trans (hv0' n).symm)
    have he0 : hz.toLp (fun _ : ℝ³ => (0 : ℂ)) = 0 := by
      apply Lp.ext
      exact hz.coeFn_toLp.trans (Lp.coeFn_zero ℂ 2 volume).symm
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [he, he0] using ht
  let Z := fun k (x : ℝ³) =>
    if u x = 0 then g.val (firstIndex k) x else 0
  have hdlim (k : Fin 3) : ∃ d : L²₃, d =ᵐ[volume] Z k ∧
      Tendsto (fun n => (v n).val (firstIndex k)) atTop (𝓝 d) := by
    let D := fun n (x : ℝ³) =>
      fderiv ℝ (F n) (u x) (g.val (firstIndex k) x)
    have hfield (n : ℕ) : AEStronglyMeasurable (fun x => fderiv ℝ (F n) (u x)) volume :=
      ((hF n).continuous_fderiv (by simp)).comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)
    have hm (n : ℕ) : AEStronglyMeasurable (D n) volume :=
      (memLp_operatorField_apply (fun x => fderiv ℝ (F n) (u x)) (hfield n) derivativeBound
        (Eventually.of_forall (fun x => hbound _ (hε n) (u x)))
        (g.val (firstIndex k))).aestronglyMeasurable
    have hl : ∀ᵐ x : ℝ³ ∂volume,
        Tendsto (fun n => D n x) atTop (𝓝 (Z k x)) := by
      filter_upwards [RealWeakSpace.coordinate_ae_real g (MultiIndex.zero 1),
        RealWeakSpace.coordinate_ae_real g (firstIndex k)] with x hu hd
      change (u x).im = 0 at hu
      have hu' : (u x).re = 0 ↔ u x = 0 := by
        constructor
        · intro h
          apply Complex.ext <;> simp [h, hu]
        · intro h
          rw [h]
          rfl
      have hd' : ((g.val (firstIndex k) x).re : ℂ) = g.val (firstIndex k) x := by
        apply Complex.ext <;> simp [hd]
      have ht := tendsto_deriv_scaledTruncation ε hε hεlim (u x).re
      have hprod := ((Complex.continuous_ofReal.tendsto _).comp ht).mul
        (tendsto_const_nhds (x := ((g.val (firstIndex k) x).re : ℂ)))
      have he (n : ℕ) : D n x =
          ((deriv (scaledTruncation (ε n)) (u x).re : ℝ) : ℂ) *
            ((g.val (firstIndex k) x).re : ℂ) := by
        change fderiv ℝ (complexTruncation (ε n)) (u x)
          (g.val (firstIndex k) x) = _
        rw [fderiv_complexTruncation_apply, Complex.ofReal_mul]
      simp only [Function.comp_def] at hprod
      simp_rw [← he] at hprod
      simp only [hu', hd'] at hprod
      change Tendsto (fun n => D n x) atTop
        (𝓝 (if u x = 0 then g.val (firstIndex k) x else 0))
      by_cases hx : u x = 0
      · simpa only [hx, ite_true, Complex.ofReal_one, one_mul] using hprod
      · simpa only [hx, ite_false, Complex.ofReal_zero, zero_mul] using hprod
    have hnorm : Measurable (fun x : ℝ³ =>
        ‖g.val (firstIndex k) x‖) :=
      (Lp.stronglyMeasurable (g.val (firstIndex k))).norm.measurable
    have hg : Measurable (fun x => C * ‖g.val (firstIndex k) x‖) :=
      measurable_const.mul hnorm
    have hi : Integrable (fun x => (C * ‖g.val (firstIndex k) x‖)^2) volume := by
      have hm' : MemLp (g.val (firstIndex k)) 2 volume := Lp.memLp _
      have hs := (memLp_two_iff_integrable_sq_norm hm'.aestronglyMeasurable).mp hm'
      simpa only [mul_pow] using hs.const_mul (C^2)
    have hb (n : ℕ) : ∀ᵐ x : ℝ³ ∂volume,
        ‖D n x‖ ≤ C * ‖g.val (firstIndex k) x‖ := by
      apply Eventually.of_forall
      intro x
      exact ((fderiv ℝ (F n) (u x)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hbound _ (hε n) (u x)) (norm_nonneg _))
    obtain ⟨hs, hz, ht⟩ := MathPhys.L2.tendsto_toLp_of_dominated (𝕜 := ℂ) hm hl hg hi hb
    refine ⟨hz.toLp (Z k), hz.coeFn_toLp, ?_⟩
    have he (n : ℕ) : (hs n).toLp (D n) = (v n).val (firstIndex k) :=
      Lp.ext ((hs n).coeFn_toLp.trans (hvd' n k).symm)
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [he] using ht
  choose d hdrep hdt using hdlim
  have hweak (k : Fin 3) (φ : Test) :
      ⟪Test.toLp 2 φ, d k⟫_ℂ =
        -⟪Test.toLp 2 (Test.coordinateDerivative k φ),
          (0 : L²₃)⟫_ℂ := by
    have he (n : ℕ) : ⟪Test.toLp 2 φ, (v n).val (firstIndex k)⟫_ℂ =
        -⟪Test.toLp 2 (Test.coordinateDerivative k φ),
          (v n).val (MultiIndex.zero 1)⟫_ℂ :=
      weakSpace_adjacent_identity (v n) (MultiIndex.zero 1) k
        (by simp [MultiIndex.degree, MultiIndex.zero]) φ
    have hl : Tendsto (fun n =>
        ⟪Test.toLp 2 φ, (v n).val (firstIndex k)⟫_ℂ) atTop
        (𝓝 ⟪Test.toLp 2 φ, d k⟫_ℂ) := tendsto_const_nhds.inner (hdt k)
    have hr : Tendsto (fun n =>
        -⟪Test.toLp 2 (Test.coordinateDerivative k φ),
          (v n).val (MultiIndex.zero 1)⟫_ℂ) atTop
        (𝓝 (-⟪Test.toLp 2 (Test.coordinateDerivative k φ),
          (0 : L²₃)⟫_ℂ)) := (tendsto_const_nhds.inner hval).neg
    have heq := funext he
    rw [heq] at hl
    exact tendsto_nhds_unique hl hr
  let w := firstOrderOfWeakDerivatives (0 : L²₃) d hweak
  have hw0 : w.val (MultiIndex.zero 1) = 0 := firstOrderCoordinates_zero _ _
  have hw : w = 0 := weakSpace_zero_of_zeroth_zero w hw0
  have hd0 : d j = 0 := by
    calc
      d j = w.val (firstIndex j) := (firstOrderCoordinates_first _ _ _).symm
      _ = 0 := by rw [hw]; rfl
  have hz := Lp.eq_zero_iff_ae_eq_zero.mp hd0
  filter_upwards [hdrep j, hz] with x hx hx0
  intro hux
  have he : Z j x = 0 := hx.symm.trans hx0
  simpa only [Z, u, hux, ite_true] using he

end StrongCoupling.Analysis.Sobolev

end
