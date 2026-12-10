module

public import StrongCoupling.Analysis.Sobolev.Scale
public import StrongCoupling.Analysis.Sobolev.FiniteMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import StrongCoupling.Analysis.Sobolev.ProductRule
public import Mathlib.Analysis.SpecificLimits.Basic
public import StrongCoupling.Analysis.Sobolev.Leibniz
public import StrongCoupling.Analysis.Sobolev.Multiplication

/-!
# Approximation by expanding cutoffs

The term with no derivative on the cutoff converges by dominated convergence. Every
other term vanishes by the inverse powers of the radius.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace StrongCoupling.Analysis.Sobolev

def cutoffRepresentative (R : ℝ) (u : ℝ³ → ℂ)
    (x : ℝ³) : ℂ := (spatialCutoff R x : ℂ) * u x

lemma cutoffRepresentative_norm_le (R : ℝ) (u : ℝ³ → ℂ)
    (x : ℝ³) : ‖cutoffRepresentative R u x‖ ≤ ‖u x‖ := by
  rw [cutoffRepresentative, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (spatialCutoff_nonneg R x)]
  exact (mul_le_mul_of_nonneg_right (spatialCutoff_le_one R x) (norm_nonneg _)).trans_eq
    (one_mul _)

lemma cutoffRepresentative_sub_norm_le (R : ℝ) (u : ℝ³ → ℂ)
    (x : ℝ³) : ‖cutoffRepresentative R u x - u x‖ ≤ ‖u x‖ := by
  have he : cutoffRepresentative R u x - u x = ((spatialCutoff R x - 1 : ℝ) : ℂ) * u x := by
    simp only [cutoffRepresentative, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [he, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr (spatialCutoff_le_one R x))]
  exact (mul_le_mul_of_nonneg_right (by linarith [spatialCutoff_nonneg R x])
    (norm_nonneg _)).trans_eq (one_mul _)

lemma cutoffRepresentative_memLp (p : ℝ≥0∞) (R : ℝ)
    (u : Lp ℂ p (volume : Measure ℝ³)) :
    MemLp (cutoffRepresentative R u) p volume := by
  have hm : AEStronglyMeasurable (cutoffRepresentative R (u : ℝ³ → ℂ))
      (volume : Measure ℝ³) :=
    (((Complex.continuous_ofReal.comp (spatialCutoff_contDiff R).continuous).stronglyMeasurable.mul
      (Lp.stronglyMeasurable u)).aestronglyMeasurable)
  have hb : ∀ᵐ x ∂(volume : Measure ℝ³),
      ‖cutoffRepresentative R (u : ℝ³ → ℂ) x‖ ≤ 1 * ‖u x‖ :=
    Eventually.of_forall (fun x => by
      simpa only [one_mul] using
        (cutoffRepresentative_norm_le R (u : ℝ³ → ℂ) x))
  exact (Lp.memLp u).of_le_mul hm hb

def cutoffLp (p : ℝ≥0∞) (R : ℝ)
    (u : Lp ℂ p (volume : Measure ℝ³)) : Lp ℂ p (volume : Measure ℝ³) :=
  (cutoffRepresentative_memLp p R u).toLp (cutoffRepresentative R u)

lemma cutoffLp_ae (p : ℝ≥0∞) (R : ℝ)
    (u : Lp ℂ p (volume : Measure ℝ³)) :
    cutoffLp p R u =ᵐ[volume] cutoffRepresentative R u :=
  (cutoffRepresentative_memLp p R u).coeFn_toLp

lemma norm_cutoffLp_le (p : ℝ≥0∞) (R : ℝ)
    (u : Lp ℂ p (volume : Measure ℝ³)) : ‖cutoffLp p R u‖ ≤ ‖u‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.memLp u).eLpNorm_ne_top
  apply eLpNorm_mono_ae (Lp.memLp (cutoffLp p R u)).aestronglyMeasurable
  filter_upwards [cutoffLp_ae p R u] with x hx
  rw [hx]
  exact cutoffRepresentative_norm_le R u x

lemma cutoffRepresentative_support {R : ℝ} (hR : 0 < R)
    (u : ℝ³ → ℂ) :
    tsupport (cutoffRepresentative R u) ⊆ Metric.closedBall 0 (2 * R) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra h
  exact hx (by simp [cutoffRepresentative, spatialCutoff_eq_zero hR (le_of_lt (lt_of_not_ge h))])

lemma cutoffRepresentative_hasCompactSupport {R : ℝ} (hR : 0 < R)
    (u : ℝ³ → ℂ) : HasCompactSupport (cutoffRepresentative R u) :=
  (isCompact_closedBall (0 : ℝ³) (2 * R)).of_isClosed_subset
    (isClosed_tsupport _) (cutoffRepresentative_support hR u)

lemma cutoffRepresentative_integrable (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {R : ℝ} (hR : 0 < R)
    (u : Lp ℂ p (volume : Measure ℝ³)) :
    Integrable (cutoffRepresentative R u) volume := by
  let s := Metric.closedBall (0 : ℝ³) (2 * R)
  let : IsFiniteMeasure ((volume : Measure ℝ³).restrict s) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hi : IntegrableOn (cutoffRepresentative R u) s volume :=
    (Lp.integrableOn_of_finiteMeasureRestriction volume p hp s (cutoffLp p R u)).congr
      (ae_restrict_of_ae (cutoffLp_ae p R u))
  have he : s.indicator (cutoffRepresentative R u) = cutoffRepresentative R u := by
    funext x
    by_cases hx : x ∈ s
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      apply Eq.symm
      by_contra hz
      exact hx (cutoffRepresentative_support hR u (subset_tsupport _ hz))
  rw [← he]
  exact hi.integrable_indicator measurableSet_closedBall

lemma cutoffRepresentative_eventually_eq (u : ℝ³ → ℂ)
    (x : ℝ³) :
    ∀ᶠ n : ℕ in atTop, cutoffRepresentative ((n : ℝ) + 1) u x = u x := by
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  filter_upwards [eventually_ge_atTop N] with n hn
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  have hx : ‖x‖ ≤ (n : ℝ) + 1 := by
    have hh : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  simp only [cutoffRepresentative, spatialCutoff_eq_one hpos hx, Complex.ofReal_one, one_mul]

lemma tendsto_eLpNorm_cutoffRepresentative_sub (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (u : Lp ℂ p (volume : Measure ℝ³)) :
    Tendsto (fun n : ℕ => eLpNorm (cutoffRepresentative ((n : ℝ) + 1) u - (u : ℝ³ → ℂ)) p volume)
      atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hm (n : ℕ) := ((cutoffRepresentative_memLp p ((n : ℝ) + 1) u).sub (Lp.memLp u)).aestronglyMeasurable
  have hD : Tendsto (fun n : ℕ => ∫⁻ x,
      ‖cutoffRepresentative ((n : ℝ) + 1) u x - u x‖ₑ ^ p.toReal ∂volume) atTop (𝓝 0) := by
    suffices Tendsto (fun n : ℕ => ∫⁻ x,
        ‖cutoffRepresentative ((n : ℝ) + 1) u x - u x‖ₑ ^ p.toReal ∂volume)
        atTop (𝓝 (∫⁻ _x : ℝ³, (0 : ℝ≥0∞) ∂volume)) by
      simpa only [lintegral_zero] using this
    apply tendsto_lintegral_of_dominated_convergence (fun x => ‖u x‖ₑ ^ p.toReal)
    · intro n
      exact (((Complex.continuous_ofReal.comp (spatialCutoff_contDiff ((n : ℝ) + 1)).continuous).stronglyMeasurable.mul
        (Lp.stronglyMeasurable u)).sub (Lp.stronglyMeasurable u)).measurable.eNorm.pow_const p.toReal
    · intro n
      exact Eventually.of_forall (fun x => ENNReal.rpow_le_rpow
        ((eNorm_le_iff_norm_le).mpr (cutoffRepresentative_sub_norm_le _ u x)) hpr.le)
    · exact (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp (Lp.memLp u)).ne
    · exact Eventually.of_forall (fun x => by
        apply tendsto_const_nhds.congr'
        filter_upwards [cutoffRepresentative_eventually_eq u x] with n hn
        simp only [hn, sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos hpr])
  have hpow := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).continuousAt.tendsto.comp hD
  simpa only [Function.comp_def, Pi.sub_apply, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp (hm _),
    ENNReal.zero_rpow_of_pos (div_pos zero_lt_one hpr)] using hpow

theorem cutoffLp_tendsto (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (u : Lp ℂ p (volume : Measure ℝ³)) :
    Tendsto (fun n : ℕ => cutoffLp p ((n : ℝ) + 1) u) atTop (𝓝 u) := by
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (fun n : ℕ => cutoffRepresentative ((n : ℝ) + 1) u)
    (fun n => cutoffRepresentative_memLp p ((n : ℝ) + 1) u) u (Lp.memLp u)).mpr
      (tendsto_eLpNorm_cutoffRepresentative_sub p hp u)
  simpa only [cutoffLp, Lp.toLp_coeFn] using h

theorem norm_cutoffLp_sub_tendsto (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (u : Lp ℂ p (volume : Measure ℝ³)) :
    Tendsto (fun n : ℕ => ‖cutoffLp p ((n : ℝ) + 1) u - u‖) atTop (𝓝 0) := by
  simpa only [sub_self, norm_zero] using ((cutoffLp_tendsto p hp u).sub
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => u) atTop (𝓝 u))).norm

end StrongCoupling.Analysis.Sobolev

open MeasureTheory Filter
open scoped Topology ContDiff
namespace StrongCoupling.Analysis.Sobolev

lemma contDiff_complex_spatialCutoff (R : ℝ) :
    ContDiff ℝ ∞ (fun x => (spatialCutoff R x : ℂ)) := by
  change ContDiff ℝ ∞ (Complex.ofRealCLM ∘ spatialCutoff R)
  exact Complex.ofRealCLM.contDiff.comp (spatialCutoff_contDiff R)

/-- A fixed bound per admitted derivative, independent of the cutoff radius. -/
def spatialCutoffDerivativeConstant {m : ℕ} (β : MultiIndex m) : ℝ :=
  (spatialCutoff_coefficientDerivative_bound β).choose

lemma spatialCutoffDerivativeConstant_nonneg {m : ℕ} (β : MultiIndex m) :
    0 ≤ spatialCutoffDerivativeConstant β :=
  (spatialCutoff_coefficientDerivative_bound β).choose_spec.1

lemma spatialCutoffDerivativeConstant_bound {m : ℕ} (β : MultiIndex m)
    (R : ℝ) (hR : 0 < R) :
    ∀ᵐ x ∂(volume : Measure ℝ³),
      ‖coefficientDerivative β (fun y => (spatialCutoff R y : ℂ)) x‖ ≤
        spatialCutoffDerivativeConstant β * (R⁻¹) ^ β.degree :=
  Eventually.of_forall ((spatialCutoff_coefficientDerivative_bound β).choose_spec.2 R hR)

/-- Multiplication by a cutoff derivative uses the bounded L² operator of PolaronLibrary. -/
def spatialCutoffDerivativeMultiplier {m : ℕ} (β : MultiIndex m)
    (R : ℝ) (hR : 0 < R) : L²₃ →L[ℂ] L²₃ :=
  boundedMultiplier (coefficientDerivative β (fun y => (spatialCutoff R y : ℂ)))
    (contDiff_coefficientDerivative β (contDiff_complex_spatialCutoff R)).continuous.measurable
    (spatialCutoffDerivativeConstant_bound β R hR)

lemma spatialCutoffDerivativeMultiplier_ae {m : ℕ} (β : MultiIndex m)
    (R : ℝ) (hR : 0 < R) (u : L²₃) :
    (fun x => coefficientDerivative β (fun y => (spatialCutoff R y : ℂ)) x * u x)
      =ᵐ[volume] spatialCutoffDerivativeMultiplier β R hR u := by
  have he := boundedMultiplier_ae (K := ℂ) (E := ℂ)
    (coefficientDerivative β (fun y => (spatialCutoff R y : ℂ)))
    (contDiff_coefficientDerivative β (contDiff_complex_spatialCutoff R)).continuous.measurable
    (spatialCutoffDerivativeConstant_bound β R hR) u
  filter_upwards [he] with x hx
  simpa only [spatialCutoffDerivativeMultiplier, smul_eq_mul] using hx

lemma spatialCutoffDerivativeMultiplier_opNorm_le {m : ℕ} (β : MultiIndex m)
    (R : ℝ) (hR : 0 < R) :
    ‖spatialCutoffDerivativeMultiplier β R hR‖ ≤
      spatialCutoffDerivativeConstant β * (R⁻¹) ^ β.degree :=
  boundedMultiplier_opNorm_le _ _
    (mul_nonneg (spatialCutoffDerivativeConstant_nonneg β) (pow_nonneg (inv_nonneg.mpr hR.le) _)) _

lemma spatialCutoffDerivativeMultiplier_norm_le {m : ℕ} (β : MultiIndex m)
    (R : ℝ) (hR : 0 < R) (u : L²₃) :
    ‖spatialCutoffDerivativeMultiplier β R hR u‖ ≤
      (spatialCutoffDerivativeConstant β * (R⁻¹) ^ β.degree) * ‖u‖ :=
  (spatialCutoffDerivativeMultiplier β R hR).le_opNorm u |>.trans
    (mul_le_mul_of_nonneg_right (spatialCutoffDerivativeMultiplier_opNorm_le β R hR) (norm_nonneg u))

lemma spatialCutoffDerivativeMultiplier_zero (m : ℕ) (R : ℝ) (hR : 0 < R)
    (u : L²₃) :
    spatialCutoffDerivativeMultiplier (MultiIndex.zero m) R hR u = cutoffLp 2 R u := by
  apply Lp.ext
  filter_upwards [spatialCutoffDerivativeMultiplier_ae (MultiIndex.zero m) R hR u,
    cutoffLp_ae 2 R u] with x hmul hcut
  simpa only [coefficientDerivative_zero, cutoffRepresentative] using hmul.symm.trans hcut.symm

/-- Every positive-order derivative term vanishes along the radii n+1. -/
lemma spatialCutoffDerivativeMultiplier_norm_tendsto_zero {m : ℕ} (β : MultiIndex m)
    (hβ : 0 < β.degree) (u : L²₃) :
    Tendsto (fun n : ℕ => ‖spatialCutoffDerivativeMultiplier β ((n : ℝ) + 1)
      (by positivity) u‖) atTop (𝓝 0) := by
  have hi : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hp := hi.pow β.degree
  have hz : Tendsto (fun n : ℕ =>
      (spatialCutoffDerivativeConstant β * (((n : ℝ) + 1)⁻¹) ^ β.degree) * ‖u‖)
      atTop (𝓝 0) := by
    simpa only [zero_pow (Nat.ne_of_gt hβ), mul_zero, zero_mul] using
      (tendsto_const_nhds.mul hp).mul tendsto_const_nhds
  exact squeeze_zero (fun n => norm_nonneg _)
    (fun n => spatialCutoffDerivativeMultiplier_norm_le β ((n : ℝ) + 1) (by positivity) u) hz

end StrongCoupling.Analysis.Sobolev

open MeasureTheory Filter Finset
open scoped Topology
namespace StrongCoupling.Analysis.Sobolev

/-- The literal finite sum of bounded cutoff-derivative multipliers. -/
def cutoffLeibnizCoordinate {m : ℕ} (β : MultiIndex m)
    (R : ℝ) (hR : 0 < R) (g : Ambient m) : L²₃ :=
  ∑ γ ∈ β.lowerBox, β.chooseCoeff γ •
    spatialCutoffDerivativeMultiplier γ R hR (g (β.subIndex γ))

lemma cutoffLeibnizCoordinate_tendsto {m : ℕ} (β : MultiIndex m)
    (g : Ambient m) :
    Tendsto (fun n : ℕ => cutoffLeibnizCoordinate β ((n : ℝ) + 1) (by positivity) g)
      atTop (𝓝 (g β)) := by
  classical
  let T (γ : MultiIndex m) (n : ℕ) : L²₃ :=
    β.chooseCoeff γ • spatialCutoffDerivativeMultiplier γ ((n : ℝ) + 1)
      (by positivity) (g (β.subIndex γ))
  let L (γ : MultiIndex m) : L²₃ :=
    if γ = MultiIndex.zero m then g β else 0
  have hlim (γ : MultiIndex m) : Tendsto (T γ) atTop (𝓝 (L γ)) := by
    by_cases hγ : γ = MultiIndex.zero m
    · subst γ
      simpa only [T, L, ite_true, MultiIndex.chooseCoeff_zero, one_smul,
        MultiIndex.subIndex_zero, spatialCutoffDerivativeMultiplier_zero] using
        cutoffLp_tendsto 2 (by norm_num) (g β)
    · have hd : 0 < γ.degree := by
        by_contra hn
        exact hγ (γ.eq_zero_of_degree_eq_zero (Nat.eq_zero_of_not_pos hn))
      have hz : Tendsto (fun n : ℕ =>
          spatialCutoffDerivativeMultiplier γ ((n : ℝ) + 1) (by positivity)
            (g (β.subIndex γ))) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr
          (spatialCutoffDerivativeMultiplier_norm_tendsto_zero γ hd (g (β.subIndex γ)))
      simpa only [T, L, ite_eq_right hγ, smul_zero] using hz.const_smul (β.chooseCoeff γ)
  have hsum (s : Finset (MultiIndex m)) :
      Tendsto (fun n => ∑ γ ∈ s, T γ n) atTop (𝓝 (∑ γ ∈ s, L γ)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert γ s hγ ih =>
      simpa only [Finset.sum_insert hγ] using (hlim γ).add ih
  have he : (∑ γ ∈ β.lowerBox, L γ) = g β := by
    simp [L, β.zero_mem_lowerBox]
  simpa only [he, T, cutoffLeibnizCoordinate] using hsum β.lowerBox

end StrongCoupling.Analysis.Sobolev

open MeasureTheory Filter
open scoped Topology
namespace StrongCoupling.Analysis.Sobolev

/-- The fixed smooth cutoff applied by the already proved weak Leibniz rule. -/
def cutoff (m : ℕ) (R : ℝ) (hR : 0 < R) (g : WeakSpace m) : WeakSpace m :=
  multiply (fun y => (spatialCutoff R y : ℂ)) (contDiff_complex_spatialCutoff R)
    (fun β => spatialCutoffDerivativeConstant β * (R⁻¹) ^ β.degree)
    (fun β => spatialCutoffDerivativeConstant_bound β R hR) g

lemma cutoff_coordinate (m : ℕ) (R : ℝ) (hR : 0 < R)
    (g : WeakSpace m) (β : MultiIndex m) :
    (cutoff m R hR g).val β = cutoffLeibnizCoordinate β R hR g.val := rfl

lemma cutoff_zeroth (m : ℕ) (R : ℝ) (hR : 0 < R) (g : WeakSpace m) :
    (cutoff m R hR g).val (MultiIndex.zero m) =
      cutoffLp 2 R (g.val (MultiIndex.zero m)) := by
  rw [cutoff_coordinate]
  simp only [cutoffLeibnizCoordinate, MultiIndex.lowerBox_zero,
    Finset.sum_singleton, MultiIndex.chooseCoeff_self, one_nsmul,
    MultiIndex.subIndex_self, spatialCutoffDerivativeMultiplier_zero]

lemma cutoff_tendsto (m : ℕ) (g : WeakSpace m) :
    Tendsto (fun n : ℕ => cutoff m ((n : ℝ) + 1) (by positivity) g) atTop (𝓝 g) := by
  apply tendsto_subtype_rng.mpr
  have hc : Tendsto (fun n : ℕ => fun β : MultiIndex m =>
      cutoffLeibnizCoordinate β ((n : ℝ) + 1) (by positivity) g.val)
      atTop (𝓝 (fun β : MultiIndex m => g.val β)) :=
    tendsto_pi_nhds.mpr (fun β => cutoffLeibnizCoordinate_tendsto β g.val)
  have ht := ((PiLp.continuous_toLp 2 (fun _ : MultiIndex m => L²₃)).tendsto
    (fun β : MultiIndex m => g.val β)).comp hc
  exact ht

lemma norm_cutoff_sub_tendsto (m : ℕ) (g : WeakSpace m) :
    Tendsto (fun n : ℕ => ‖cutoff m ((n : ℝ) + 1) (by positivity) g - g‖)
      atTop (𝓝 0) := by
  simpa only [sub_self, norm_zero] using
    ((cutoff_tendsto m g).sub
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => g) atTop (𝓝 g))).norm

end StrongCoupling.Analysis.Sobolev
