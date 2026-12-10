module

public import MathPhys.Analysis.Measure.Dominated
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import StrongCoupling.Analysis.Sobolev.Reflection
public import StrongCoupling.Analysis.Sobolev.Test

/-!
# Smooth approximation of the half-space indicator

A smooth transition across a shrinking strip converges strongly as a multiplier
on L².
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open Set Filter
open scoped Topology ContDiff InnerProductSpace
namespace StrongCoupling.Analysis.Sobolev

def halfSpaceBoundaryProfile (t : ℝ) : ℝ := Real.smoothTransition (t - 1)

lemma halfSpaceBoundaryProfile_contDiff : ContDiff ℝ ∞ halfSpaceBoundaryProfile :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

lemma halfSpaceBoundaryProfile_nonneg (t : ℝ) : 0 ≤ halfSpaceBoundaryProfile t :=
  Real.smoothTransition.nonneg _

lemma halfSpaceBoundaryProfile_le_one (t : ℝ) : halfSpaceBoundaryProfile t ≤ 1 :=
  Real.smoothTransition.le_one _

lemma halfSpaceBoundaryProfile_eq_zero {t : ℝ} (ht : t ≤ 1) : halfSpaceBoundaryProfile t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma halfSpaceBoundaryProfile_eq_one {t : ℝ} (ht : 2 ≤ t) : halfSpaceBoundaryProfile t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma deriv_halfSpaceBoundaryProfile_eq_zero_left {t : ℝ} (ht : t < 1) :
    deriv halfSpaceBoundaryProfile t = 0 := by
  have he : halfSpaceBoundaryProfile =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [gt_mem_nhds ht] with s hs
    exact halfSpaceBoundaryProfile_eq_zero hs.le
  exact ((hasDerivAt_const t 0).congr_of_eventuallyEq he).deriv

lemma deriv_halfSpaceBoundaryProfile_eq_zero_right {t : ℝ} (ht : 2 < t) :
    deriv halfSpaceBoundaryProfile t = 0 := by
  have he : halfSpaceBoundaryProfile =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact halfSpaceBoundaryProfile_eq_one hs.le
  exact ((hasDerivAt_const t 1).congr_of_eventuallyEq he).deriv

lemma tsupport_deriv_halfSpaceBoundaryProfile :
    tsupport (deriv halfSpaceBoundaryProfile) ⊆ Icc (1 : ℝ) 2 := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  by_contra hnot
  have hout : t < 1 ∨ 2 < t := by
    simpa only [mem_Icc, not_and_or, not_le] using hnot
  rcases hout with hl | hr
  · exact ht (deriv_halfSpaceBoundaryProfile_eq_zero_left hl)
  · exact ht (deriv_halfSpaceBoundaryProfile_eq_zero_right hr)

lemma exists_halfSpaceBoundaryProfile_deriv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖deriv halfSpaceBoundaryProfile t‖ ≤ C := by
  have hs : HasCompactSupport (deriv halfSpaceBoundaryProfile) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) tsupport_deriv_halfSpaceBoundaryProfile
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous
    (halfSpaceBoundaryProfile_contDiff.continuous_deriv (by simp))
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

/-- Smooth cutoff in the coordinate normal to the boundary plane. -/
def halfSpaceBoundaryCutoff (n : ℝ³) (ε : ℝ)
    (x : ℝ³) : ℝ := halfSpaceBoundaryProfile (ε⁻¹ * ⟪n, x⟫_ℝ)

lemma halfSpaceBoundaryCutoff_contDiff (n : ℝ³) (ε : ℝ) :
    ContDiff ℝ ∞ (halfSpaceBoundaryCutoff n ε) :=
  halfSpaceBoundaryProfile_contDiff.comp (contDiff_const.mul (innerSL ℝ n).contDiff)

lemma halfSpaceBoundaryCutoff_nonneg (n x : ℝ³) (ε : ℝ) :
    0 ≤ halfSpaceBoundaryCutoff n ε x := halfSpaceBoundaryProfile_nonneg _

lemma halfSpaceBoundaryCutoff_le_one (n x : ℝ³) (ε : ℝ) :
    halfSpaceBoundaryCutoff n ε x ≤ 1 := halfSpaceBoundaryProfile_le_one _

lemma halfSpaceBoundaryCutoff_eq_zero (n x : ℝ³)
    {ε : ℝ} (hε : 0 < ε) (hx : ⟪n, x⟫_ℝ ≤ ε) : halfSpaceBoundaryCutoff n ε x = 0 := by
  apply halfSpaceBoundaryProfile_eq_zero
  rw [inv_mul_eq_div]
  exact (div_le_one hε).mpr hx

lemma halfSpaceBoundaryCutoff_eq_one (n x : ℝ³)
    {ε : ℝ} (hε : 0 < ε) (hx : 2 * ε ≤ ⟪n, x⟫_ℝ) : halfSpaceBoundaryCutoff n ε x = 1 := by
  apply halfSpaceBoundaryProfile_eq_one
  rw [inv_mul_eq_div]
  exact (le_div_iff₀ hε).mpr hx

/-- The Fréchet differential on any vector, before a coordinate specialization. -/
lemma fderiv_halfSpaceBoundaryCutoff_apply (n x v : ℝ³) (ε : ℝ) :
    fderiv ℝ (halfSpaceBoundaryCutoff n ε) x v =
      deriv halfSpaceBoundaryProfile (ε⁻¹ * ⟪n, x⟫_ℝ) * ε⁻¹ * ⟪n, v⟫_ℝ := by
  let L : ℝ³ →L[ℝ] ℝ := ε⁻¹ • innerSL ℝ n
  have hd := (halfSpaceBoundaryProfile_contDiff.differentiable (by simp) (L x)).hasDerivAt
  have hc := hd.hasFDerivAt.comp x L.hasFDerivAt
  have he := congrArg (fun T : ℝ³ →L[ℝ] ℝ => T v) hc.fderiv
  change fderiv ℝ (halfSpaceBoundaryCutoff n ε) x v =
    (ε⁻¹ * ⟪n, v⟫_ℝ) * deriv halfSpaceBoundaryProfile (ε⁻¹ * ⟪n, x⟫_ℝ) at he
  rw [he]
  ring

lemma fderiv_halfSpaceBoundaryCutoff_axis (n x : ℝ³)
    (ε : ℝ) (j : Fin 3) :
    fderiv ℝ (halfSpaceBoundaryCutoff n ε) x (axis j) =
      deriv halfSpaceBoundaryProfile (ε⁻¹ * ⟪n, x⟫_ℝ) * ε⁻¹ * n j := by
  rw [fderiv_halfSpaceBoundaryCutoff_apply]
  simp only [axis, EuclideanSpace.inner_single_right,
    one_mul, starRingEnd_apply, star_trivial]

/-- A single real constant bounds every positive-scale unit-normal differential. -/
theorem exists_halfSpaceBoundaryCutoff_fderiv_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℝ³, ‖n‖ = 1 →
      ∀ ε : ℝ, 0 < ε → ∀ x : ℝ³,
        ‖fderiv ℝ (halfSpaceBoundaryCutoff n ε) x‖ ≤ C / ε := by
  obtain ⟨C, hC, hb⟩ := exists_halfSpaceBoundaryProfile_deriv_bound
  refine ⟨C, hC, ?_⟩
  intro n hn ε hε x
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hC hε.le)
  intro v
  rw [fderiv_halfSpaceBoundaryCutoff_apply, norm_mul, norm_mul,
    Real.norm_of_nonneg (inv_nonneg.mpr hε.le), div_eq_mul_inv]
  have hi : ‖⟪n, v⟫_ℝ‖ ≤ ‖v‖ := by
    simpa only [Real.norm_eq_abs, hn, one_mul] using abs_real_inner_le_norm n v
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right (hb _) (inv_nonneg.mpr hε.le)) hi
      (norm_nonneg _) (mul_nonneg hC (inv_nonneg.mpr hε.le))

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
namespace StrongCoupling.Analysis.Sobolev

lemma halfSpaceBoundaryCutoff_tendsto (n x : ℝ³)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (ht : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k => halfSpaceBoundaryCutoff n (ε k) x) atTop
      (𝓝 (if 0 < ⟪n, x⟫_ℝ then (1 : ℝ) else 0)) := by
  by_cases hx : 0 < ⟪n, x⟫_ℝ
  · rw [ite_eq_left hx]
    apply tendsto_const_nhds.congr'
    filter_upwards [ht.eventually (gt_mem_nhds (half_pos hx))] with k hk
    exact (halfSpaceBoundaryCutoff_eq_one n x (hε k) (by linarith)).symm
  · rw [ite_eq_right hx]
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall (fun k =>
      (halfSpaceBoundaryCutoff_eq_zero n x (hε k)
        ((le_of_not_gt hx).trans (hε k).le)).symm)

lemma measurableSet_positiveNormal (n : ℝ³) :
    MeasurableSet {x : ℝ³ | 0 < ⟪n, x⟫_ℝ} :=
  isOpen_lt continuous_const (innerSL ℝ n).continuous |>.measurableSet

lemma halfSpaceBoundaryCutoff_smul_memLp (n : ℝ³) (ε : ℝ)
    (u : L²₃) :
    MemLp (fun x => halfSpaceBoundaryCutoff n ε x • u x) 2 volume := by
  have hm : AEStronglyMeasurable (fun x => halfSpaceBoundaryCutoff n ε x • u x) volume := by
    simpa only [Pi.smul_def'] using
      (halfSpaceBoundaryCutoff_contDiff n ε).continuous.aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable u)
  apply (Lp.memLp u).of_le hm
  exact Eventually.of_forall (fun x => by
    rw [norm_smul, Real.norm_of_nonneg (halfSpaceBoundaryCutoff_nonneg n x ε)]
    exact mul_le_of_le_one_left (norm_nonneg _) (halfSpaceBoundaryCutoff_le_one n x ε))

def halfSpaceBoundaryCutoffLp (n : ℝ³) (ε : ℝ)
    (u : L²₃) : L²₃ :=
  (halfSpaceBoundaryCutoff_smul_memLp n ε u).toLp
    (fun x => halfSpaceBoundaryCutoff n ε x • u x)

def positiveHalfSpaceLp (n : ℝ³) (u : L²₃) :
    L²₃ :=
  (MemLp.indicator (measurableSet_positiveNormal n).nullMeasurableSet (Lp.memLp u)).toLp
    ({x : ℝ³ | 0 < ⟪n, x⟫_ℝ}.indicator u)

lemma halfSpaceBoundaryCutoffLp_ae (n : ℝ³) (ε : ℝ)
    (u : L²₃) :
    halfSpaceBoundaryCutoffLp n ε u =ᵐ[volume]
      (fun x => halfSpaceBoundaryCutoff n ε x • u x) :=
  (halfSpaceBoundaryCutoff_smul_memLp n ε u).coeFn_toLp

lemma positiveHalfSpaceLp_ae (n : ℝ³) (u : L²₃) :
    positiveHalfSpaceLp n u =ᵐ[volume]
      {x : ℝ³ | 0 < ⟪n, x⟫_ℝ}.indicator u :=
  (MemLp.indicator (measurableSet_positiveNormal n).nullMeasurableSet (Lp.memLp u)).coeFn_toLp

/-- Multiplication by the cutoff converges to restriction followed by extension by zero in
L². -/
theorem halfSpaceBoundaryCutoffLp_tendsto (n : ℝ³)
    (u : L²₃) (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k)
    (ht : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k => halfSpaceBoundaryCutoffLp n (ε k) u) atTop
      (𝓝 (positiveHalfSpaceLp n u)) := by
  have hm (k : ℕ) : AEStronglyMeasurable
      (fun x => halfSpaceBoundaryCutoff n (ε k) x • u x) volume :=
    (halfSpaceBoundaryCutoff_smul_memLp n (ε k) u).aestronglyMeasurable
  have hl : ∀ᵐ x : ℝ³ ∂volume,
      Tendsto (fun k => halfSpaceBoundaryCutoff n (ε k) x • u x) atTop
        (𝓝 ({x : ℝ³ | 0 < ⟪n, x⟫_ℝ}.indicator u x)) := by
    apply Eventually.of_forall
    intro x
    have h := (halfSpaceBoundaryCutoff_tendsto n x ε hε ht).smul_const (u x)
    simpa only [Set.indicator_apply, ite_smul, one_smul, zero_smul, Set.mem_ofPred_eq] using h
  have hi : Integrable (fun x => ‖u x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hb (k : ℕ) : ∀ᵐ x : ℝ³ ∂volume,
      ‖halfSpaceBoundaryCutoff n (ε k) x • u x‖ ≤ ‖u x‖ :=
    Eventually.of_forall (fun x => by
      rw [norm_smul, Real.norm_of_nonneg (halfSpaceBoundaryCutoff_nonneg n x (ε k))]
      exact mul_le_of_le_one_left (norm_nonneg _) (halfSpaceBoundaryCutoff_le_one n x (ε k)))
  obtain ⟨hs, hf, hconv⟩ := MathPhys.L2.tendsto_toLp_of_dominated (𝕜 := ℂ) hm hl
    (Lp.stronglyMeasurable u).norm.measurable hi hb
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact hconv

end StrongCoupling.Analysis.Sobolev

end
