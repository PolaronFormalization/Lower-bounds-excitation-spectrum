module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import StrongCoupling.Analysis.Riesz
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Classical.Uniqueness.Monotonicity
public import StrongCoupling.Analysis.Riesz.Newton

/-!
# The radial Volterra integral equation
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Set
open scoped Interval
namespace StrongCoupling.Pekar

def radialVolterraKernel (r s : ℝ) : ℝ := s * (1 - s / r)

def radialVolterraPotential (q : ℝ → ℝ) (r : ℝ) : ℝ :=
  4 * Real.pi * ∫ s in (0 : ℝ)..r, radialVolterraKernel r s * q s ^ 2

lemma radialVolterraPotential_zero (q : ℝ → ℝ) : radialVolterraPotential q 0 = 0 := by
  simp [radialVolterraPotential]

lemma radialVolterraKernel_nonneg {r s : ℝ} (hr : 0 < r) (hs : s ∈ Icc 0 r) :
    0 ≤ radialVolterraKernel r s := by
  exact mul_nonneg hs.1 (sub_nonneg.mpr ((div_le_one hr).mpr hs.2))

lemma radialVolterraKernel_pos {r s : ℝ} (hr : 0 < r) (hs : s ∈ Ioo 0 r) :
    0 < radialVolterraKernel r s :=
  mul_pos hs.1 (sub_pos.mpr ((div_lt_one hr).mpr hs.2))

lemma integral_radialVolterraKernel {r : ℝ} (hr : 0 ≤ r) :
    (∫ s in (0 : ℝ)..r, radialVolterraKernel r s) = r ^ 2 / 6 := by
  rcases hr.eq_or_lt with he | hp
  · subst r
    simp
  have hf : radialVolterraKernel r = (fun s : ℝ => s) - (fun s => s ^ 2 / r) := by
    funext s
    unfold radialVolterraKernel
    simp only [Pi.sub_apply]
    ring
  have hi := intervalIntegral.integral_sub
    (continuous_id.intervalIntegrable (μ := (volume : Measure ℝ)) 0 r)
    (((continuous_id.pow 2).div_const r).intervalIntegrable (μ := (volume : Measure ℝ)) 0 r)
  simp only [Pi.pow_apply, id_eq] at hi
  rw [hf]
  change (∫ s in (0 : ℝ)..r, s - s ^ 2 / r) = r ^ 2 / 6
  rw [hi, intervalIntegral.integral_div, integral_id, integral_pow]
  norm_num
  field_simp [hp.ne']
  ring

lemma radialVolterraPotential_nonneg (q : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ radialVolterraPotential q r := by
  rcases hr.eq_or_lt with he | hp
  · subst r
    simp [radialVolterraPotential_zero]
  apply mul_nonneg (by positivity)
  exact intervalIntegral.integral_nonneg hp.le
    (fun s hs => mul_nonneg (radialVolterraKernel_nonneg hp hs) (sq_nonneg _))

lemma radialVolterraPotential_le (q : ℝ → ℝ) (hq : Continuous q)
    {r B : ℝ} (hr : 0 ≤ r) (hB : 0 ≤ B)
    (hb : ∀ s ∈ Icc 0 r, |q s| ≤ B) :
    radialVolterraPotential q r ≤ (2 * Real.pi / 3) * r ^ 2 * B ^ 2 := by
  rcases hr.eq_or_lt with he | hp
  · subst r
    simp [radialVolterraPotential_zero]
  have hk : Continuous (radialVolterraKernel r) :=
    continuous_id.mul (continuous_const.sub (continuous_id.div_const r))
  have hfi : IntervalIntegrable (fun s : ℝ => radialVolterraKernel r s * q s ^ 2) volume 0 r :=
    (hk.mul (hq.pow 2)).intervalIntegrable 0 r
  have hgi : IntervalIntegrable (fun s : ℝ => radialVolterraKernel r s * B ^ 2) volume 0 r :=
    (hk.mul continuous_const).intervalIntegrable 0 r
  have hsq (s : ℝ) (hs : s ∈ Icc 0 r) : q s ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs (q s)]
    exact (sq_le_sq₀ (abs_nonneg _) hB).mpr (hb s hs)
  have hi : (∫ s in (0 : ℝ)..r, radialVolterraKernel r s * q s ^ 2) ≤
      ∫ s in (0 : ℝ)..r, radialVolterraKernel r s * B ^ 2 :=
    intervalIntegral.integral_mono_on hp.le hfi hgi (fun s hs =>
      mul_le_mul_of_nonneg_left (hsq s hs) (radialVolterraKernel_nonneg hp hs))
  unfold radialVolterraPotential
  calc
    _ ≤ 4 * Real.pi * ∫ s in (0 : ℝ)..r, radialVolterraKernel r s * B ^ 2 :=
      mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by
      rw [intervalIntegral.integral_mul_const, integral_radialVolterraKernel hp.le]
      ring

lemma radialVolterraPotential_sub (p q : ℝ → ℝ) (hp : Continuous p) (hq : Continuous q)
    (r : ℝ) :
    radialVolterraPotential p r - radialVolterraPotential q r =
      4 * Real.pi * ∫ s in (0 : ℝ)..r, radialVolterraKernel r s * (p s ^ 2 - q s ^ 2) := by
  have hk : Continuous (radialVolterraKernel r) :=
    continuous_id.mul (continuous_const.sub (continuous_id.div_const r))
  unfold radialVolterraPotential
  rw [← mul_sub]
  congr 1
  have hi := intervalIntegral.integral_sub
    ((hk.mul (hp.pow 2)).intervalIntegrable (μ := (volume : Measure ℝ)) 0 r)
    ((hk.mul (hq.pow 2)).intervalIntegrable (μ := (volume : Measure ℝ)) 0 r)
  simp only [Pi.mul_apply, Pi.pow_apply] at hi
  rw [← hi]
  apply intervalIntegral.integral_congr
  intro s hs
  ring

lemma abs_radialVolterraPotential_sub_le (p q : ℝ → ℝ)
    (hp : Continuous p) (hq : Continuous q) {r B D : ℝ}
    (hr : 0 ≤ r) (_hB : 0 ≤ B) (hD : 0 ≤ D)
    (hb : ∀ s ∈ Icc 0 r, |p s| ≤ B ∧ |q s| ≤ B)
    (hd : ∀ s ∈ Icc 0 r, |p s - q s| ≤ D) :
    |radialVolterraPotential p r - radialVolterraPotential q r| ≤
      (4 * Real.pi / 3) * r ^ 2 * B * D := by
  rcases hr.eq_or_lt with he | hrp
  · subst r
    simp [radialVolterraPotential_zero]
  have hk : Continuous (radialVolterraKernel r) :=
    continuous_id.mul (continuous_const.sub (continuous_id.div_const r))
  have hdiff (s : ℝ) (hs : s ∈ Icc 0 r) : |p s ^ 2 - q s ^ 2| ≤ 2 * B * D := by
    have hsum : |p s + q s| ≤ 2 * B :=
      (abs_add_le _ _).trans (by linarith [(hb s hs).1, (hb s hs).2])
    calc
      _ = |p s - q s| * |p s + q s| := by rw [← abs_mul]; congr 1; ring
      _ ≤ D * (2 * B) := mul_le_mul (hd s hs) hsum (abs_nonneg _) hD
      _ = _ := by ring
  rw [radialVolterraPotential_sub p q hp hq, abs_mul, abs_of_pos (by positivity : 0 < 4 * Real.pi)]
  have hi := intervalIntegral.abs_integral_le_integral_abs (μ := (volume : Measure ℝ))
    (f := fun s => radialVolterraKernel r s * (p s ^ 2 - q s ^ 2)) hrp.le
  have hm := intervalIntegral.integral_mono_on (μ := (volume : Measure ℝ)) hrp.le
    ((hk.mul ((hp.pow 2).sub (hq.pow 2))).abs.intervalIntegrable 0 r)
    ((hk.mul continuous_const).intervalIntegrable 0 r) (fun s hs => by
      change |radialVolterraKernel r s * (p s ^ 2 - q s ^ 2)| ≤
        radialVolterraKernel r s * (2 * B * D)
      rw [abs_mul, abs_of_nonneg (radialVolterraKernel_nonneg hrp hs)]
      exact mul_le_mul_of_nonneg_left (hdiff s hs) (radialVolterraKernel_nonneg hrp hs))
  calc
    _ ≤ 4 * Real.pi * ∫ s in (0 : ℝ)..r, radialVolterraKernel r s * (2 * B * D) :=
      mul_le_mul_of_nonneg_left (hi.trans hm) (by positivity)
    _ = _ := by
      rw [intervalIntegral.integral_mul_const, integral_radialVolterraKernel hrp.le]
      ring

lemma radialVolterraPotential_lt (p q : ℝ → ℝ) (hp : Continuous p) (hq : Continuous q)
    {r : ℝ} (hr : 0 < r) (hqp : ∀ s ∈ Ioo 0 r, 0 < q s ∧ q s < p s) :
    radialVolterraPotential q r < radialVolterraPotential p r := by
  have hk : Continuous (radialVolterraKernel r) :=
    continuous_id.mul (continuous_const.sub (continuous_id.div_const r))
  have hi : 0 < ∫ s in (0 : ℝ)..r, radialVolterraKernel r s * (p s ^ 2 - q s ^ 2) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
      ((hk.mul ((hp.pow 2).sub (hq.pow 2))).intervalIntegrable 0 r)
    · intro s hs
      apply mul_pos (radialVolterraKernel_pos hr hs)
      change 0 < p s ^ 2 - q s ^ 2
      have ht := mul_pos (hqp s hs).1 (sub_pos.mpr (hqp s hs).2)
      nlinarith [sq_nonneg (p s - q s)]
    · exact hr
  have ht := mul_pos (by positivity : 0 < 4 * Real.pi) hi
  rw [← radialVolterraPotential_sub p q hp hq] at ht
  exact sub_pos.mp ht

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter Set
open scoped Topology Interval
namespace StrongCoupling.Pekar

lemma radialVolterraPotential_eq_accumulated (q : ℝ → ℝ) (hq : Continuous q) (r : ℝ) :
    radialVolterraPotential q r = 4 * Real.pi *
      ((∫ s in (0 : ℝ)..r, s * q s ^ 2) -
        (∫ s in (0 : ℝ)..r, s ^ 2 * q s ^ 2) / r) := by
  unfold radialVolterraPotential
  apply congrArg (fun z : ℝ => 4 * Real.pi * z)
  have hF : IntervalIntegrable (fun s : ℝ => s * q s ^ 2) volume 0 r :=
    (continuous_id.mul (hq.pow 2)).intervalIntegrable 0 r
  have hG : IntervalIntegrable (fun s : ℝ => s ^ 2 * q s ^ 2 / r) volume 0 r :=
    (((continuous_id.pow 2).mul (hq.pow 2)).div_const r).intervalIntegrable 0 r
  rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_sub hF hG]
  apply intervalIntegral.integral_congr
  intro s hs
  unfold radialVolterraKernel
  ring

lemma radialVolterraPotential_hasDerivAt (q : ℝ → ℝ) (hq : Continuous q)
    {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (radialVolterraPotential q)
      (4 * Real.pi * (∫ s in (0 : ℝ)..r, s ^ 2 * q s ^ 2) / r ^ 2) r := by
  have hd := (newton_radial_combination_hasDerivAt (fun s => q s ^ 2) (hq.pow 2) 0 r hr).neg
  have he : (fun t : ℝ => -((∫ s in (0 : ℝ)..t, s ^ 2 * q s ^ 2) / t + 0 -
      ∫ s in (0 : ℝ)..t, s * q s ^ 2)) =
      fun t => (∫ s in (0 : ℝ)..t, s * q s ^ 2) -
        (∫ s in (0 : ℝ)..t, s ^ 2 * q s ^ 2) / t := by
    funext t
    ring
  change HasDerivAt (fun t : ℝ => -((∫ s in (0 : ℝ)..t, s ^ 2 * q s ^ 2) / t + 0 -
    ∫ s in (0 : ℝ)..t, s * q s ^ 2)) _ r at hd
  rw [he] at hd
  have hd' := hd.const_mul (4 * Real.pi)
  have hf : (fun t : ℝ => 4 * Real.pi *
      ((∫ s in (0 : ℝ)..t, s * q s ^ 2) -
        (∫ s in (0 : ℝ)..t, s ^ 2 * q s ^ 2) / t)) = radialVolterraPotential q := by
    funext t
    exact (radialVolterraPotential_eq_accumulated q hq t).symm
  change HasDerivAt (fun t : ℝ => 4 * Real.pi *
    ((∫ s in (0 : ℝ)..t, s * q s ^ 2) -
      (∫ s in (0 : ℝ)..t, s ^ 2 * q s ^ 2) / t)) _ r at hd'
  rw [hf] at hd'
  convert hd' using 1
  ring

lemma radialVolterraPotential_continuousOn (q : ℝ → ℝ) (hq : Continuous q) :
    ContinuousOn (radialVolterraPotential q) (Ici 0) := by
  intro r hr
  by_cases hr0 : r = 0
  · subst r
    obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
      hq.continuousOn
    let B : ℝ := max C 0
    have hB : 0 ≤ B := le_max_right _ _
    have hb : ∀ s ∈ Icc (0 : ℝ) 1, |q s| ≤ B := by
      intro s hs
      have hCs : |q s| ≤ C := by simpa only [Real.norm_eq_abs] using hC s hs
      exact hCs.trans (le_max_left C 0)
    have ht : Tendsto (fun r : ℝ => (2 * Real.pi / 3) * r ^ 2 * B ^ 2)
        (𝓝[Ici 0] 0) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ => (2 * Real.pi / 3) * r ^ 2 * B ^ 2) := by fun_prop
      have ht' : Tendsto (fun r : ℝ => (2 * Real.pi / 3) * r ^ 2 * B ^ 2)
          (𝓝[Ici 0] 0) (𝓝 ((2 * Real.pi / 3) * (0 : ℝ) ^ 2 * B ^ 2)) :=
        hc.continuousAt.continuousWithinAt
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul] using ht' 
    have hlim : Tendsto (radialVolterraPotential q) (𝓝[Ici 0] 0) (𝓝 0) := by
      apply squeeze_zero' ?_ ?_ ht
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact radialVolterraPotential_nonneg q ht
      · filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with t ht ht1
        exact radialVolterraPotential_le q hq ht hB (fun s hs => hb s ⟨hs.1, hs.2.trans ht1.le⟩)
    simpa only [ContinuousWithinAt, radialVolterraPotential_zero] using hlim
  · exact (radialVolterraPotential_hasDerivAt q hq hr0).continuousAt.continuousWithinAt

end StrongCoupling.Pekar

end

section

open MeasureTheory Set
namespace StrongCoupling.Pekar

def radialVolterraNonlinearity (q : ℝ → ℝ) (r : ℝ) : ℝ :=
  (radialVolterraPotential q r - 1) * q r

lemma radialVolterraNonlinearity_continuousOn (q : ℝ → ℝ) (hq : Continuous q) :
    ContinuousOn (radialVolterraNonlinearity q) (Ici 0) :=
  ((radialVolterraPotential_continuousOn q hq).sub continuousOn_const).mul hq.continuousOn

lemma abs_radialVolterraNonlinearity_sub_le (p q : ℝ → ℝ)
    (hp : Continuous p) (hq : Continuous q) {R B D : ℝ}
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hb : ∀ s ∈ Icc 0 R, |p s| ≤ B ∧ |q s| ≤ B)
    (hd : ∀ s ∈ Icc 0 R, |p s - q s| ≤ D)
    {r : ℝ} (hr : r ∈ Icc 0 R) :
    |radialVolterraNonlinearity p r - radialVolterraNonlinearity q r| ≤
      (1 + 2 * Real.pi * R ^ 2 * B ^ 2) * D := by
  have hs : r ^ 2 ≤ R ^ 2 := (sq_le_sq₀ hr.1 hR).mpr hr.2
  have hsub : Icc (0 : ℝ) r ⊆ Icc 0 R := fun s h => ⟨h.1, h.2.trans hr.2⟩
  have hWq : radialVolterraPotential q r ≤ (2 * Real.pi / 3) * R ^ 2 * B ^ 2 := by
    calc
      _ ≤ (2 * Real.pi / 3) * r ^ 2 * B ^ 2 :=
        radialVolterraPotential_le q hq hr.1 hB (fun s h => (hb s (hsub h)).2)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs (by positivity)) (sq_nonneg B)
  have hWd : |radialVolterraPotential p r - radialVolterraPotential q r| ≤
      (4 * Real.pi / 3) * R ^ 2 * B * D := by
    calc
      _ ≤ (4 * Real.pi / 3) * r ^ 2 * B * D :=
        abs_radialVolterraPotential_sub_le p q hp hq hr.1 hB hD
          (fun s h => hb s (hsub h)) (fun s h => hd s (hsub h))
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hs (by positivity)) hB) hD
  have hW1 : |radialVolterraPotential q r - 1| ≤
      (2 * Real.pi / 3) * R ^ 2 * B ^ 2 + 1 := by
    have hW0 := radialVolterraPotential_nonneg q hr.1
    have hC : 0 ≤ (2 * Real.pi / 3) * R ^ 2 * B ^ 2 := by positivity
    apply abs_le.mpr
    constructor <;> linarith
  have he : radialVolterraNonlinearity p r - radialVolterraNonlinearity q r =
      (radialVolterraPotential p r - radialVolterraPotential q r) * p r +
        (radialVolterraPotential q r - 1) * (p r - q r) := by
    unfold radialVolterraNonlinearity
    ring
  rw [he]
  calc
    _ ≤ |(radialVolterraPotential p r - radialVolterraPotential q r) * p r| +
        |(radialVolterraPotential q r - 1) * (p r - q r)| := abs_add_le _ _
    _ ≤ ((4 * Real.pi / 3) * R ^ 2 * B * D) * B +
        ((2 * Real.pi / 3) * R ^ 2 * B ^ 2 + 1) * D := by
      rw [abs_mul, abs_mul]
      exact add_le_add
        (mul_le_mul hWd (hb r hr).1 (abs_nonneg _) (by positivity))
        (mul_le_mul hW1 (hd r hr) (abs_nonneg _) (by positivity))
    _ = _ := by ring

end StrongCoupling.Pekar

end

section

open MeasureTheory Set
open scoped Interval
namespace StrongCoupling.Pekar

def radialVolterraIntegral (q : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..r, radialVolterraKernel r s * radialVolterraNonlinearity q s

private lemma volterra_integrand_intervalIntegrable (q : ℝ → ℝ) (hq : Continuous q)
    {r : ℝ} (hr : 0 ≤ r) :
    IntervalIntegrable
      (fun s : ℝ => radialVolterraKernel r s * radialVolterraNonlinearity q s) volume 0 r := by
  have hk : Continuous (radialVolterraKernel r) :=
    continuous_id.mul (continuous_const.sub (continuous_id.div_const r))
  apply ContinuousOn.intervalIntegrable_of_Icc hr
  exact hk.continuousOn.mul ((radialVolterraNonlinearity_continuousOn q hq).mono
    (fun s hs => hs.1))

lemma abs_radialVolterraIntegral_sub_le (p q : ℝ → ℝ)
    (hp : Continuous p) (hq : Continuous q) {R B D : ℝ}
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hb : ∀ s ∈ Icc 0 R, |p s| ≤ B ∧ |q s| ≤ B)
    (hd : ∀ s ∈ Icc 0 R, |p s - q s| ≤ D)
    {r : ℝ} (hr : r ∈ Icc 0 R) :
    |radialVolterraIntegral p r - radialVolterraIntegral q r| ≤
      (R ^ 2 / 6 * (1 + 2 * Real.pi * R ^ 2 * B ^ 2)) * D := by
  by_cases hr0 : r = 0
  · subst r
    simp only [radialVolterraIntegral, intervalIntegral.integral_same, sub_self, abs_zero]
    positivity
  have hrp : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr0)
  let L : ℝ := 1 + 2 * Real.pi * R ^ 2 * B ^ 2
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hNp := volterra_integrand_intervalIntegrable p hp hr.1
  have hNq := volterra_integrand_intervalIntegrable q hq hr.1
  have he : radialVolterraIntegral p r - radialVolterraIntegral q r =
      ∫ s in (0 : ℝ)..r, radialVolterraKernel r s *
        (radialVolterraNonlinearity p s - radialVolterraNonlinearity q s) := by
    unfold radialVolterraIntegral
    rw [← intervalIntegral.integral_sub hNp hNq]
    apply intervalIntegral.integral_congr
    intro s hs
    ring
  have hN : IntervalIntegrable (fun s : ℝ => radialVolterraKernel r s *
      (radialVolterraNonlinearity p s - radialVolterraNonlinearity q s)) volume 0 r := by
    have hh := hNp.sub hNq
    convert hh using 1
    funext s
    ring
  have hk : Continuous (radialVolterraKernel r) :=
    continuous_id.mul (continuous_const.sub (continuous_id.div_const r))
  have hu : IntervalIntegrable (fun s : ℝ => radialVolterraKernel r s * (L * D)) volume 0 r :=
    (hk.mul continuous_const).intervalIntegrable 0 r
  have hm : (∫ s in (0 : ℝ)..r, |radialVolterraKernel r s *
      (radialVolterraNonlinearity p s - radialVolterraNonlinearity q s)|) ≤
      ∫ s in (0 : ℝ)..r, radialVolterraKernel r s * (L * D) := by
    apply intervalIntegral.integral_mono_on hr.1 hN.abs hu
    intro s hs
    rw [abs_mul, abs_of_nonneg (radialVolterraKernel_nonneg hrp hs)]
    apply mul_le_mul_of_nonneg_left _ (radialVolterraKernel_nonneg hrp hs)
    exact abs_radialVolterraNonlinearity_sub_le p q hp hq hR hB hD hb hd
      ⟨hs.1, hs.2.trans hr.2⟩
  rw [he]
  calc
    _ ≤ ∫ s in (0 : ℝ)..r, radialVolterraKernel r s * (L * D) :=
      (intervalIntegral.abs_integral_le_integral_abs (μ := (volume : Measure ℝ)) hr.1).trans hm
    _ = r ^ 2 / 6 * (L * D) := by
      rw [intervalIntegral.integral_mul_const, integral_radialVolterraKernel hr.1]
    _ ≤ R ^ 2 / 6 * (L * D) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right ((sq_le_sq₀ hr.1 hR).mpr hr.2) (by norm_num))
        (mul_nonneg hL hD)
    _ = _ := by dsimp only [L]; ring

/-- Equal initial values and the exact Volterra equation force equality on
any bounded interval satisfying the explicitly proved contraction bound. -/
theorem radialVolterra_eqOn_of_contraction (p q : ℝ → ℝ)
    (hp : Continuous p) (hq : Continuous q) {R B : ℝ}
    (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hb : ∀ s ∈ Icc 0 R, |p s| ≤ B ∧ |q s| ≤ B)
    (hc : R ^ 2 / 6 * (1 + 2 * Real.pi * R ^ 2 * B ^ 2) < 1)
    (hzero : p 0 = q 0)
    (hpe : ∀ r ∈ Icc 0 R, p r = p 0 + radialVolterraIntegral p r)
    (hqe : ∀ r ∈ Icc 0 R, q r = q 0 + radialVolterraIntegral q r) :
    EqOn p q (Icc 0 R) := by
  obtain ⟨t, ht, hmax⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) R)).exists_isMaxOn
    ⟨0, by simp [hR]⟩ (hp.sub hq).abs.continuousOn
  let D : ℝ := |p t - q t|
  have hD : 0 ≤ D := abs_nonneg _
  have hd : ∀ s ∈ Icc 0 R, |p s - q s| ≤ D := fun s hs => hmax hs
  have hi := abs_radialVolterraIntegral_sub_le p q hp hq hR hB hD hb hd ht
  have he : p t - q t = radialVolterraIntegral p t - radialVolterraIntegral q t := by
    rw [hpe t ht, hqe t ht, hzero]
    ring
  have hDb : D ≤ (R ^ 2 / 6 * (1 + 2 * Real.pi * R ^ 2 * B ^ 2)) * D := by
    calc
      D = |radialVolterraIntegral p t - radialVolterraIntegral q t| := congrArg abs he
      _ ≤ _ := hi
  have hDz : D = 0 := by nlinarith
  intro s hs
  have hh : |p s - q s| = 0 := le_antisymm ((hd s hs).trans_eq hDz) (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp hh)

end StrongCoupling.Pekar

end

section

open MeasureTheory Set
open scoped ContDiff Interval
namespace StrongCoupling.Pekar

private lemma nonlinearity_moment_intervalIntegrable (q : ℝ → ℝ) (hq : Continuous q)
    (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    IntervalIntegrable (fun s : ℝ => s ^ k * radialVolterraNonlinearity q s) volume 0 r := by
  apply ContinuousOn.intervalIntegrable_of_Icc hr
  exact (continuous_id.pow k).continuousOn.mul
    ((radialVolterraNonlinearity_continuousOn q hq).mono (fun s hs => hs.1))

lemma radialVolterraIntegral_eq_accumulated (q : ℝ → ℝ) (hq : Continuous q)
    {r : ℝ} (hr : 0 ≤ r) :
    radialVolterraIntegral q r =
      (∫ s in (0 : ℝ)..r, s * radialVolterraNonlinearity q s) -
        (∫ s in (0 : ℝ)..r, s ^ 2 * radialVolterraNonlinearity q s) / r := by
  have hF : IntervalIntegrable (fun s : ℝ => s * radialVolterraNonlinearity q s) volume 0 r := by
    simpa only [pow_one] using nonlinearity_moment_intervalIntegrable q hq 1 hr
  have hG : IntervalIntegrable (fun s : ℝ => s ^ 2 * radialVolterraNonlinearity q s / r) volume 0 r :=
    (nonlinearity_moment_intervalIntegrable q hq 2 hr).div_const r
  unfold radialVolterraIntegral
  rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_sub hF hG]
  apply intervalIntegral.integral_congr
  intro s hs
  unfold radialVolterraKernel
  ring

/-- The Volterra equation follows from its regular radial flux
ODE, by applying ordinary FTC to r²q' and rq'+q. -/
theorem radialVolterra_integral_equation_of_flux (q : ℝ → ℝ)
    (hq : ContDiff ℝ ∞ q)
    (hflux : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv q t)
      (r ^ 2 * radialVolterraNonlinearity q r) r)
    {r : ℝ} (hr : 0 ≤ r) :
    q r = q 0 + radialVolterraIntegral q r := by
  by_cases hr0 : r = 0
  · subst r
    simp [radialVolterraIntegral]
  have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
  have hq' : ContDiff ℝ ∞ (deriv q) := (contDiff_infty_iff_deriv.mp hq).2
  have hdq (s : ℝ) : HasDerivAt q (deriv q s) s :=
    ((hq.differentiable (by simp)) s).hasDerivAt
  have hdq' (s : ℝ) : HasDerivAt (deriv q) (deriv (deriv q) s) s :=
    ((hq'.differentiable (by simp)) s).hasDerivAt
  have hFcont : Continuous (fun t : ℝ => t ^ 2 * deriv q t) :=
    (continuous_id.pow 2).mul hq'.continuous
  have hA := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hFcont.continuousOn
    (fun s hs => hflux s hs.1) (nonlinearity_moment_intervalIntegrable q hq.continuous 2 hr)
  have hGcont : Continuous (fun t : ℝ => t * deriv q t + q t) :=
    (continuous_id.mul hq'.continuous).add hq.continuous
  have hGderiv (s : ℝ) (hs : 0 < s) :
      HasDerivAt (fun t : ℝ => t * deriv q t + q t)
        (s * radialVolterraNonlinearity q s) s := by
    have hdF := ((hasDerivAt_id s).pow 2).mul (hdq' s)
    simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, mul_one] at hdF
    have he := hdF.unique (hflux s hs)
    have hcoef : s * deriv (deriv q) s + 2 * deriv q s =
        s * radialVolterraNonlinearity q s := by
      apply mul_left_cancel₀ hs.ne'
      calc
        s * (s * deriv (deriv q) s + 2 * deriv q s) =
            2 * s * deriv q s + s ^ 2 * deriv (deriv q) s := by ring
        _ = s ^ 2 * radialVolterraNonlinearity q s := by
          simpa only [Nat.reduceSub, pow_one] using he
        _ = s * (s * radialVolterraNonlinearity q s) := by ring
    have hdG := (((hasDerivAt_id s).mul (hdq' s)).add (hdq s))
    convert hdG using 1 <;> try rfl
    simp only [id_eq, one_mul]
    rw [← hcoef]
    ring
  have hB := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hGcont.continuousOn
    (fun s hs => hGderiv s hs.1)
    (show IntervalIntegrable (fun s : ℝ => s * radialVolterraNonlinearity q s) volume 0 r from
      by simpa only [pow_one] using nonlinearity_moment_intervalIntegrable q hq.continuous 1 hr)
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, zero_add, sub_zero] at hA hB
  rw [radialVolterraIntegral_eq_accumulated q hq.continuous hr, hA, hB]
  field_simp [hrp.ne']
  ring

end StrongCoupling.Pekar

end
