module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Classical.Uniqueness.VolterraKernel

/-!
# Initial-value uniqueness by contraction and continuation
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Set Filter
open scoped ContDiff Topology
namespace StrongCoupling.Pekar

theorem radialVolterra_initial_unique (p q : ℝ → ℝ)
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hpf : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv p t)
      (r ^ 2 * radialVolterraNonlinearity p r) r)
    (hqf : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv q t)
      (r ^ 2 * radialVolterraNonlinearity q r) r)
    (hzero : p 0 = q 0) :
    ∃ R : ℝ, 0 < R ∧ EqOn p q (Icc 0 R) := by
  obtain ⟨Bp, hBp⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    hp.continuous.continuousOn
  obtain ⟨Bq, hBq⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    hq.continuous.continuousOn
  let B : ℝ := max 0 (max Bp Bq)
  have hB : 0 ≤ B := le_max_left _ _
  have hb : ∀ s ∈ Icc (0 : ℝ) 1, |p s| ≤ B ∧ |q s| ≤ B := by
    intro s hs
    constructor
    · have h := hBp s hs
      rw [Real.norm_eq_abs] at h
      exact h.trans ((le_max_left Bp Bq).trans (le_max_right 0 (max Bp Bq)))
    · have h := hBq s hs
      rw [Real.norm_eq_abs] at h
      exact h.trans ((le_max_right Bp Bq).trans (le_max_right 0 (max Bp Bq)))
  let c : ℝ → ℝ := fun R => R ^ 2 / 6 * (1 + 2 * Real.pi * R ^ 2 * B ^ 2)
  have hc : Continuous c := by dsimp only [c]; fun_prop
  have hc0 : c 0 < 1 := by simp [c]
  have hn : ∀ᶠ R : ℝ in 𝓝 0, c R < 1 := hc.continuousAt.eventually (Iio_mem_nhds hc0)
  obtain ⟨ε, hε, hεc⟩ := Metric.eventually_nhds_iff.mp hn
  let R : ℝ := min (ε / 2) 1
  have hR : 0 < R := lt_min (half_pos hε) (by norm_num)
  have hR1 : R ≤ 1 := min_le_right _ _
  have hRε : dist R 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hR]
    exact (min_le_left (ε / 2) 1).trans_lt (half_lt_self hε)
  refine ⟨R, hR, ?_⟩
  apply radialVolterra_eqOn_of_contraction p q hp.continuous hq.continuous hR.le hB
    (fun s hs => hb s ⟨hs.1, hs.2.trans hR1⟩) (hεc hRε) hzero
  · intro r hr
    exact radialVolterra_integral_equation_of_flux p hp hpf hr.1
  · intro r hr
    exact radialVolterra_integral_equation_of_flux q hq hqf hr.1

end StrongCoupling.Pekar

end

section

open MeasureTheory Set
open scoped Interval
namespace StrongCoupling.Pekar

lemma radialVolterraPotential_congr_prefix (p q : ℝ → ℝ) {a r : ℝ}
    (_ha : 0 ≤ a) (hr : r ∈ Icc 0 a) (he : EqOn p q (Icc 0 a)) :
    radialVolterraPotential p r = radialVolterraPotential q r := by
  unfold radialVolterraPotential
  apply congrArg (fun z : ℝ => 4 * Real.pi * z)
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hr.1] at hs
  change radialVolterraKernel r s * p s ^ 2 = radialVolterraKernel r s * q s ^ 2
  rw [he ⟨hs.1, hs.2.trans hr.2⟩]

lemma radialVolterraNonlinearity_congr_prefix (p q : ℝ → ℝ) {a r : ℝ}
    (ha : 0 ≤ a) (hr : r ∈ Icc 0 a) (he : EqOn p q (Icc 0 a)) :
    radialVolterraNonlinearity p r = radialVolterraNonlinearity q r := by
  unfold radialVolterraNonlinearity
  rw [radialVolterraPotential_congr_prefix p q ha hr he, he hr]

lemma abs_radialVolterraIntegral_sub_le_of_prefix (p q : ℝ → ℝ)
    (hp : Continuous p) (hq : Continuous q) {R a r B D : ℝ}
    (hR : 0 ≤ R) (ha : 0 ≤ a) (har : a ≤ r) (hrR : r ≤ R)
    (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hb : ∀ s ∈ Icc 0 R, |p s| ≤ B ∧ |q s| ≤ B)
    (hd : ∀ s ∈ Icc 0 R, |p s - q s| ≤ D)
    (he : EqOn p q (Icc 0 a)) :
    |radialVolterraIntegral p r - radialVolterraIntegral q r| ≤
      R * (1 + 2 * Real.pi * R ^ 2 * B ^ 2) * D * (r - a) := by
  have hr0 := ha.trans har
  by_cases hrz : r = 0
  · subst r
    have haz : a = 0 := le_antisymm har ha
    subst a
    simp [radialVolterraIntegral]
  have hrp : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrz)
  let L : ℝ := 1 + 2 * Real.pi * R ^ 2 * B ^ 2
  let F : ℝ → ℝ := fun s => radialVolterraKernel r s *
    (radialVolterraNonlinearity p s - radialVolterraNonlinearity q s)
  have hk : Continuous (radialVolterraKernel r) :=
    continuous_id.mul (continuous_const.sub (continuous_id.div_const r))
  have hNc : ContinuousOn
      (fun s => radialVolterraNonlinearity p s - radialVolterraNonlinearity q s) (Ici 0) :=
    (radialVolterraNonlinearity_continuousOn p hp).sub
      (radialVolterraNonlinearity_continuousOn q hq)
  have hFi (l u : ℝ) (hl : 0 ≤ l) (hlu : l ≤ u) : IntervalIntegrable F volume l u := by
    apply ContinuousOn.intervalIntegrable_of_Icc hlu
    exact hk.continuousOn.mul (hNc.mono (fun s hs => hl.trans hs.1))
  have hPi : IntervalIntegrable
      (fun s : ℝ => radialVolterraKernel r s * radialVolterraNonlinearity p s) volume 0 r := by
    apply ContinuousOn.intervalIntegrable_of_Icc hr0
    exact hk.continuousOn.mul ((radialVolterraNonlinearity_continuousOn p hp).mono
      (fun s hs => hs.1))
  have hQi : IntervalIntegrable
      (fun s : ℝ => radialVolterraKernel r s * radialVolterraNonlinearity q s) volume 0 r := by
    apply ContinuousOn.intervalIntegrable_of_Icc hr0
    exact hk.continuousOn.mul ((radialVolterraNonlinearity_continuousOn q hq).mono
      (fun s hs => hs.1))
  have hdiff : radialVolterraIntegral p r - radialVolterraIntegral q r = ∫ s in (0 : ℝ)..r, F s := by
    unfold radialVolterraIntegral
    rw [← intervalIntegral.integral_sub hPi hQi]
    apply intervalIntegral.integral_congr
    intro s hs
    dsimp only [F]
    ring
  have hzero : (∫ s in (0 : ℝ)..a, F s) = 0 := by
    calc
      _ = ∫ s in (0 : ℝ)..a, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le ha] at hs
        dsimp only [F]
        rw [radialVolterraNonlinearity_congr_prefix p q ha hs he, sub_self, mul_zero]
      _ = 0 := by simp
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hFi 0 a le_rfl ha) (hFi a r ha har)
  rw [hzero, zero_add] at hsplit
  have hnorm : ‖∫ s in a..r, F s‖ ≤ R * L * D * |r - a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    rw [uIoc_of_le har] at hs
    have hs0 : 0 ≤ s := ha.trans hs.1.le
    have hsk := radialVolterraKernel_nonneg hrp ⟨hs0, hs.2⟩
    have hkR : radialVolterraKernel r s ≤ R := by
      calc
        _ ≤ s := by
          unfold radialVolterraKernel
          calc
            s * (1 - s / r) ≤ s * 1 := mul_le_mul_of_nonneg_left
              (sub_le_self 1 (div_nonneg hs0 hr0)) hs0
            _ = s := mul_one _
        _ ≤ R := hs.2.trans hrR
    have hN := abs_radialVolterraNonlinearity_sub_le p q hp hq hR hB hD hb hd
      (show s ∈ Icc 0 R from ⟨hs0, hs.2.trans hrR⟩)
    change |radialVolterraKernel r s *
      (radialVolterraNonlinearity p s - radialVolterraNonlinearity q s)| ≤ R * L * D
    rw [abs_mul, abs_of_nonneg hsk]
    calc
      _ ≤ R * (L * D) := mul_le_mul hkR hN (abs_nonneg _) hR
      _ = _ := by ring
  rw [hdiff, ← hsplit, ← Real.norm_eq_abs]
  simpa only [abs_of_nonneg (sub_nonneg.mpr har), L] using hnorm

end StrongCoupling.Pekar

end

section

open Set
namespace StrongCoupling.Pekar

/-- Equality on an old prefix extends across a short enough additional cell.
All bounds refer to the same finite interval, not to an assumed ODE theorem. -/
theorem radialVolterra_eqOn_step (p q : ℝ → ℝ) (hp : Continuous p) (hq : Continuous q)
    {R a B : ℝ} (hR : 0 ≤ R) (ha : 0 ≤ a) (_haR : a ≤ R) (hB : 0 ≤ B)
    (hb : ∀ s ∈ Icc 0 R, |p s| ≤ B ∧ |q s| ≤ B)
    (hc : R * (R - a) * (1 + 2 * Real.pi * R ^ 2 * B ^ 2) < 1)
    (hpast : EqOn p q (Icc 0 a))
    (hpe : ∀ r ∈ Icc 0 R, p r = p 0 + radialVolterraIntegral p r)
    (hqe : ∀ r ∈ Icc 0 R, q r = q 0 + radialVolterraIntegral q r) :
    EqOn p q (Icc 0 R) := by
  obtain ⟨t, ht, hmax⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) R)).exists_isMaxOn
    ⟨0, by simp [hR]⟩ (hp.sub hq).abs.continuousOn
  let D : ℝ := |p t - q t|
  have hD : 0 ≤ D := abs_nonneg _
  have hd : ∀ s ∈ Icc 0 R, |p s - q s| ≤ D := fun s hs => hmax hs
  have hzero : p 0 = q 0 := hpast ⟨le_rfl, ha⟩
  have hDz : D = 0 := by
    by_cases hta : t ≤ a
    · have he := hpast ⟨ht.1, hta⟩
      simp only [D, he, sub_self, abs_zero]
    · have hat : a ≤ t := (lt_of_not_ge hta).le
      have hi := abs_radialVolterraIntegral_sub_le_of_prefix p q hp hq hR ha hat ht.2
        hB hD hb hd hpast
      have he : p t - q t = radialVolterraIntegral p t - radialVolterraIntegral q t := by
        rw [hpe t ht, hqe t ht, hzero]
        ring
      have hcoef : 0 ≤ R * (1 + 2 * Real.pi * R ^ 2 * B ^ 2) * D := by positivity
      have hDb : D ≤ (R * (R - a) * (1 + 2 * Real.pi * R ^ 2 * B ^ 2)) * D := by
        calc
          D = |radialVolterraIntegral p t - radialVolterraIntegral q t| := congrArg abs he
          _ ≤ R * (1 + 2 * Real.pi * R ^ 2 * B ^ 2) * D * (t - a) := hi
          _ ≤ R * (1 + 2 * Real.pi * R ^ 2 * B ^ 2) * D * (R - a) :=
            mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hcoef
          _ = _ := by ring
      nlinarith
  intro s hs
  have hh : |p s - q s| = 0 := le_antisymm ((hd s hs).trans_eq hDz) (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp hh)

end StrongCoupling.Pekar

end

section

open Set
open scoped ContDiff
namespace StrongCoupling.Pekar

lemma radialVolterra_eqOn_finite_interval (p q : ℝ → ℝ)
    (hp : Continuous p) (hq : Continuous q) {R B : ℝ} (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hb : ∀ s ∈ Icc 0 R, |p s| ≤ B ∧ |q s| ≤ B)
    (hzero : p 0 = q 0)
    (hpe : ∀ r ∈ Icc 0 R, p r = p 0 + radialVolterraIntegral p r)
    (hqe : ∀ r ∈ Icc 0 R, q r = q 0 + radialVolterraIntegral q r) :
    EqOn p q (Icc 0 R) := by
  by_cases hR0 : R = 0
  · subst R
    intro r hr
    have hr0 : r = 0 := le_antisymm hr.2 hr.1
    simpa only [hr0] using hzero
  have hRp : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
  let L : ℝ := 1 + 2 * Real.pi * R ^ 2 * B ^ 2
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (R ^ 2 * L)
  have hNp : (0 : ℝ) < N := lt_of_le_of_lt (mul_nonneg (sq_nonneg R) hL) hN
  have hN0 : 0 < N := by exact_mod_cast hNp
  have hNne : (N : ℝ) ≠ 0 := hNp.ne'
  let h : ℝ := R / N
  have hh : 0 < h := div_pos hRp hNp
  have hsmall : R * h * L < 1 := by
    have hs : (R ^ 2 * L) / N < 1 := (div_lt_one hNp).mpr hN
    convert hs using 1
    dsimp only [h]
    ring
  let x : ℕ → ℝ := fun k => (k : ℝ) * h
  have hxN : x N = R := by
    dsimp only [x, h]
    field_simp [hNne]
  have hxn (k : ℕ) : 0 ≤ x k := mul_nonneg (Nat.cast_nonneg _) hh.le
  have hxstep (k : ℕ) : x k ≤ x (k + 1) := by
    apply mul_le_mul_of_nonneg_right _ hh.le
    exact_mod_cast Nat.le_succ k
  have hi : ∀ k : ℕ, k ≤ N → EqOn p q (Icc 0 (x k)) := by
    intro k
    induction k with
    | zero =>
        intro hk r hr
        have hr0 : r = 0 := by
          simp only [x, Nat.cast_zero, zero_mul] at hr
          exact le_antisymm hr.2 hr.1
        simpa only [hr0] using hzero
    | succ k ih =>
        intro hk
        have hkN : k ≤ N := (Nat.le_succ k).trans hk
        have hTR : x (k + 1) ≤ R := by
          rw [← hxN]
          apply mul_le_mul_of_nonneg_right _ hh.le
          exact_mod_cast hk
        have hdiff : x (k + 1) - x k = h := by
          dsimp only [x]
          push_cast
          ring
        have hsq : x (k + 1) ^ 2 ≤ R ^ 2 :=
          (sq_le_sq₀ (hxn _) hR).mpr hTR
        have hLT : 1 + 2 * Real.pi * x (k + 1) ^ 2 * B ^ 2 ≤ L := by
          have hm : 2 * Real.pi * x (k + 1) ^ 2 * B ^ 2 ≤
              2 * Real.pi * R ^ 2 * B ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsq (by positivity)) (sq_nonneg B)
          dsimp only [L]
          linarith
        have hcell : x (k + 1) * (x (k + 1) - x k) *
            (1 + 2 * Real.pi * x (k + 1) ^ 2 * B ^ 2) < 1 := by
          rw [hdiff]
          apply lt_of_le_of_lt _ hsmall
          exact mul_le_mul (mul_le_mul_of_nonneg_right hTR hh.le) hLT
            (by positivity) (mul_nonneg hR hh.le)
        apply radialVolterra_eqOn_step p q hp hq (hxn _) (hxn _) (hxstep k) hB
          (fun s hs => hb s ⟨hs.1, hs.2.trans hTR⟩) hcell (ih hkN)
        · intro r hr
          exact hpe r ⟨hr.1, hr.2.trans hTR⟩
        · intro r hr
          exact hqe r ⟨hr.1, hr.2.trans hTR⟩
  simpa only [hxN] using hi N le_rfl

/-- Equal initial values determine every already existing smooth solution
of the literal Volterra flux equation on the positive half-line. -/
theorem radialVolterra_flux_unique (p q : ℝ → ℝ)
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hpf : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv p t)
      (r ^ 2 * radialVolterraNonlinearity p r) r)
    (hqf : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv q t)
      (r ^ 2 * radialVolterraNonlinearity q r) r)
    (hzero : p 0 = q 0) : EqOn p q (Ici 0) := by
  intro r hr
  obtain ⟨Bp, hBp⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) r)).exists_bound_of_continuousOn
    hp.continuous.continuousOn
  obtain ⟨Bq, hBq⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) r)).exists_bound_of_continuousOn
    hq.continuous.continuousOn
  let B : ℝ := max 0 (max Bp Bq)
  have hB : 0 ≤ B := le_max_left _ _
  have hb : ∀ s ∈ Icc 0 r, |p s| ≤ B ∧ |q s| ≤ B := by
    intro s hs
    constructor
    · have h := hBp s hs
      rw [Real.norm_eq_abs] at h
      exact h.trans ((le_max_left Bp Bq).trans (le_max_right 0 (max Bp Bq)))
    · have h := hBq s hs
      rw [Real.norm_eq_abs] at h
      exact h.trans ((le_max_right Bp Bq).trans (le_max_right 0 (max Bp Bq)))
  apply radialVolterra_eqOn_finite_interval p q hp.continuous hq.continuous hr hB hb hzero
    (fun s hs => radialVolterra_integral_equation_of_flux p hp hpf hs.1)
    (fun s hs => radialVolterra_integral_equation_of_flux q hq hqf hs.1)
  exact ⟨hr, le_rfl⟩

end StrongCoupling.Pekar

end
