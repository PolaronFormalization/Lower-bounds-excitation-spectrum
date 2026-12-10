module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Regularity
public import StrongCoupling.Classical.Hessian.Radial.Local

/-!
# Continuation of the zero solution to all radii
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

lemma radialHomogeneousVolterraTerm_eq_zero_of_prefix (Q v : ℝ → ℝ)
    {a r : ℝ} (hr : r ∈ Icc 0 a) (hv : EqOn v (fun _ => 0) (Icc 0 a)) :
    radialHomogeneousVolterraTerm Q v r = 0 := by
  have hi : (∫ s in (0 : ℝ)..r, radialVolterraKernel r s * Q s * v s) = 0 := by
    calc
      _ = ∫ s in (0 : ℝ)..r, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le hr.1] at hs
        change radialVolterraKernel r s * Q s * v s = 0
        rw [hv ⟨hs.1, hs.2.trans hr.2⟩, mul_zero]
      _ = 0 := by simp
  simp only [radialHomogeneousVolterraTerm, hi, mul_zero]

private lemma homogeneous_prefix_integral_bound (Q V v : ℝ → ℝ)
    (hQ : Continuous Q) (hV : Continuous V) (hv : Continuous v)
    {R a r B C D : ℝ} (hR : 0 ≤ R) (ha : 0 ≤ a) (har : a ≤ r) (hrR : r ≤ R)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hQb : ∀ s ∈ Icc 0 R, |Q s| ≤ B)
    (hVb : ∀ s ∈ Icc 0 R, |V s| ≤ C)
    (hvb : ∀ s ∈ Icc 0 R, |v s| ≤ D)
    (hpast : EqOn v (fun _ => 0) (Icc 0 a)) :
    |∫ s in (0 : ℝ)..r, radialVolterraKernel r s *
      ((1 - V s) * v s + radialHomogeneousVolterraTerm Q v s)| ≤
      R * (1 + C + (4 * Real.pi / 3) * R ^ 2 * B ^ 2) * D * (r - a) := by
  have hr0 := ha.trans har
  by_cases hrz : r = 0
  · subst r
    have haz : a = 0 := le_antisymm har ha
    subst a
    simp
  have hrp : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hrz)
  let L : ℝ := 1 + C + (4 * Real.pi / 3) * R ^ 2 * B ^ 2
  let N : ℝ → ℝ := fun s => (1 - V s) * v s + radialHomogeneousVolterraTerm Q v s
  let F : ℝ → ℝ := fun s => radialVolterraKernel r s * N s
  have hk : Continuous (radialVolterraKernel r) :=
    continuous_id.mul (continuous_const.sub (continuous_id.div_const r))
  have hNc : ContinuousOn N (Ici 0) :=
    ((continuous_const.sub hV).mul hv).continuousOn.add
      (radialHomogeneousVolterraTerm_continuousOn Q v hQ hv)
  have hFi (l u : ℝ) (hl : 0 ≤ l) (hlu : l ≤ u) : IntervalIntegrable F volume l u := by
    apply ContinuousOn.intervalIntegrable_of_Icc hlu
    exact hk.continuousOn.mul (hNc.mono (fun s hs => hl.trans hs.1))
  have hzero : (∫ s in (0 : ℝ)..a, F s) = 0 := by
    calc
      _ = ∫ s in (0 : ℝ)..a, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le ha] at hs
        dsimp only [F, N]
        rw [hpast hs, radialHomogeneousVolterraTerm_eq_zero_of_prefix Q v hs hpast]
        ring
      _ = 0 := by simp
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hFi 0 a le_rfl ha) (hFi a r ha har)
  have hnorm : ‖∫ s in a..r, F s‖ ≤ R * L * D * |r - a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    rw [uIoc_of_le har] at hs
    have hsR : s ∈ Icc 0 R := ⟨ha.trans hs.1.le, hs.2.trans hrR⟩
    have hkn : 0 ≤ radialVolterraKernel r s := radialVolterraKernel_nonneg hrp ⟨hsR.1, hs.2⟩
    have hkb : radialVolterraKernel r s ≤ R := by
      calc
        _ ≤ s := by
          unfold radialVolterraKernel
          calc
            s * (1 - s / r) ≤ s * 1 := mul_le_mul_of_nonneg_left
              (sub_le_self 1 (div_nonneg hsR.1 hr0)) hsR.1
            _ = s := mul_one _
        _ ≤ R := hsR.2
    have hVs := abs_le.mp (hVb s hsR)
    have haV : |1 - V s| ≤ 1 + C := by
      apply abs_le.mpr
      constructor <;> linarith [hVs.1, hVs.2]
    have hm : |(1 - V s) * v s| ≤ (1 + C) * D := by
      rw [abs_mul]
      exact mul_le_mul haV (hvb s hsR) (abs_nonneg _) (by positivity)
    have hw := abs_radialHomogeneousVolterraTerm_le Q v hQ hv hR hB hD hQb hvb hsR
    have hN : |N s| ≤ L * D :=
      (abs_add_le _ _).trans (by dsimp only [L]; nlinarith)
    change |radialVolterraKernel r s * N s| ≤ R * L * D
    rw [abs_mul, abs_of_nonneg hkn]
    calc
      _ ≤ R * (L * D) := mul_le_mul hkb hN (abs_nonneg _) hR
      _ = _ := by ring
  change |∫ s in (0 : ℝ)..r, F s| ≤ _
  rw [← hsplit, hzero, zero_add, ← Real.norm_eq_abs]
  simpa only [abs_of_nonneg (sub_nonneg.mpr har), L] using hnorm

/-- The exact short-cell continuation estimate. No division by the radial
coordinate at zero and no ODE existence theorem are used. -/
theorem radialHomogeneousVolterra_zero_step (Q V v : ℝ → ℝ)
    (hQ : Continuous Q) (hV : Continuous V) (hv : Continuous v)
    {R a B C : ℝ} (hR : 0 ≤ R) (ha : 0 ≤ a) (_haR : a ≤ R)
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hQb : ∀ s ∈ Icc 0 R, |Q s| ≤ B)
    (hVb : ∀ s ∈ Icc 0 R, |V s| ≤ C)
    (hsmall : R * (R - a) * (1 + C + (4 * Real.pi / 3) * R ^ 2 * B ^ 2) < 1)
    (hpast : EqOn v (fun _ => 0) (Icc 0 a))
    (heq : ∀ r ∈ Icc 0 R, v r = ∫ s in (0 : ℝ)..r,
      radialVolterraKernel r s *
        ((1 - V s) * v s + radialHomogeneousVolterraTerm Q v s)) :
    EqOn v (fun _ => 0) (Icc 0 R) := by
  obtain ⟨t, ht, hmax⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) R)).exists_isMaxOn
    ⟨0, by simp [hR]⟩ hv.abs.continuousOn
  let D : ℝ := |v t|
  have hD : 0 ≤ D := abs_nonneg _
  have hvb : ∀ s ∈ Icc 0 R, |v s| ≤ D := fun s hs => hmax hs
  have hD0 : D = 0 := by
    by_cases hta : t ≤ a
    · simp only [D, hpast ⟨ht.1, hta⟩, abs_zero]
    · have hat : a ≤ t := (lt_of_not_ge hta).le
      have hi := homogeneous_prefix_integral_bound Q V v hQ hV hv hR ha hat ht.2
        hB hC hD hQb hVb hvb hpast
      rw [← heq t ht] at hi
      have hcoef : 0 ≤ R * (1 + C + (4 * Real.pi / 3) * R ^ 2 * B ^ 2) * D := by positivity
      have hDb : D ≤ (R * (R - a) *
          (1 + C + (4 * Real.pi / 3) * R ^ 2 * B ^ 2)) * D := by
        calc
          D ≤ R * (1 + C + (4 * Real.pi / 3) * R ^ 2 * B ^ 2) * D * (t - a) := hi
          _ ≤ R * (1 + C + (4 * Real.pi / 3) * R ^ 2 * B ^ 2) * D * (R - a) :=
            mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hcoef
          _ = _ := by ring
      nlinarith
  intro s hs
  have h := hvb s hs
  rw [hD0] at h
  exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))

/-- The zero-initial integrated homogeneous equation has only the zero
continuous solution on the positive half-line. -/
theorem radialHomogeneousVolterra_zero (Q V v : ℝ → ℝ)
    (hQ : Continuous Q) (hV : Continuous V) (hv : Continuous v)
    (hzero : v 0 = 0)
    (heq : ∀ r : ℝ, 0 ≤ r → v r = ∫ s in (0 : ℝ)..r,
      radialVolterraKernel r s *
        ((1 - V s) * v s + radialHomogeneousVolterraTerm Q v s)) :
    EqOn v (fun _ => 0) (Ici 0) := by
  intro r hr
  by_cases hrz : r = 0
  · simpa only [hrz] using hzero
  have hrp : 0 < r := lt_of_le_of_ne hr (Ne.symm hrz)
  obtain ⟨BQ, hBQ⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) r)).exists_bound_of_continuousOn
    hQ.continuousOn
  obtain ⟨CV, hCV⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) r)).exists_bound_of_continuousOn
    hV.continuousOn
  let B : ℝ := max BQ 0
  let C : ℝ := max CV 0
  have hB : 0 ≤ B := le_max_right _ _
  have hC : 0 ≤ C := le_max_right _ _
  have hQb : ∀ s ∈ Icc 0 r, |Q s| ≤ B := by
    intro s hs
    have hb : |Q s| ≤ BQ := by simpa only [Real.norm_eq_abs] using hBQ s hs
    exact hb.trans (le_max_left BQ 0)
  have hVb : ∀ s ∈ Icc 0 r, |V s| ≤ C := by
    intro s hs
    have hb : |V s| ≤ CV := by simpa only [Real.norm_eq_abs] using hCV s hs
    exact hb.trans (le_max_left CV 0)
  let L : ℝ := 1 + C + (4 * Real.pi / 3) * r ^ 2 * B ^ 2
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (r ^ 2 * L)
  have hNp : (0 : ℝ) < N := lt_of_le_of_lt (mul_nonneg (sq_nonneg r) hL) hN
  have hNne : (N : ℝ) ≠ 0 := hNp.ne'
  let h : ℝ := r / N
  have hh : 0 < h := div_pos hrp hNp
  have hsmall : r * h * L < 1 := by
    have hs : (r ^ 2 * L) / N < 1 := (div_lt_one hNp).mpr hN
    convert hs using 1
    dsimp only [h]
    ring
  let x : ℕ → ℝ := fun k => (k : ℝ) * h
  have hxN : x N = r := by
    dsimp only [x, h]
    field_simp [hNne]
  have hxn (k : ℕ) : 0 ≤ x k := mul_nonneg (Nat.cast_nonneg _) hh.le
  have hxstep (k : ℕ) : x k ≤ x (k + 1) := by
    apply mul_le_mul_of_nonneg_right _ hh.le
    exact_mod_cast Nat.le_succ k
  have hi : ∀ k : ℕ, k ≤ N → EqOn v (fun _ => 0) (Icc 0 (x k)) := by
    intro k
    induction k with
    | zero =>
        intro hk s hs
        have hs0 : s = 0 := by
          simp only [x, Nat.cast_zero, zero_mul] at hs
          exact le_antisymm hs.2 hs.1
        simpa only [hs0] using hzero
    | succ k ih =>
        intro hk
        have hkN : k ≤ N := (Nat.le_succ k).trans hk
        have hTR : x (k + 1) ≤ r := by
          rw [← hxN]
          apply mul_le_mul_of_nonneg_right _ hh.le
          exact_mod_cast hk
        have hdiff : x (k + 1) - x k = h := by
          dsimp only [x]
          push_cast
          ring
        have hsq : x (k + 1) ^ 2 ≤ r ^ 2 :=
          (sq_le_sq₀ (hxn _) hr).mpr hTR
        have hLT : 1 + C + (4 * Real.pi / 3) * x (k + 1) ^ 2 * B ^ 2 ≤ L := by
          have hm := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 4 * Real.pi / 3))
            (sq_nonneg B)
          dsimp only [L]
          linarith
        have hcell : x (k + 1) * (x (k + 1) - x k) *
            (1 + C + (4 * Real.pi / 3) * x (k + 1) ^ 2 * B ^ 2) < 1 := by
          rw [hdiff]
          apply lt_of_le_of_lt _ hsmall
          exact mul_le_mul (mul_le_mul_of_nonneg_right hTR hh.le) hLT
            (by positivity) (mul_nonneg hr hh.le)
        exact radialHomogeneousVolterra_zero_step Q V v hQ hV hv (hxn _) (hxn _)
          (hxstep k) hB hC
          (fun s hs => hQb s ⟨hs.1, hs.2.trans hTR⟩)
          (fun s hs => hVb s ⟨hs.1, hs.2.trans hTR⟩) hcell (ih hkN)
          (fun s hs => heq s hs.1)
  have hfinal := hi N le_rfl
  rw [hxN] at hfinal
  exact hfinal ⟨hr, le_rfl⟩

end StrongCoupling.Pekar

end
