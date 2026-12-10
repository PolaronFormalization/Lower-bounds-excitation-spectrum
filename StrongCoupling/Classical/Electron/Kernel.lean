module

public import StrongCoupling.Analysis.Sobolev.GradientRigidity
public import StrongCoupling.Classical.Electron.Quotient

/-!
# Nullspace of the electron form
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2 StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz StrongCoupling.Analysis.Compactness

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Set Metric
open scoped ContDiff
namespace StrongCoupling.Pekar

/-- The Poincaré inequality makes the quotient constant on each cube. -/
theorem null_quotient_constant_on_cube (u h : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (r : ℝ³ → ℝ) (hr : ContDiff ℝ ∞ r)
    (hpos : ∀ x, 0 < r x)
    (hu : u.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (hnull : electronForm u h = 0) (a b R : ℝ) (hab : a < b) (hR : 0 < R)
    (hsub : coordinateCube a b ⊆ ball (0 : ℝ³) R) :
    ∃ c : ℂ, (fun x => h.val (MultiIndex.zero 1) x / (r x : ℂ))
      =ᵐ[volume.restrict (coordinateCube a b)] (fun _ => c) := by
  obtain ⟨v, hv, hd⟩ := exists_local_quotient_zero_gradient
    u h hmass henergy r hr hpos hu hnull R hR
  have hd' (j : Fin 3) : LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2
      (coordinateCube a b) (v.val (firstIndex j)) = 0 := by
    apply norm_eq_zero.mp
    have hh := norm_restriction_mono (coordinateCube a b) (ball (0 : ℝ³) R)
      hsub (v.val (firstIndex j))
    rw [hd j, norm_zero] at hh
    exact le_antisymm hh (norm_nonneg _)
  obtain ⟨c, hc⟩ := sobolev_cube_constant_of_zero_gradient v a b hab hd'
  refine ⟨c, ?_⟩
  have hv' := ae_restrict_of_ae (s := coordinateCube a b) hv
  filter_upwards [hc, hv', ae_restrict_mem (isClosed_coordinateCube a b).measurableSet]
    with x hcx hvx hx
  have hxR : ‖x‖ ≤ R := (mem_ball_zero_iff.mp (hsub hx)).le
  have hvq : v.val (MultiIndex.zero 1) x =
      h.val (MultiIndex.zero 1) x / (r x : ℂ) := by
    rw [hvx, spatialCutoff_eq_one hR hxR]
    simp only [div_eq_mul_inv]
    simp only [one_mul, Complex.ofReal_inv]
    exact mul_comm ((r x : ℂ)⁻¹) (h.val (MultiIndex.zero 1) x)
  exact hvq.symm.trans hcx

end StrongCoupling.Pekar

end

section

open MeasureTheory Set Metric Filter
open scoped ContDiff
namespace StrongCoupling.Pekar

def nullspaceCube (n : ℕ) : Set ℝ³ :=
  coordinateCube (-(n + 1 : ℝ)) (n + 1 : ℝ)

private lemma nullspaceCube_subset_ball (n : ℕ) :
    nullspaceCube n ⊆ ball (0 : ℝ³) (4 * (n + 1 : ℝ)) := by
  intro x hx
  have hN : 0 < (n + 1 : ℝ) := by positivity
  have hsq (j : Fin 3) : (x j) ^ 2 ≤ (n + 1 : ℝ) ^ 2 := by
    have hj := hx j
    have ha : 0 ≤ (n + 1 : ℝ) - x j := sub_nonneg.mpr hj.2
    have hb : 0 ≤ x j + (n + 1 : ℝ) := by linarith [hj.1]
    nlinarith [mul_nonneg ha hb]
  have he := EuclideanSpace.real_norm_sq_eq x
  simp only [Fin.sum_univ_three] at he
  rw [mem_ball_zero_iff]
  nlinarith [hsq 0, hsq 1, hsq 2, norm_nonneg x]

private lemma nullspaceCube_zero_subset (n : ℕ) : nullspaceCube 0 ⊆ nullspaceCube n := by
  intro x hx j
  have hj : -(1 : ℝ) ≤ x j ∧ x j ≤ 1 := by
    simpa only [Set.mem_Icc, Nat.cast_zero, zero_add] using hx j
  change -(n + 1 : ℝ) ≤ x j ∧ x j ≤ (n + 1 : ℝ)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  constructor <;> linarith [hj.1, hj.2]

private lemma mem_nullspaceCube_some (x : ℝ³) :
    ∃ n : ℕ, x ∈ nullspaceCube n := by
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  refine ⟨n, fun j => ?_⟩
  have hj : |x j| ≤ ‖x‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x j
  have hlt : |x j| < (n + 1 : ℝ) := by linarith
  exact ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩

/-- The kernel of the electron form consists of multiples of the ground state. -/
theorem electronForm_null (u h : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (r : ℝ³ → ℝ) (hr : ContDiff ℝ ∞ r)
    (hpos : ∀ x, 0 < r x)
    (hu : u.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (r x : ℂ)))
    (hnull : electronForm u h = 0) : ∃ c : ℂ, h = c • u := by
  let q : ℝ³ → ℂ := fun x =>
    h.val (MultiIndex.zero 1) x / (r x : ℂ)
  have hcubes (n : ℕ) : ∃ c : ℂ, q =ᵐ[volume.restrict (nullspaceCube n)] (fun _ => c) := by
    exact null_quotient_constant_on_cube u h hmass henergy r hr hpos hu hnull
      (-(n + 1 : ℝ)) (n + 1 : ℝ) (4 * (n + 1 : ℝ)) (by linarith [show 0 < (n + 1 : ℝ) by positivity])
      (by positivity) (nullspaceCube_subset_ball n)
  choose c hc using hcubes
  have hne : (volume : Measure ℝ³) (nullspaceCube 0) ≠ 0 := by
    rw [nullspaceCube, volume_coordinateCube _ _ (by norm_num)]
    norm_num
  have hsame (n : ℕ) : c n = c 0 := by
    have hh : q =ᵐ[volume.restrict (nullspaceCube 0)] (fun _ => c n) :=
      (hc n).filter_mono (ae_mono (Measure.restrict_mono (nullspaceCube_zero_subset n) le_rfl))
    have : NeBot (ae (volume.restrict (nullspaceCube 0))) := ae_restrict_neBot.mpr hne
    obtain ⟨x, hx, hy⟩ := (hh.and (hc 0)).exists
    exact hx.symm.trans hy
  have hglobal : q =ᵐ[volume] (fun _ => c 0) := by
    have hh : ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure ℝ³),
        x ∈ nullspaceCube n → q x = c 0 := by
      intro n
      have hs : MeasurableSet (nullspaceCube n) := (isClosed_coordinateCube _ _).measurableSet
      apply (ae_restrict_iff' hs).mp
      filter_upwards [hc n] with x hx
      exact hx.trans (hsame n)
    have hall := (ae_all_iff).mpr hh
    filter_upwards [hall] with x hx
    obtain ⟨n, hn⟩ := mem_nullspaceCube_some x
    exact hx n hn
  refine ⟨c 0, weakSpace_zeroth_injective 1 ?_⟩
  apply Lp.ext
  filter_upwards [hglobal, hu, Lp.coeFn_smul (c 0) (u.val (MultiIndex.zero 1))] with x hx hux hs
  change h.val (MultiIndex.zero 1) x = ((c 0) • u.val (MultiIndex.zero 1)) x
  rw [hs]
  change h.val (MultiIndex.zero 1) x = c 0 * u.val (MultiIndex.zero 1) x
  rw [hux]
  change h.val (MultiIndex.zero 1) x / (r x : ℂ) = c 0 at hx
  exact (div_eq_iff (Complex.ofReal_ne_zero.mpr (hpos x).ne')).mp hx

end StrongCoupling.Pekar

end
