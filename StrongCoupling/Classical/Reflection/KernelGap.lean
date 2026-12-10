module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import StrongCoupling.Analysis.Sobolev.Reflection
public import StrongCoupling.Classical.Functional.Basic

/-!
# The sign of the two-point polarization defect

Strict separation of the Coulomb kernels inside a half-space makes the integrated
defect strictly positive whenever the two signs occur on sets of positive
measure.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

namespace StrongCoupling.Pekar

lemma twoPointPolarization_identity (k₁ k₂ a a' b b' : ℝ) :
    k₁ * (a * b + a' * b') + k₂ * (a * b' + a' * b) =
      (1 / 2 : ℝ) * (k₁ + k₂) * (a + a') * (b + b') +
        (1 / 2 : ℝ) * (k₁ - k₂) * (a - a') * (b - b') := by
  ring

lemma polarization_sign_defect_nonneg (s t : ℝ) :
    0 ≤ |s| * |t| - s * t := by
  rw [← abs_mul]
  exact sub_nonneg.mpr (le_abs_self _)

lemma polarization_sign_defect_pos {s t : ℝ}
    (hs : 0 < s) (ht : t < 0) :
    0 < |s| * |t| - s * t := by
  rw [abs_of_pos hs, abs_of_neg ht]
  nlinarith [mul_neg_of_pos_of_neg hs ht]

end StrongCoupling.Pekar

end

section

open scoped InnerProductSpace
namespace StrongCoupling.Pekar

lemma halfSpaceReflection_distance_sq_gap
    (n : ℝ³) (hn : ‖n‖ = 1) (b : ℝ)
    (x y : ℝ³) :
    ‖x - halfSpaceReflection n b y‖ ^ 2 - ‖x - y‖ ^ 2 =
      4 * (⟪n, x⟫_ℝ - b) * (⟪n, y⟫_ℝ - b) := by
  rw [halfSpaceReflection_apply_of_unit n hn b y]
  have hv : x - (y - (2 * (⟪n, y⟫_ℝ - b)) • n) =
      (x - y) + (2 * (⟪n, y⟫_ℝ - b)) • n := by abel
  rw [hv, norm_add_sq_real, real_inner_smul_right, norm_smul, hn]
  have hi : ⟪x - y, n⟫_ℝ = ⟪n, x⟫_ℝ - ⟪n, y⟫_ℝ := by
    rw [inner_sub_left, real_inner_comm x n, real_inner_comm y n]
  rw [hi]
  simp only [mul_one, Real.norm_eq_abs, sq_abs]
  ring

lemma halfSpaceReflection_distance_gap_pos
    (n : ℝ³) (hn : ‖n‖ = 1) (b : ℝ)
    {x y : ℝ³}
    (hx : x ∈ affinePositiveHalfSpace n b)
    (hy : y ∈ affinePositiveHalfSpace n b) :
    ‖x - y‖ < ‖x - halfSpaceReflection n b y‖ := by
  have hgap := halfSpaceReflection_distance_sq_gap n hn b x y
  have hpos : 0 < 4 * (⟪n, x⟫_ℝ - b) * (⟪n, y⟫_ℝ - b) := by
    have hxx : 0 < ⟪n, x⟫_ℝ - b := by simpa [affinePositiveHalfSpace] using hx
    have hyy : 0 < ⟪n, y⟫_ℝ - b := by simpa [affinePositiveHalfSpace] using hy
    positivity
  have hs : ‖x - y‖ ^ 2 < ‖x - halfSpaceReflection n b y‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (x - y), norm_nonneg (x - halfSpaceReflection n b y)]

/-- The two-point Coulomb kernel is strictly larger on the same side of the reflecting
plane, away from the null diagonal. -/
lemma halfSpaceReflection_coulomb_kernel_gap_pos
    (n : ℝ³) (hn : ‖n‖ = 1) (b : ℝ)
    {x y : ℝ³}
    (hx : x ∈ affinePositiveHalfSpace n b)
    (hy : y ∈ affinePositiveHalfSpace n b) (hxy : x ≠ y) :
    0 < ‖x - y‖⁻¹ - ‖x - halfSpaceReflection n b y‖⁻¹ := by
  have hsmall : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hgap := halfSpaceReflection_distance_gap_pos n hn b hx hy
  have hinv : ‖x - halfSpaceReflection n b y‖⁻¹ < ‖x - y‖⁻¹ := by
    simpa only [one_div] using one_div_lt_one_div_of_lt hsmall hgap
  linarith

end StrongCoupling.Pekar

end

section

open MeasureTheory Set
namespace StrongCoupling.Pekar

/-- Opposite signs on two sets of positive measure force a positive integral over their
product. -/
theorem integral_defect_pos_of_cross_sign
    (F : (ℝ³ × ℝ³) → ℝ)
    (hF : Integrable F (volume.prod volume)) (hFnonneg : ∀ q, 0 ≤ F q)
    (P N : Set ℝ³)
    (hP : 0 < (volume : Measure ℝ³) P)
    (hN : 0 < (volume : Measure ℝ³) N)
    (hstrict : ∀ x ∈ P, ∀ y ∈ N, 0 < F (x, y)) :
    0 < ∫ q, F q ∂(volume.prod volume) := by
  apply (integral_pos_iff_support_of_nonneg hFnonneg hF).2
  have hsub : P ×ˢ N ⊆ {q | F q ≠ 0} := by
    intro q hq
    exact ne_of_gt (hstrict q.1 hq.1 q.2 hq.2)
  have hprod : 0 < (volume.prod volume) (P ×ˢ N) := by
    simpa only [Measure.prod_prod, CanonicallyOrderedAdd.mul_pos] using
      (And.intro hP hN)
  exact hprod.trans_le (measure_mono hsub)

/-- The defect has strictly positive integral on the product of two copies of the positive
half-space when both signs occur on sets of positive measure. -/
theorem setIntegral_defect_pos_of_cross_sign
    (F : (ℝ³ × ℝ³) → ℝ)
    (H P N : Set ℝ³) (hH : MeasurableSet H)
    (hF : IntegrableOn F (H ×ˢ H)
      ((volume : Measure ℝ³).prod volume))
    (hFnonneg : ∀ x ∈ H, ∀ y ∈ H, 0 ≤ F (x, y))
    (hPH : P ⊆ H) (hNH : N ⊆ H)
    (hP : 0 < (volume : Measure ℝ³) P)
    (hN : 0 < (volume : Measure ℝ³) N)
    (hstrict : ∀ x ∈ P, ∀ y ∈ N, 0 < F (x, y)) :
    0 < ∫ q in H ×ˢ H, F q ∂((volume : Measure ℝ³).prod volume) := by
  let S := H ×ˢ H
  let G := S.indicator F
  have hG : Integrable G ((volume : Measure ℝ³).prod volume) :=
    hF.integrable_indicator (hH.prod hH)
  have hGnonneg (q : ℝ³ × ℝ³) : 0 ≤ G q := by
    by_cases hq : q ∈ S
    · change 0 ≤ S.indicator F q
      rw [indicator_of_mem hq]
      exact hFnonneg q.1 hq.1 q.2 hq.2
    · change 0 ≤ S.indicator F q
      rw [indicator_of_notMem hq]
  have hGstrict : ∀ x ∈ P, ∀ y ∈ N, 0 < G (x, y) := by
    intro x hx y hy
    change 0 < S.indicator F (x, y)
    rw [indicator_of_mem (show (x, y) ∈ S from ⟨hPH hx, hNH hy⟩)]
    exact hstrict x hx y hy
  have hp := integral_defect_pos_of_cross_sign G hG hGnonneg
    P N hP hN hGstrict
  change 0 < ∫ q, S.indicator F q ∂((volume : Measure ℝ³).prod volume) at hp
  rw [integral_indicator (hH.prod hH)] at hp
  exact hp

end StrongCoupling.Pekar

end
