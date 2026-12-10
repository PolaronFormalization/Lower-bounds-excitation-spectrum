module

public import StrongCoupling.Classical.Minimizers.WeakField
public import StrongCoupling.Classical.Minimizers.CrossTerm
public import StrongCoupling.Classical.Minimizers.WeakSplitting

/-!
# Splitting the Pekar energy

Under weak H¹ and local strong L² convergence, the energy of a sequence
splits into the energy of its limit and that of its remainder up to a
vanishing error. If mass and energy vanish, the remainder tends to zero
strongly in H¹.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter
open scoped Topology InnerProductSpace
open Filter
open scoped Topology
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

namespace StrongCoupling.Pekar

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The interaction defect for an H¹-bounded, locally vanishing remainder. -/
theorem interaction_splitting (u : WeakSpace 1)
    (r : ℕ → WeakSpace 1) (M : ℝ) (hb : ∀ k, ‖r k‖ ≤ M)
    (hr : ∀ R : ℝ, 0 < R → Tendsto (fun k =>
      LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 (Metric.closedBall 0 R)
        ((r k).val (MultiIndex.zero 1))) atTop (𝓝 0)) :
    Tendsto (fun k => ‖optimalField (u + r k)‖ ^ 2 -
      ‖optimalField u‖ ^ 2 - ‖optimalField (r k)‖ ^ 2) atTop (𝓝 0) := by
  have hz (k : ℕ) : ‖(r k).val (MultiIndex.zero 1)‖ ≤
      ‖coordinate 1 (MultiIndex.zero 1)‖ * M :=
    ((coordinate 1 (MultiIndex.zero 1)).le_opNorm (r k)).trans
      (mul_le_mul_of_nonneg_left (hb k) (ContinuousLinearMap.opNorm_nonneg _))
  have hc := crossDensityField_tendsto_zero_of_local_l2 u r _ hz hr
  have he := hc.const_smul (2 : ℝ)
  obtain ⟨C, hC, hd⟩ := exists_norm_electronDensity_sixFifths_bound r M hb
  have hfield (k : ℕ) : ‖optimalField (r k)‖ ≤ (4 / Real.sqrt 3) * C := by
    rw [optimalField_eq_dualSobolevOperator]
    apply (dualSobolevOperator_norm_le _).trans
    exact mul_le_mul_of_nonneg_left (hd k) (by positivity)
  have hw := optimalField_weak_zero_of_local_l2 r M hb hr (optimalField u)
  have hw' : Tendsto (fun k => ⟪optimalField u, optimalField (r k)⟫_ℂ)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, inner_conj_symm, map_zero] using
      (Complex.continuous_conj.tendsto 0).comp hw
  have ht := field_norm_splitting (optimalField u)
    (fun k => optimalField (r k)) (fun k => (2 : ℝ) • crossDensityField u (r k))
    _ hfield hw' (by simpa only [smul_zero] using he)
  have hid (k : ℕ) : optimalField (u + r k) =
      optimalField u + optimalField (r k) + (2 : ℝ) • crossDensityField u (r k) := by
    have h := optimalField_add u (r k)
    change optimalField (u + r k) =
      optimalField u + (2 : ℝ) • crossDensityField u (r k) + optimalField (r k) at h
    rw [h]
    abel
  simpa only [← hid] using ht

/-- Energy splitting under weak H¹ and strong local L² convergence. -/
theorem electronEnergy_splitting (v : ℕ → WeakSpace 1) (u : WeakSpace 1)
    (hw : ∀ y : WeakSpace 1,
      Tendsto (fun k => ⟪v k, y⟫_ℂ) atTop (𝓝 ⟪u, y⟫_ℂ))
    (hl : ∀ R : ℝ, 0 < R → Tendsto (fun k =>
      LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 (Metric.closedBall 0 R)
        ((v k).val (MultiIndex.zero 1))) atTop
      (𝓝 (LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 (Metric.closedBall 0 R)
        (u.val (MultiIndex.zero 1))))) :
    Tendsto (fun k => electronEnergy (v k) - electronEnergy u -
      electronEnergy (v k - u)) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := norm_bounded_of_weak v u hw
  have hb (k : ℕ) : ‖v k - u‖ ≤ M + ‖u‖ :=
    (norm_sub_le _ _).trans (add_le_add (hM k) le_rfl)
  have hr : ∀ R : ℝ, 0 < R → Tendsto (fun k =>
      LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 (Metric.closedBall 0 R)
        ((v k - u).val (MultiIndex.zero 1))) atTop (𝓝 0) := by
    intro R hR
    have ht := (hl R hR).sub_const
      (LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 (Metric.closedBall 0 R)
        (u.val (MultiIndex.zero 1)))
    let L := (LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2
      (Metric.closedBall 0 R)).comp (coordinate 1 (MultiIndex.zero 1))
    change Tendsto (fun k => L (v k - u)) atTop (𝓝 0)
    change Tendsto (fun k => L (v k) - L u) atTop (𝓝 (L u - L u)) at ht
    simpa only [sub_self, map_sub] using ht
  have hd := interaction_splitting u (fun k => v k - u) _ hb hr
  have hk := kinetic_splitting_of_weak v u hw
  have ht := hk.sub hd
  have hsum (k : ℕ) : u + (v k - u) = v k := by abel
  have hid (k : ℕ) : electronEnergy (v k) - electronEnergy u -
      electronEnergy (v k - u) =
      (gradientNorm (v k) ^ 2 - gradientNorm u ^ 2 - gradientNorm (v k - u) ^ 2) -
      (‖optimalField (v k)‖ ^ 2 - ‖optimalField u‖ ^ 2 - ‖optimalField (v k - u)‖ ^ 2) := by
    unfold electronEnergy
    ring
  simpa only [sub_zero, hsum, hid] using ht

/-- By coercivity, vanishing mass and energy force convergence to zero in H¹. -/
theorem tendsto_zero_of_mass_energy_zero (r : ℕ → WeakSpace 1)
    (hm : Tendsto (fun n => ‖(r n).val (MultiIndex.zero 1)‖) atTop (𝓝 0))
    (he : Tendsto (fun n => electronEnergy (r n)) atTop (𝓝 0)) :
    Tendsto r atTop (𝓝 0) := by
  have hb := ((hm.pow 2).add (he.const_mul 2)).add
    ((hm.pow 6).const_mul (coercivityConstant ^ 2))
  have hsq : Tendsto (fun n => ‖r n‖ ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => sq_nonneg _) (fun n => norm_sq_le_energy (r n))
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),
      zero_pow (by decide : (6 : ℕ) ≠ 0), mul_zero, add_zero] using hb
  have hn := (Real.continuous_sqrt.tendsto 0).comp hsq
  have hn0 : Tendsto (fun n => ‖r n‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hn
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [sub_zero] using hn0)

end StrongCoupling.Pekar
