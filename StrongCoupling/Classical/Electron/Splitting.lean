module

public import StrongCoupling.Classical.Electron.Potential

/-!
# Splitting the electron form under weak convergence
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2 StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace StrongCoupling.Pekar

theorem fixed_field_pairing_tendsto_of_local_l2
    (u g : WeakSpace 1) (r : ℕ → WeakSpace 1)
    (M : ℝ) (hb : ∀ k, ‖r k‖ ≤ M)
    (hr : ∀ R : ℝ, 0 < R → Tendsto (fun k =>
      LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 (Metric.closedBall 0 R)
        ((r k).val (MultiIndex.zero 1))) atTop (𝓝 0)) :
    Tendsto (fun k => (⟪optimalField u, optimalField (g + r k)⟫_ℂ).re)
      atTop (𝓝 (⟪optimalField u, optimalField g⟫_ℂ).re) := by
  have hz (k : ℕ) : ‖(r k).val (MultiIndex.zero 1)‖ ≤
      ‖coordinate 1 (MultiIndex.zero 1)‖ * M :=
    ((coordinate 1 (MultiIndex.zero 1)).le_opNorm (r k)).trans
      (mul_le_mul_of_nonneg_left (hb k) (ContinuousLinearMap.opNorm_nonneg _))
  have hcross := crossDensityField_tendsto_zero_of_local_l2 g r _ hz hr
  have hweak := optimalField_weak_zero_of_local_l2 r M hb hr (optimalField u)
  have hweak' : Tendsto (fun k => ⟪optimalField u, optimalField (r k)⟫_ℂ)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, inner_conj_symm, map_zero] using
      (Complex.continuous_conj.tendsto 0).comp hweak
  have hinner : Continuous (fun z : L²₃ =>
      ⟪optimalField u, (2 : ℝ) • z⟫_ℂ) := by fun_prop
  have hcross' : Tendsto (fun k =>
      ⟪optimalField u, (2 : ℝ) • crossDensityField g (r k)⟫_ℂ)
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (hinner.tendsto 0).comp hcross
  have hfield (k : ℕ) : optimalField (g + r k) =
      optimalField g + optimalField (r k) +
        (2 : ℝ) • crossDensityField g (r k) := by
    have h := optimalField_add g (r k)
    change optimalField (g + r k) =
      optimalField g + (2 : ℝ) • crossDensityField g (r k) +
        optimalField (r k) at h
    rw [h]
    abel
  have hconst : Tendsto (fun _ : ℕ => ⟪optimalField u, optimalField g⟫_ℂ)
      atTop (𝓝 ⟪optimalField u, optimalField g⟫_ℂ) := tendsto_const_nhds
  have hsum := (hconst.add hweak').add hcross'
  have hcomplex : Tendsto (fun k =>
      ⟪optimalField u, optimalField (g + r k)⟫_ℂ)
      atTop (𝓝 ⟪optimalField u, optimalField g⟫_ℂ) := by
    convert hsum using 1
    · funext k
      rw [hfield]
      simp only [inner_add_right]
    · simp
  exact (Complex.continuous_re.tendsto _).comp hcomplex

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped Topology InnerProductSpace
namespace StrongCoupling.Pekar

private lemma field_real_inner_eq_complex_re (x y : L²₃) :
    ⟪x, y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  have hr := norm_add_sq_real x y
  have hc := norm_add_sq (𝕜 := ℂ) x y
  change ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (⟪x, y⟫_ℂ).re + ‖y‖ ^ 2 at hc
  linarith

theorem electronForm_weak_local_splitting
    (u : WeakSpace 1) (v : ℕ → WeakSpace 1) (g : WeakSpace 1)
    (hw : ∀ y : WeakSpace 1,
      Tendsto (fun k => ⟪v k, y⟫_ℂ) atTop (𝓝 ⟪g, y⟫_ℂ))
    (hl : ∀ R : ℝ, 0 < R → Tendsto (fun k =>
      LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 (Metric.closedBall 0 R)
        ((v k).val (MultiIndex.zero 1))) atTop
      (𝓝 (LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 (Metric.closedBall 0 R)
        (g.val (MultiIndex.zero 1))))) :
    Tendsto (fun k => electronForm u (v k) - electronForm u g -
      (gradientNorm (v k - g) ^ 2 -
        3 * massEnergy 1 * ‖(v k - g).val (MultiIndex.zero 1)‖ ^ 2))
      atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := norm_bounded_of_weak v g hw
  have hb (k : ℕ) : ‖v k - g‖ ≤ M + ‖g‖ :=
    (norm_sub_le _ _).trans (add_le_add (hM k) le_rfl)
  have hr : ∀ R : ℝ, 0 < R → Tendsto (fun k =>
      LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 (Metric.closedBall 0 R)
        ((v k - g).val (MultiIndex.zero 1))) atTop (𝓝 0) := by
    intro R hR
    have ht := (hl R hR).sub_const
      (LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 (Metric.closedBall 0 R)
        (g.val (MultiIndex.zero 1)))
    let L := (LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2
      (Metric.closedBall 0 R)).comp (coordinate 1 (MultiIndex.zero 1))
    change Tendsto (fun k => L (v k - g)) atTop (𝓝 0)
    change Tendsto (fun k => L (v k) - L g) atTop (𝓝 (L g - L g)) at ht
    simpa only [sub_self, map_sub] using ht
  have hp := fixed_field_pairing_tendsto_of_local_l2 u g
    (fun k => v k - g) _ hb hr
  have hp' : Tendsto (fun k => ⟪optimalField u, optimalField (v k)⟫_ℝ)
      atTop (𝓝 ⟪optimalField u, optimalField g⟫_ℝ) := by
    have he (k : ℕ) : g + (v k - g) = v k := by abel
    convert hp using 1
    · funext k
      rw [he]
      exact field_real_inner_eq_complex_re
        (optimalField u) (optimalField (v k))
    · congr 1
      exact field_real_inner_eq_complex_re
        (optimalField u) (optimalField g)
  have hk := kinetic_splitting_of_weak v g hw
  have hm := mass_splitting_of_weak v g hw
  have h := (hk.sub (hm.const_mul (3 * massEnergy 1))).sub
    ((hp'.sub_const ⟪optimalField u, optimalField g⟫_ℝ).const_mul 2)
  convert h using 1
  · funext k
    simp only [electronForm]
    ring
  · simp

end StrongCoupling.Pekar

end
