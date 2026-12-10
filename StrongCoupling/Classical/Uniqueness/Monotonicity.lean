module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import StrongCoupling.Analysis.Riesz
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Derivatives
public import StrongCoupling.Analysis.Sobolev.Modulus
public import StrongCoupling.Analysis.Sobolev.Test
public import StrongCoupling.Analysis.Sobolev.WeakGraph
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Functional.Polarization
public import StrongCoupling.Classical.Reflection.EulerEquation
public import StrongCoupling.Classical.Reflection.StrictPositivity
public import StrongCoupling.Classical.Regularity.Bootstrap
public import StrongCoupling.Classical.Uniqueness.RadialEquation
public import StrongCoupling.Classical.Uniqueness.Symmetry

/-!
# Strict radial decrease of the positive minimizer
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter
open scoped Topology
namespace StrongCoupling.Pekar

theorem radialElectronProfile_tendsto_zero (u : RealWeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1) :
    Tendsto (radialElectronProfile u) atTop (𝓝 0) := by
  let b := minimizerBarycenter u
  have hb (r : ℝ) : r - ‖b‖ ≤ ‖r • axis 2 + b‖ := by
    have ht := norm_sub_le (r • axis 2 + b) b
    simp only [add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      axis_norm, mul_one] at ht
    linarith [le_abs_self r]
  have hsub : Tendsto (fun r : ℝ => r - ‖b‖) atTop atTop := by
    apply tendsto_atTop.2
    intro z
    filter_upwards [eventually_ge_atTop (z + ‖b‖)] with t ht
    linarith
  have hn : Tendsto (fun r : ℝ => ‖r • axis 2 + b‖) atTop atTop :=
    tendsto_atTop_mono hb hsub
  have ht : Tendsto (fun r : ℝ => r • axis 2 + b) atTop
      (cocompact ℝ³) :=
    tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : ℝ³)
      (by simpa only [dist_zero_right] using hn)
  have hs := real_minimizer_smooth (RealWeakSpace.toComplex u) hmass henergy
    (RealWeakSpace.coordinate_ae_real u (MultiIndex.zero 1))
  have hv := (hs.2.1 []).2.1
  change Tendsto (minimizerRepresentative (RealWeakSpace.toComplex u))
    (cocompact ℝ³) (𝓝 0) at hv
  have h := (Complex.continuous_re.tendsto (0 : ℂ)).comp (hv.comp ht)
  change Tendsto (fun r : ℝ =>
    (minimizerRepresentative (RealWeakSpace.toComplex u)
      (r • axis 2 + b)).re) atTop (𝓝 0)
  simpa only [Function.comp_def, Complex.zero_re] using h

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter Set
open scoped Topology ContDiff
namespace StrongCoupling.Pekar

def radialElectronFlux (u : RealWeakSpace 1) (r : ℝ) : ℝ :=
  r ^ 2 * deriv (radialElectronProfile u) r

section
variable (u : RealWeakSpace 1)
variable (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
variable (henergy : electronEnergy (RealWeakSpace.toComplex u) = massEnergy 1)
variable (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re)
include hmass henergy hpos

private lemma potential_strictAnti : StrictAntiOn (radialPotentialProfile u) (Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 0)
    (radialPotentialProfile_continuous u).continuousOn
  intro r hr
  have hr0 : 0 < r := by simpa only [interior_Ici, mem_Ioi] using hr
  exact radialPotentialProfile_deriv_neg u hmass henergy hpos hr0

omit hpos in
private lemma flux_continuous : Continuous (radialElectronFlux u) := by
  have hd := (radialElectronProfile_contDiff u hmass henergy).continuous_deriv (by simp)
  exact (continuous_id.pow 2).mul hd

private lemma flux_deriv {r : ℝ} (hr : 0 < r) :
    deriv (radialElectronFlux u) r =
      r ^ 2 * (-3 * massEnergy 1 - radialPotentialProfile u r) *
        radialElectronProfile u r := by
  exact (radialElectronProfile_flux_hasDerivAt u hmass henergy hpos hr).deriv

/-- The physical radial flux is strictly negative at every positive radius. -/
theorem radialElectronFlux_neg {r : ℝ} (hr : 0 < r) :
    radialElectronFlux u r < 0 := by
  by_cases hV : -3 * massEnergy 1 ≤ radialPotentialProfile u r
  · have hf : StrictAntiOn (radialElectronFlux u) (Icc 0 r) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc 0 r)
        (flux_continuous u hmass henergy).continuousOn
      intro s hs
      have hs' : 0 < s ∧ s < r := by simpa only [interior_Icc, mem_Ioo] using hs
      have hVs := potential_strictAnti u hmass henergy hpos
        (show s ∈ Ici 0 from hs'.1.le) (show r ∈ Ici 0 from hr.le) hs'.2
      rw [flux_deriv u hmass henergy hpos hs'.1]
      exact mul_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (sq_pos_of_pos hs'.1) (by linarith))
        (radialElectronProfile_pos u hmass hpos s)
    have hh := hf (show (0 : ℝ) ∈ Icc 0 r by simp [hr.le])
      (show r ∈ Icc 0 r by simp [hr.le]) hr
    simpa only [radialElectronFlux, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] using hh
  · by_contra hnonneg
    have hfr : 0 ≤ radialElectronFlux u r := le_of_not_gt hnonneg
    have hf : StrictMonoOn (radialElectronFlux u) (Ici r) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici r)
        (flux_continuous u hmass henergy).continuousOn
      intro s hs
      have hrs : r < s := by simpa only [interior_Ici, mem_Ioi] using hs
      have hs0 := lt_trans hr hrs
      have hVs := potential_strictAnti u hmass henergy hpos
        (show r ∈ Ici 0 from hr.le) (show s ∈ Ici 0 from hs0.le) hrs
      rw [flux_deriv u hmass henergy hpos hs0]
      exact mul_pos (mul_pos (sq_pos_of_pos hs0) (by linarith))
        (radialElectronProfile_pos u hmass hpos s)
    have hQ : StrictMonoOn (radialElectronProfile u) (Ici r) := by
      apply strictMonoOn_of_deriv_pos (convex_Ici r)
        (radialElectronProfile_continuous u).continuousOn
      intro s hs
      have hrs : r < s := by simpa only [interior_Ici, mem_Ioi] using hs
      have hs0 := lt_trans hr hrs
      have hfs := hf (show r ∈ Ici r by simpa only [Set.mem_Ici] using (le_refl r))
        (show s ∈ Ici r from hrs.le) hrs
      have hfspos : 0 < s ^ 2 * deriv (radialElectronProfile u) s :=
        lt_of_le_of_lt hfr hfs
      exact (mul_pos_iff_of_pos_left (sq_pos_of_pos hs0)).mp hfspos
    have hb : ∀ᶠ s : ℝ in atTop,
        radialElectronProfile u r ≤ radialElectronProfile u s := by
      filter_upwards [eventually_ge_atTop r] with s hs
      exact hQ.monotoneOn (show r ∈ Ici r by simpa only [Set.mem_Ici] using (le_refl r)) hs hs
    have hz : radialElectronProfile u r ≤ 0 :=
      ge_of_tendsto (radialElectronProfile_tendsto_zero u hmass henergy) hb
    exact (not_le_of_gt (radialElectronProfile_pos u hmass hpos r)) hz

theorem radialElectronProfile_deriv_neg {r : ℝ} (hr : 0 < r) :
    deriv (radialElectronProfile u) r < 0 := by
  have hf := radialElectronFlux_neg u hmass henergy hpos hr
  by_contra hd
  exact (not_le_of_gt hf) (mul_nonneg (sq_nonneg r) (le_of_not_gt hd))

/-- The central potential strictly exceeds the positive Euler multiplier. -/
theorem radialPotentialProfile_zero_gt_mu :
    -3 * massEnergy 1 < radialPotentialProfile u 0 := by
  by_contra hV
  have hV0 : radialPotentialProfile u 0 ≤ -3 * massEnergy 1 := le_of_not_gt hV
  have hf : StrictMonoOn (radialElectronFlux u) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
      (flux_continuous u hmass henergy).continuousOn
    intro s hs
    have hs0 : 0 < s := by simpa only [interior_Ici, mem_Ioi] using hs
    have hVs := potential_strictAnti u hmass henergy hpos
      (show (0 : ℝ) ∈ Ici 0 by simpa only [Set.mem_Ici] using (le_refl (0 : ℝ))) (show s ∈ Ici 0 from hs0.le) hs0
    rw [flux_deriv u hmass henergy hpos hs0]
    exact mul_pos (mul_pos (sq_pos_of_pos hs0) (by linarith))
      (radialElectronProfile_pos u hmass hpos s)
  have hh := hf (show (0 : ℝ) ∈ Ici 0 by simpa only [Set.mem_Ici] using (le_refl (0 : ℝ)))
    (show (1 : ℝ) ∈ Ici 0 by norm_num) (by norm_num : (0 : ℝ) < 1)
  have hfneg := radialElectronFlux_neg u hmass henergy hpos (by norm_num : (0 : ℝ) < 1)
  have hz : radialElectronFlux u 0 = 0 := by simp [radialElectronFlux]
  linarith

end
end StrongCoupling.Pekar

end
