module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Regularity
public import StrongCoupling.Classical.Hessian.Radial.Integrability
public import StrongCoupling.Classical.Hessian.Radial.Profile
public import StrongCoupling.Classical.Uniqueness.Laplacian
public import StrongCoupling.Classical.Uniqueness.VolterraScaling

/-!
# The radial Choquard equation and its Wronskian identity
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory
open scoped ContDiff
namespace StrongCoupling.Pekar

lemma unitChoquardRadialProfile_contDiff : ContDiff ℝ ∞ unitChoquardRadialProfile := by
  have hc : ContDiff ℝ ∞ (fun r : ℝ => r • axis 2) := by fun_prop
  exact Complex.reCLM.contDiff.comp (unitChoquardRepresentative_contDiff.comp hc)

lemma unitChoquardRadialProfile_pos (r : ℝ) : 0 < unitChoquardRadialProfile r :=
  unitChoquardRepresentative_re_pos _

lemma unitChoquardRadialProfile_second_equation {r : ℝ} (hr : 0 < r) :
    deriv (deriv unitChoquardRadialProfile) r +
      2 / r * deriv unitChoquardRadialProfile r =
      (1 - (unitChoquardPotential (r • axis 2)).re) *
        unitChoquardRadialProfile r := by
  let x : ℝ³ := r • axis 2
  have hxn : ‖x‖ = r := by
    simp only [x, norm_smul, Real.norm_eq_abs, abs_of_pos hr, axis_norm, mul_one]
  have hx : x ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hxn
    linarith
  have hfn : unitChoquardRepresentative = fun y : ℝ³ =>
      (unitChoquardRadialProfile ‖y‖ : ℂ) :=
    funext unitChoquardRepresentative_radial_profile
  have hreal : ContDiff ℝ ∞ (fun y : ℝ³ => unitChoquardRadialProfile ‖y‖) := by
    have he : (fun y => (unitChoquardRepresentative y).re) =
        (fun y => unitChoquardRadialProfile ‖y‖) := by
      funext y
      rw [unitChoquardRepresentative_radial_profile, Complex.ofReal_re]
    rw [← he]
    exact Complex.reCLM.contDiff.comp unitChoquardRepresentative_contDiff
  have hLap : spatialClassicalLaplacian unitChoquardRepresentative x =
      ((deriv (deriv unitChoquardRadialProfile) r +
        2 / r * deriv unitChoquardRadialProfile r : ℝ) : ℂ) := by
    rw [hfn, spatialClassicalLaplacian_ofReal _ hreal,
      radialComposition_laplacian _ unitChoquardRadialProfile_contDiff x hx, hxn]
  have he := unitChoquard_classical_equation x
  rw [hLap, unitChoquardRepresentative_radial_profile, hxn] at he
  have her := congrArg Complex.re he
  simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, mul_zero, sub_zero] at her
  change _ = (1 - (unitChoquardPotential x).re) * unitChoquardRadialProfile r
  linarith

lemma unitChoquardRadialProfile_flux {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ => t ^ 2 * deriv unitChoquardRadialProfile t)
      (r ^ 2 * ((1 - (unitChoquardPotential (r • axis 2)).re) *
        unitChoquardRadialProfile r)) r := by
  have hq' := (contDiff_infty_iff_deriv.mp unitChoquardRadialProfile_contDiff).2
  have hd := ((hasDerivAt_id r).pow 2).mul (((hq'.differentiable (by simp)) r).hasDerivAt)
  have hfun : (id ^ 2 * deriv unitChoquardRadialProfile) =
      (fun t : ℝ => t ^ 2 * deriv unitChoquardRadialProfile t) := by
    funext t
    simp only [Pi.mul_apply, Pi.pow_apply, id_eq]
  rw [hfun] at hd
  have he := unitChoquardRadialProfile_second_equation hr
  have hcoef : 2 * r * deriv unitChoquardRadialProfile r +
      r ^ 2 * deriv (deriv unitChoquardRadialProfile) r =
      r ^ 2 * ((1 - (unitChoquardPotential (r • axis 2)).re) *
        unitChoquardRadialProfile r) := by
    calc
      _ = r ^ 2 * (deriv (deriv unitChoquardRadialProfile) r +
          2 / r * deriv unitChoquardRadialProfile r) := by
        field_simp [hr.ne']
        ring
      _ = _ := by rw [he]
  have hd' : HasDerivAt (fun t : ℝ => t ^ 2 * deriv unitChoquardRadialProfile t)
      (2 * r * deriv unitChoquardRadialProfile r +
        r ^ 2 * deriv (deriv unitChoquardRadialProfile) r) r := by
    simpa only [Pi.mul_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub,
      pow_one, mul_one] using hd
  rw [hcoef] at hd'
  exact hd'

end StrongCoupling.Pekar

end

section

open MeasureTheory Set
open scoped ContDiff Interval
namespace StrongCoupling.Pekar

private lemma homogeneous_W_pos (v : ℝ → ℝ) (hv : Continuous v)
    {r : ℝ} (hr : 0 < r) (hpre : ∀ s ∈ Ioo 0 r, 0 < v s) :
    0 < radialHomogeneousVolterraTerm unitChoquardRadialProfile v r := by
  have hk : Continuous (radialVolterraKernel r) :=
    continuous_id.mul (continuous_const.sub (continuous_id.div_const r))
  have hi : 0 < ∫ s in (0 : ℝ)..r,
      radialVolterraKernel r s * unitChoquardRadialProfile s * v s := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
      (((hk.mul unitChoquardRadialProfile_continuous).mul hv).intervalIntegrable 0 r)
    · intro s hs
      exact mul_pos (mul_pos (radialVolterraKernel_pos hr hs)
        (unitChoquardRadialProfile_pos s)) (hpre s hs)
    · exact hr
  exact mul_pos (mul_pos (by positivity) (unitChoquardRadialProfile_pos r)) hi

lemma radialHomogeneousWronskian_hasDerivAt (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v)
    (hflux : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv v t)
      (r ^ 2 * ((1 - (unitChoquardPotential (r • axis 2)).re) * v r +
        radialHomogeneousVolterraTerm unitChoquardRadialProfile v r)) r)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (radialVolterraWronskian v unitChoquardRadialProfile)
      (r ^ 2 * unitChoquardRadialProfile r *
        radialHomogeneousVolterraTerm unitChoquardRadialProfile v r) r := by
  have hvd := ((hv.differentiable (by simp)) r).hasDerivAt
  have hqd := ((unitChoquardRadialProfile_contDiff.differentiable (by simp)) r).hasDerivAt
  have hd := ((hflux r hr).mul hqd).sub ((unitChoquardRadialProfile_flux hr).mul hvd)
  convert hd using 1
  · funext t
    unfold radialVolterraWronskian
    simp only [Pi.mul_apply, Pi.sub_apply]
    ring
  · ring

lemma radialHomogeneousWronskian_eq_integral (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v)
    (hflux : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv v t)
      (r ^ 2 * ((1 - (unitChoquardPotential (r • axis 2)).re) * v r +
        radialHomogeneousVolterraTerm unitChoquardRadialProfile v r)) r)
    {r : ℝ} (hr : 0 ≤ r) :
    radialVolterraWronskian v unitChoquardRadialProfile r =
      ∫ s in (0 : ℝ)..r, s ^ 2 * unitChoquardRadialProfile s *
        radialHomogeneousVolterraTerm unitChoquardRadialProfile v s := by
  have hH : Continuous (radialVolterraWronskian v unitChoquardRadialProfile) :=
    (continuous_id.pow 2).mul
      ((unitChoquardRadialProfile_continuous.mul (hv.continuous_deriv (by simp))).sub
        ((unitChoquardRadialProfile_contDiff.continuous_deriv (by simp)).mul hv.continuous))
  have hF : ContinuousOn (fun s : ℝ => s ^ 2 * unitChoquardRadialProfile s *
      radialHomogeneousVolterraTerm unitChoquardRadialProfile v s) (Ici 0) :=
    ((continuous_id.pow 2).mul unitChoquardRadialProfile_continuous).continuousOn.mul
      (radialHomogeneousVolterraTerm_continuousOn _ _ unitChoquardRadialProfile_continuous hv.continuous)
  have hI : IntervalIntegrable (fun s : ℝ => s ^ 2 * unitChoquardRadialProfile s *
      radialHomogeneousVolterraTerm unitChoquardRadialProfile v s) volume 0 r :=
    ContinuousOn.intervalIntegrable_of_Icc hr (hF.mono (fun s hs => hs.1))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hH.continuousOn
    (fun s hs => radialHomogeneousWronskian_hasDerivAt v hv hflux hs.1) hI
  simpa only [radialVolterraWronskian, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, sub_zero]
    using he.symm

private lemma homogeneous_ratio_deriv_pos (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v)
    (hflux : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv v t)
      (r ^ 2 * ((1 - (unitChoquardPotential (r • axis 2)).re) * v r +
        radialHomogeneousVolterraTerm unitChoquardRadialProfile v r)) r)
    {r : ℝ} (hr : 0 < r) (hpre : ∀ s ∈ Ioo 0 r, 0 < v s) :
    0 < deriv (fun s : ℝ => v s / unitChoquardRadialProfile s) r := by
  have hF : ContinuousOn (fun s : ℝ => s ^ 2 * unitChoquardRadialProfile s *
      radialHomogeneousVolterraTerm unitChoquardRadialProfile v s) (Ici 0) :=
    ((continuous_id.pow 2).mul unitChoquardRadialProfile_continuous).continuousOn.mul
      (radialHomogeneousVolterraTerm_continuousOn _ _ unitChoquardRadialProfile_continuous hv.continuous)
  have hi : 0 < ∫ s in (0 : ℝ)..r, s ^ 2 * unitChoquardRadialProfile s *
      radialHomogeneousVolterraTerm unitChoquardRadialProfile v s := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
      (ContinuousOn.intervalIntegrable_of_Icc hr.le (hF.mono (fun s hs => hs.1)))
    · intro s hs
      exact mul_pos (mul_pos (sq_pos_of_pos hs.1) (unitChoquardRadialProfile_pos s))
        (homogeneous_W_pos v hv.continuous hs.1 (fun z hz => hpre z ⟨hz.1, hz.2.trans hs.2⟩))
    · exact hr
  rw [← radialHomogeneousWronskian_eq_integral v hv hflux hr.le] at hi
  have hn : 0 < deriv v r * unitChoquardRadialProfile r -
      v r * deriv unitChoquardRadialProfile r := by
    apply (mul_pos_iff_of_pos_left (sq_pos_of_pos hr)).mp
    convert hi using 1
    unfold radialVolterraWronskian
    ring
  have hd := (((hv.differentiable (by simp)) r).hasDerivAt).div
    (((unitChoquardRadialProfile_contDiff.differentiable (by simp)) r).hasDerivAt)
    (unitChoquardRadialProfile_pos r).ne'
  change HasDerivAt (fun s : ℝ => v s / unitChoquardRadialProfile s) _ r at hd
  rw [hd.deriv]
  exact div_pos hn (sq_pos_of_pos (unitChoquardRadialProfile_pos r))

/-- Positive initial data propagate to every radius for the homogeneous flux equation. -/
theorem radialHomogeneous_positive_of_initial (v : ℝ → ℝ) (hv : ContDiff ℝ ∞ v)
    (hflux : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv v t)
      (r ^ 2 * ((1 - (unitChoquardPotential (r • axis 2)).re) * v r +
        radialHomogeneousVolterraTerm unitChoquardRadialProfile v r)) r)
    (hzero : 0 < v 0) : ∀ r : ℝ, 0 ≤ r → 0 < v r := by
  intro R hR
  by_contra hbad
  have hbadR : v R ≤ 0 := le_of_not_gt hbad
  let S : Set ℝ := Icc 0 R ∩ {r | v r ≤ 0}
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_le hv.continuous continuous_const)
  obtain ⟨t, ht, hmin⟩ := hS.exists_isMinOn ⟨R, ⟨⟨hR, le_rfl⟩, hbadR⟩⟩ continuous_id.continuousOn
  have htp : 0 < t := by
    by_contra hn
    have he : t = 0 := le_antisymm (le_of_not_gt hn) ht.1.1
    have hh := ht.2
    rw [he] at hh
    exact (not_le_of_gt hzero) hh
  have hpre : ∀ s ∈ Ico 0 t, 0 < v s := by
    intro s hs
    by_contra hh
    have hsS : s ∈ S := ⟨⟨hs.1, hs.2.le.trans ht.1.2⟩, le_of_not_gt hh⟩
    exact (not_le_of_gt hs.2) (hmin hsS)
  have hratio : StrictMonoOn (fun r => v r / unitChoquardRadialProfile r) (Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 t)
      (hv.continuous.continuousOn.div unitChoquardRadialProfile_continuous.continuousOn
        (fun s hs => (unitChoquardRadialProfile_pos s).ne'))
    intro s hs
    have hs' : s ∈ Ioo 0 t := by simpa only [interior_Icc] using hs
    exact homogeneous_ratio_deriv_pos v hv hflux hs'.1
      (fun z hz => hpre z ⟨hz.1.le, hz.2.trans hs'.2⟩)
  have hh := hratio (show (0 : ℝ) ∈ Icc 0 t from ⟨le_rfl, htp.le⟩)
    (show t ∈ Icc 0 t from ⟨htp.le, le_rfl⟩) htp
  have hrat0 : 0 < v 0 / unitChoquardRadialProfile 0 :=
    div_pos hzero (unitChoquardRadialProfile_pos 0)
  have htpos : 0 < v t := by
    have hp := mul_pos (hrat0.trans hh) (unitChoquardRadialProfile_pos t)
    rw [div_mul_cancel₀ _ (unitChoquardRadialProfile_pos t).ne'] at hp
    exact hp
  exact (not_le_of_gt htpos) ht.2

end StrongCoupling.Pekar

end
