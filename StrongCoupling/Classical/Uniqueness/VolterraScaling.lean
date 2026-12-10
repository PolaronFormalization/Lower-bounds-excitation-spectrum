module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.EllipticEquation
public import StrongCoupling.Analysis.Sobolev.EllipticRegularity
public import StrongCoupling.Analysis.Sobolev.EllipticTests
public import StrongCoupling.Classical.Uniqueness.VolterraKernel
public import StrongCoupling.Classical.Uniqueness.VolterraUniqueness

/-!
# Scaling and comparison of radial profiles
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
open scoped ContDiff Interval
namespace StrongCoupling.Pekar

def radialVolterraWronskian (p q : ℝ → ℝ) (r : ℝ) : ℝ :=
  r ^ 2 * (q r * deriv p r - deriv q r * p r)

lemma radialVolterraWronskian_hasDerivAt (p q : ℝ → ℝ)
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hpf : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv p t)
      (r ^ 2 * radialVolterraNonlinearity p r) r)
    (hqf : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv q t)
      (r ^ 2 * radialVolterraNonlinearity q r) r)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (radialVolterraWronskian p q)
      (r ^ 2 * p r * q r * (radialVolterraPotential p r - radialVolterraPotential q r)) r := by
  have hpd := ((hp.differentiable (by simp)) r).hasDerivAt
  have hqd := ((hq.differentiable (by simp)) r).hasDerivAt
  have hd := ((hpf r hr).mul hqd).sub ((hqf r hr).mul hpd)
  convert hd using 1
  · funext t
    change t ^ 2 * (q t * deriv p t - deriv q t * p t) =
      (t ^ 2 * deriv p t) * q t - (t ^ 2 * deriv q t) * p t
    ring
  · simp only [radialVolterraNonlinearity]
    ring

/-- Source Wronskian integral, including the literal zero boundary value. -/
theorem radialVolterraWronskian_eq_integral (p q : ℝ → ℝ)
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hpf : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv p t)
      (r ^ 2 * radialVolterraNonlinearity p r) r)
    (hqf : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv q t)
      (r ^ 2 * radialVolterraNonlinearity q r) r)
    {r : ℝ} (hr : 0 ≤ r) :
    radialVolterraWronskian p q r = ∫ s in (0 : ℝ)..r,
      s ^ 2 * p s * q s * (radialVolterraPotential p s - radialVolterraPotential q s) := by
  have hpd : Continuous (deriv p) := hp.continuous_deriv (by simp)
  have hqd : Continuous (deriv q) := hq.continuous_deriv (by simp)
  have hH : Continuous (radialVolterraWronskian p q) :=
    (continuous_id.pow 2).mul ((hq.continuous.mul hpd).sub (hqd.mul hp.continuous))
  have hF : ContinuousOn (fun s : ℝ => s ^ 2 * p s * q s *
      (radialVolterraPotential p s - radialVolterraPotential q s)) (Ici 0) :=
    (((continuous_id.pow 2).mul hp.continuous).mul hq.continuous).continuousOn.mul
      ((radialVolterraPotential_continuousOn p hp.continuous).sub
        (radialVolterraPotential_continuousOn q hq.continuous))
  have hI : IntervalIntegrable (fun s : ℝ => s ^ 2 * p s * q s *
      (radialVolterraPotential p s - radialVolterraPotential q s)) volume 0 r :=
    ContinuousOn.intervalIntegrable_of_Icc hr (hF.mono (fun s hs => hs.1))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hH.continuousOn
    (fun s hs => radialVolterraWronskian_hasDerivAt p q hp hq hpf hqf hs.1) hI
  simpa only [radialVolterraWronskian, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, sub_zero]
    using he.symm

/-- A strictly ordered positive prefix has a strictly positive Wronskian. -/
theorem radialVolterraWronskian_pos_of_prefix (p q : ℝ → ℝ)
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hpf : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv p t)
      (r ^ 2 * radialVolterraNonlinearity p r) r)
    (hqf : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv q t)
      (r ^ 2 * radialVolterraNonlinearity q r) r)
    {r : ℝ} (hr : 0 < r) (hpre : ∀ s ∈ Ioo 0 r, 0 < q s ∧ q s < p s) :
    0 < radialVolterraWronskian p q r := by
  rw [radialVolterraWronskian_eq_integral p q hp hq hpf hqf hr.le]
  have hF : ContinuousOn (fun s : ℝ => s ^ 2 * p s * q s *
      (radialVolterraPotential p s - radialVolterraPotential q s)) (Ici 0) :=
    (((continuous_id.pow 2).mul hp.continuous).mul hq.continuous).continuousOn.mul
      ((radialVolterraPotential_continuousOn p hp.continuous).sub
        (radialVolterraPotential_continuousOn q hq.continuous))
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
    (ContinuousOn.intervalIntegrable_of_Icc hr.le (hF.mono (fun s hs => hs.1)))
  · intro s hs
    have hpq := hpre s hs
    have hW := radialVolterraPotential_lt p q hp.continuous hq.continuous hs.1
      (fun t ht => hpre t ⟨ht.1, ht.2.trans hs.2⟩)
    exact mul_pos (mul_pos (mul_pos (sq_pos_of_pos hs.1) (hpq.1.trans hpq.2)) hpq.1)
      (sub_pos.mpr hW)
  · exact hr

end StrongCoupling.Pekar

end

section

open MeasureTheory Set
open scoped Interval
namespace StrongCoupling.Pekar

/-- The Volterra potential of an amplitude and radius rescaling. -/
theorem radialVolterraPotential_scale (q : ℝ → ℝ) (A t r : ℝ)
    (ht : 0 < t) (hr : 0 < r) :
    radialVolterraPotential (fun s => A * q (t * s)) r =
      (A ^ 2 / t ^ 2) * radialVolterraPotential q (t * r) := by
  let F : ℝ → ℝ := fun s => radialVolterraKernel (t * r) s * q s ^ 2
  have hk (s : ℝ) : radialVolterraKernel r s * (A * q (t * s)) ^ 2 =
      (A ^ 2 / t) * F (t * s) := by
    dsimp [F, radialVolterraKernel]
    field_simp [ht.ne', hr.ne']

  have hsub : (∫ s in (0 : ℝ)..r, radialVolterraKernel r s * (A * q (t * s)) ^ 2) =
      ∫ s in (0 : ℝ)..r, (A ^ 2 / t) * F (t * s) := by
    apply intervalIntegral.integral_congr
    intro s _
    exact hk s
  have hchange := intervalIntegral.integral_comp_mul_left
    (f := F) (a := (0 : ℝ)) (b := r) (c := t) ht.ne'
  simp only [mul_zero] at hchange
  unfold radialVolterraPotential
  rw [hsub, intervalIntegral.integral_const_mul, hchange]
  simp only [smul_eq_mul]
  field_simp [ht.ne']
  ring

theorem radialVolterraPotential_scale_nonneg (q : ℝ → ℝ) (A t r : ℝ)
    (ht : 0 < t) (hr : 0 ≤ r) :
    radialVolterraPotential (fun s => A * q (t * s)) r =
      (A ^ 2 / t ^ 2) * radialVolterraPotential q (t * r) := by
  rcases hr.eq_or_lt with hzero | hpos
  · subst r
    simp [radialVolterraPotential_zero]
  · exact radialVolterraPotential_scale q A t r ht hpos

end StrongCoupling.Pekar

end

section

open Set
open scoped ContDiff
namespace StrongCoupling.Pekar

private lemma ratio_deriv_pos_of_prefix (p q : ℝ → ℝ)
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hpf : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv p t)
      (r ^ 2 * radialVolterraNonlinearity p r) r)
    (hqf : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv q t)
      (r ^ 2 * radialVolterraNonlinearity q r) r)
    {r : ℝ} (hr : 0 < r) (hqr : 0 < q r)
    (hpre : ∀ s ∈ Ioo 0 r, 0 < q s ∧ q s < p s) :
    0 < deriv (fun s : ℝ => p s / q s) r := by
  have hH := radialVolterraWronskian_pos_of_prefix p q hp hq hpf hqf hr hpre
  have hn : 0 < deriv p r * q r - p r * deriv q r := by
    apply (mul_pos_iff_of_pos_left (sq_pos_of_pos hr)).mp
    convert hH using 1
    unfold radialVolterraWronskian
    ring
  have hd := (((hp.differentiable (by simp)) r).hasDerivAt).div
    (((hq.differentiable (by simp)) r).hasDerivAt) hqr.ne'
  change HasDerivAt (fun s : ℝ => p s / q s) _ r at hd
  rw [hd.deriv]
  exact div_pos hn (sq_pos_of_pos hqr)

/-- Different positive initial values strictly order the regular
solutions at every nonnegative radius. -/
theorem radialVolterra_strict_comparison (p q : ℝ → ℝ)
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hpf : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv p t)
      (r ^ 2 * radialVolterraNonlinearity p r) r)
    (hqf : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv q t)
      (r ^ 2 * radialVolterraNonlinearity q r) r)
    (hqpos : ∀ r : ℝ, 0 ≤ r → 0 < q r) (hzero : q 0 < p 0) :
    ∀ r : ℝ, 0 ≤ r → q r < p r := by
  intro R hR
  by_contra hbad
  have hbadR : p R ≤ q R := le_of_not_gt hbad
  let S : Set ℝ := Icc 0 R ∩ {r | p r ≤ q r}
  have hS : IsCompact S := isCompact_Icc.inter_right
    (isClosed_le hp.continuous hq.continuous)
  have hSne : S.Nonempty := ⟨R, ⟨⟨hR, le_rfl⟩, hbadR⟩⟩
  obtain ⟨t, ht, hmin⟩ := hS.exists_isMinOn hSne continuous_id.continuousOn
  have ht0 : 0 ≤ t := ht.1.1
  have htp : 0 < t := by
    by_contra hn
    have he : t = 0 := le_antisymm (le_of_not_gt hn) ht0
    have hh := ht.2
    rw [he] at hh
    exact (not_le_of_gt hzero) hh
  have hpre : ∀ s ∈ Ico 0 t, q s < p s := by
    intro s hs
    by_contra hh
    have hsS : s ∈ S := ⟨⟨hs.1, hs.2.le.trans ht.1.2⟩, le_of_not_gt hh⟩
    exact (not_le_of_gt hs.2) (hmin hsS)
  have hratio : StrictMonoOn (fun r : ℝ => p r / q r) (Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 t)
      (hp.continuous.continuousOn.div hq.continuous.continuousOn
        (fun s hs => (hqpos s hs.1).ne'))
    intro s hs
    have hs' : s ∈ Ioo 0 t := by simpa only [interior_Icc] using hs
    apply ratio_deriv_pos_of_prefix p q hp hq hpf hqf hs'.1 (hqpos s hs'.1.le)
    intro z hz
    exact ⟨hqpos z hz.1.le, hpre z ⟨hz.1.le, hz.2.trans hs'.2⟩⟩
  have hr := hratio (show (0 : ℝ) ∈ Icc 0 t from ⟨le_rfl, htp.le⟩)
    (show t ∈ Icc 0 t from ⟨htp.le, le_rfl⟩) htp
  have hrat0 : 1 < p 0 / q 0 := (one_lt_div (hqpos 0 le_rfl)).mpr hzero
  have hqt : q t < p t := (one_lt_div (hqpos t ht0)).mp (hrat0.trans hr)
  exact (not_le_of_gt hqt) ht.2

/-- Strict solution ordering gives strict ordering of the potentials. -/
theorem radialVolterra_potential_strict_comparison (p q : ℝ → ℝ)
    (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hpf : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv p t)
      (r ^ 2 * radialVolterraNonlinearity p r) r)
    (hqf : ∀ r : ℝ, 0 < r → HasDerivAt (fun t : ℝ => t ^ 2 * deriv q t)
      (r ^ 2 * radialVolterraNonlinearity q r) r)
    (hqpos : ∀ r : ℝ, 0 ≤ r → 0 < q r) (hzero : q 0 < p 0)
    {r : ℝ} (hr : 0 < r) : radialVolterraPotential q r < radialVolterraPotential p r := by
  apply radialVolterraPotential_lt p q hp.continuous hq.continuous hr
  intro s hs
  exact ⟨hqpos s hs.1.le, radialVolterra_strict_comparison p q hp hq hpf hqf hqpos hzero s hs.1.le⟩

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter Set
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

lemma weakLaplacianEquation_cross_inner (μ : ℝ)
    (u v f g : L²₃)
    (hu : WeakLaplacianEquation μ u f) (hv : WeakLaplacianEquation μ v g) :
    ⟪f, v⟫_ℂ = ⟪u, g⟫_ℂ := by
  have huf := weakLaplacianEquation_fourier_ae μ u f hu
  have hvg := weakLaplacianEquation_fourier_ae μ v g hv
  rw [← (physicalFourier ℝ³ ℂ).inner_map_map f v,
    ← (physicalFourier ℝ³ ℂ).inner_map_map u g, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [huf, hvg] with k hk hl
  rw [← hk, ← hl]
  change ⟪((‖k‖ ^ 2 + μ : ℝ) : ℂ) • (physicalFourier ℝ³ ℂ) u k,
      (physicalFourier ℝ³ ℂ) v k⟫_ℂ =
    ⟪(physicalFourier ℝ³ ℂ) u k,
      ((‖k‖ ^ 2 + μ : ℝ) : ℂ) • (physicalFourier ℝ³ ℂ) v k⟫_ℂ
  exact (inner_smul_real_left _ _ _).trans (inner_smul_real_right _ _ _).symm

/-- Two strictly positive ordinary representatives cannot solve weak
elliptic equations with strictly ordered bounded-potential source terms.
The sources here are genuine L² classes and the product integral is derived
from their inner products. Later applications must supply both weak PDEs. -/
theorem radialVolterra_cross_testing_contradiction
    (u v f g : L²₃) (P Q A B : ℝ³ → ℝ)
    (hu : WeakLaplacianEquation 1 u f) (hv : WeakLaplacianEquation 1 v g)
    (hP : u =ᵐ[volume] fun x => (P x : ℂ))
    (hQ : v =ᵐ[volume] fun x => (Q x : ℂ))
    (hf : f =ᵐ[volume] fun x => (((2 - A x) * P x : ℝ) : ℂ))
    (hg : g =ᵐ[volume] fun x => (((2 - B x) * Q x : ℝ) : ℂ))
    (hPpos : ∀ x, 0 < P x) (hQpos : ∀ x, 0 < Q x)
    (hAB : ∀ x : ℝ³, x ≠ 0 → B x < A x) : False := by
  let F : ℝ³ → ℝ := fun x => (A x - B x) * P x * Q x
  let H : ℝ³ → ℂ := fun x =>
    ⟪u x, g x⟫_ℂ - ⟪f x, v x⟫_ℂ
  have hHi : Integrable H (volume : Measure ℝ³) :=
    (L2.integrable_inner (𝕜 := ℂ) u g).sub (L2.integrable_inner (𝕜 := ℂ) f v)
  have he : (fun x => (H x).re) =ᵐ[volume] F := by
    filter_upwards [hP, hQ, hf, hg] with x hx hy hfx hgx
    dsimp only [H, F]
    rw [hx, hy, hfx, hgx]
    simp only [RCLike.inner_apply', Complex.conj_ofReal,
      ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re]
    ring
  have hFi : Integrable F (volume : Measure ℝ³) := by
    have hr := hHi.re
    change Integrable (fun x : ℝ³ => (H x).re) volume at hr
    exact hr.congr he
  have hcross := weakLaplacianEquation_cross_inner 1 u v f g hu hv
  have hz : (∫ x, H x) = 0 := by
    dsimp only [H]
    rw [integral_sub (L2.integrable_inner (𝕜 := ℂ) u g)
      (L2.integrable_inner (𝕜 := ℂ) f v), ← L2.inner_def, ← L2.inner_def, hcross, sub_self]
  have hzR : (∫ x, F x) = 0 := by
    have hir := integral_re hHi
    change (∫ x, (H x).re) = (∫ x, H x).re at hir
    rw [← integral_congr_ae he, hir, hz]
    rfl
  have hp : ∀ᵐ x ∂(volume : Measure ℝ³), 0 < F x := by
    filter_upwards [ae_iff.mpr (show volume {x : ℝ³ | ¬ x ≠ 0} = 0 by simp)] with x hx
    exact mul_pos (mul_pos (sub_pos.mpr (hAB x hx)) (hPpos x)) (hQpos x)
  have hs : Function.support F =ᵐ[(volume : Measure ℝ³)] univ := by
    filter_upwards [hp] with x hx
    simp only [Function.mem_support, mem_univ, iff_true]
    exact ne_of_gt hx
  have hpos : 0 < ∫ x, F x := by
    apply (integral_pos_iff_support_of_nonneg_ae (hp.mono (fun _ h => h.le)) hFi).mpr
    rw [measure_congr hs]
    exact isOpen_univ.measure_pos (volume : Measure ℝ³) univ_nonempty
  linarith

end StrongCoupling.Pekar

end
