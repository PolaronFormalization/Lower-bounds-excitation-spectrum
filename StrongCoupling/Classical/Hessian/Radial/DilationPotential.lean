module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Regularity
public import StrongCoupling.Classical.Hessian.Radial.DilationDomain
public import StrongCoupling.Classical.Hessian.Radial.DilationMoment

/-!
# Coulomb potential of the dilation derivative and the central potential gap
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
open scoped Interval ContDiff
namespace StrongCoupling.Pekar

def unitChoquardRadialPotential (r : ℝ) : ℝ :=
  (unitChoquardPotential (r • axis 2)).re

private lemma unit_potential_density : unitChoquardPotential =
    coulombPotential (fun y => ((unitChoquardRadialProfile ‖y‖ ^ 2 : ℝ) : ℂ)) := by
  unfold unitChoquardPotential
  apply congrArg coulombPotential
  funext y
  rw [unitChoquardRepresentative_radial_profile, Complex.norm_real, Real.norm_eq_abs]
  simpa only [Complex.ofReal_pow] using
    congrArg (fun z : ℝ => (z : ℂ)) (sq_abs (unitChoquardRadialProfile ‖y‖))

lemma unitChoquardRadialPotential_hasDerivAt {r : ℝ} (hr : 0 < r) :
    HasDerivAt unitChoquardRadialPotential
      (-(4 * Real.pi) * (∫ s in (0 : ℝ)..r, s ^ 2 * unitChoquardRadialProfile s ^ 2) / r ^ 2) r := by
  have he : unitChoquardRadialPotential = fun t =>
      (coulombPotential (fun y => ((unitChoquardRadialProfile ‖y‖ ^ 2 : ℝ) : ℂ))
        (t • axis 2)).re := by
    funext t
    rw [unitChoquardRadialPotential, unit_potential_density]
  rw [he]
  exact coulombPotential_radial_hasDerivAt (unitChoquardRadialProfile_continuous.pow 2)
    (fun s hs => sq_nonneg _) unitChoquardRadial_square_memLp_one
      unitChoquardRadial_square_memLp_three hr

private lemma dilation_cross_ae : crossDensity unitChoquard unitDilationSobolev =ᵐ[volume]
    (fun x => unitChoquardRadialProfile ‖x‖ * unitDilationRadialProfile ‖x‖) := by
  filter_upwards [unitChoquard_zeroth_ae, unitDilationSobolev_radial_ae] with x hx hy
  change (star (unitChoquard.val (MultiIndex.zero 1) x) *
    unitDilationSobolev.val (MultiIndex.zero 1) x).re = _
  rw [hx, hy, unitChoquardRepresentative_radial_profile]
  have hs : star (unitChoquardRadialProfile ‖x‖ : ℂ) =
      (unitChoquardRadialProfile ‖x‖ : ℂ) := by
    simp only [Complex.star_def, Complex.conj_ofReal]
  rw [hs, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma unitDilation_density_memLp_one :
    MemLp (fun x : ℝ³ => unitChoquardRadialProfile ‖x‖ *
      unitDilationRadialProfile ‖x‖) 1 volume :=
  (memLp_congr_ae dilation_cross_ae).mp
    (crossDensity_memLp_one unitChoquard unitDilationSobolev)

lemma unitDilation_density_memLp_three :
    MemLp (fun x : ℝ³ => unitChoquardRadialProfile ‖x‖ *
      unitDilationRadialProfile ‖x‖) 3 volume :=
  (memLp_congr_ae dilation_cross_ae).mp
    (crossDensity_memLp_three unitChoquard unitDilationSobolev)

private lemma finite_kernel_integral (ρ : ℝ → ℝ) (hρ : Continuous ρ) (r : ℝ) :
    (∫ s in (0 : ℝ)..r, radialVolterraKernel r s * ρ s) =
      (∫ s in (0 : ℝ)..r, s * ρ s) - (∫ s in (0 : ℝ)..r, s ^ 2 * ρ s) / r := by
  have h₁ : IntervalIntegrable (fun s : ℝ => s * ρ s) volume 0 r :=
    (continuous_id.mul hρ).intervalIntegrable 0 r
  have h₂ : IntervalIntegrable (fun s : ℝ => s ^ 2 * ρ s / r) volume 0 r :=
    (((continuous_id.pow 2).mul hρ).div_const r).intervalIntegrable 0 r
  calc
    _ = ∫ s in (0 : ℝ)..r, (s * ρ s - s ^ 2 * ρ s / r) := by
      apply intervalIntegral.integral_congr
      intro s hs
      unfold radialVolterraKernel
      ring
    _ = _ := by rw [intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_div]

/-- Exact radial C(QR)=V+(r/2)V', with all signed Coulomb integrals justified
by the R∈H¹ construction. -/
theorem unitDilation_coulomb_radial {r : ℝ} (hr : 0 < r) :
    (coulombPotential (fun y => ((unitChoquardRadialProfile ‖y‖ *
      unitDilationRadialProfile ‖y‖ : ℝ) : ℂ)) (r • axis 2)).re =
      unitChoquardRadialPotential r + r / 2 * deriv unitChoquardRadialPotential r := by
  let q := unitChoquardRadialProfile
  let R := unitDilationRadialProfile
  let ρ : ℝ → ℝ := fun s => q s * R s
  have hc : Continuous ρ := unitChoquardRadialProfile_continuous.mul
    unitDilationRadialProfile_contDiff.continuous
  have hdR := signed_radial_newton_drop ρ hc unitDilation_density_memLp_one
    unitDilation_density_memLp_three hr.le
  have hdq := signed_radial_newton_drop (fun s => q s ^ 2)
    (unitChoquardRadialProfile_continuous.pow 2)
    unitChoquardRadial_square_memLp_one unitChoquardRadial_square_memLp_three hr.le
  have hzeroR : (coulombPotential (fun y => (ρ ‖y‖ : ℂ)) 0).re =
      (unitChoquardPotential 0).re := by
    rw [coulombPotential_radial_zero ρ unitDilation_density_memLp_one
      unitDilation_density_memLp_three, Complex.ofReal_re]
    have he := unitDilationRadialProfile_sigma.2
    change 4 * Real.pi * (∫ s in Set.Ioi (0 : ℝ), s * q s * R s) = _ at he
    simpa only [ρ, mul_assoc] using he
  have hRreal := congrArg Complex.re hdR
  have hqreal := congrArg Complex.re hdq
  simp only [Complex.sub_re, Complex.ofReal_re] at hRreal hqreal
  rw [hzeroR] at hRreal
  rw [← unit_potential_density] at hqreal
  have hKR := finite_kernel_integral ρ hc r
  simp only [ρ, ← mul_assoc] at hKR
  have hKq := finite_kernel_integral (fun s => q s ^ 2)
    (unitChoquardRadialProfile_continuous.pow 2) r
  have h₁ := unitDilationRadialProfile_finite_moment 1 hr.le
  have h₂ := unitDilationRadialProfile_finite_moment 2 hr.le
  norm_num only [Nat.cast_ofNat, pow_one] at h₁ h₂
  rw [h₁, h₂] at hKR
  simp only [ρ, ← mul_assoc] at hRreal
  rw [hKR] at hRreal
  rw [hKq] at hqreal
  have hder := (unitChoquardRadialPotential_hasDerivAt hr).deriv
  change _ = unitChoquardRadialPotential r + r / 2 * deriv unitChoquardRadialPotential r
  rw [hder]
  change _ - unitChoquardRadialPotential r = _ at hqreal
  field_simp [hr.ne'] at hRreal hqreal ⊢
  have hRr := congrArg (fun z : ℝ => r * z) hRreal
  have hqr := congrArg (fun z : ℝ => r * z) hqreal
  nlinarith

end StrongCoupling.Pekar

end

section

open MeasureTheory
namespace StrongCoupling.Pekar

lemma unitChoquardPotential_zero_gt_one : 1 < (unitChoquardPotential 0).re := by
  let μ : ℝ := -3 * massEnergy 1
  have hμ : 0 < μ := by dsimp only [μ]; linarith [massEnergy_one_neg]
  have hraw := radialPotentialProfile_zero_gt_mu centeredRealMinimizer
    centeredRealMinimizer_mass centeredMinimizer_energy centeredRealMinimizer_nonneg_ae
  change μ < (eulerPotential centeredMinimizer
    ((0 : ℝ) • axis 2 + minimizerBarycenter centeredRealMinimizer)).re at hraw
  simp only [zero_smul, centeredRealMinimizer_barycenter, add_zero] at hraw
  have hconst : (-3 * (massEnergy 1 : ℂ))⁻¹ = ((μ⁻¹ : ℝ) : ℂ) := by
    dsimp only [μ]
    push_cast
    rfl
  have he := unitChoquardPotential_eq (0 : ℝ³)
  rw [hconst] at he
  have hr := congrArg Complex.re he
  simp only [smul_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hr
  rw [hr]
  have hh := mul_lt_mul_of_pos_left hraw (inv_pos.mpr hμ)
  simpa only [inv_mul_cancel₀ hμ.ne'] using hh

end StrongCoupling.Pekar

end
