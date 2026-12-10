module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Regularity
public import StrongCoupling.Classical.Hessian.Radial.Decay
public import StrongCoupling.Classical.Hessian.Radial.RankOne

/-!
# A moment identity for the dilation derivative
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter Set
open scoped ContDiff Interval Topology
namespace StrongCoupling.Pekar

def unitDilationRadialProfile (r : ℝ) : ℝ :=
  2 * unitChoquardRadialProfile r + r * deriv unitChoquardRadialProfile r

private lemma unit_square_density_ae :
    electronDensity unitChoquard =ᵐ[volume]
      (fun x => unitChoquardRadialProfile ‖x‖ ^ 2) := by
  filter_upwards [unitChoquard_zeroth_ae] with x hx
  change ‖unitChoquard.val (MultiIndex.zero 1) x‖ ^ 2 = _
  rw [hx, unitChoquardRepresentative_radial_profile, Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma unitChoquardRadial_square_memLp_one :
    MemLp (fun x : ℝ³ => unitChoquardRadialProfile ‖x‖ ^ 2) 1 volume :=
  (memLp_congr_ae unit_square_density_ae).mp (memLp_electronDensity_one unitChoquard)

lemma unitChoquardRadial_square_memLp_three :
    MemLp (fun x : ℝ³ => unitChoquardRadialProfile ‖x‖ ^ 2) 3 volume :=
  (memLp_congr_ae unit_square_density_ae).mp (memLp_electronDensity_three unitChoquard)

lemma unitChoquard_first_square_integrable :
    IntegrableOn (fun r : ℝ => r * unitChoquardRadialProfile r ^ 2) (Ioi 0) volume :=
  newton_radial_first_integrable (unitChoquardRadialProfile_continuous.pow 2).measurable
    (fun _r _hr => sq_nonneg _) unitChoquardRadial_square_memLp_one
      unitChoquardRadial_square_memLp_three

lemma unitChoquardPotential_zero_moment :
    (unitChoquardPotential 0).re = 4 * Real.pi *
      ∫ r in Ioi (0 : ℝ), r * unitChoquardRadialProfile r ^ 2 := by
  have hden : (fun y : ℝ³ => (‖unitChoquardRepresentative y‖ ^ 2 : ℂ)) =
      (fun y => ((unitChoquardRadialProfile ‖y‖ ^ 2 : ℝ) : ℂ)) := by
    funext y
    rw [unitChoquardRepresentative_radial_profile]
    rw [Complex.norm_real, Real.norm_eq_abs]
    simpa only [Complex.ofReal_pow] using
      congrArg (fun z : ℝ => (z : ℂ)) (sq_abs (unitChoquardRadialProfile ‖y‖))
  unfold unitChoquardPotential
  rw [hden]
  have hz := coulombPotential_radial_zero (fun r => unitChoquardRadialProfile r ^ 2)
    unitChoquardRadial_square_memLp_one unitChoquardRadial_square_memLp_three
  simpa only [Complex.ofReal_re] using congrArg Complex.re hz

/-- The signed r²qq' moment is absolutely integrable and equals −∫r q².
The auxiliary primitive has nonnegative derivative, so no unjustified
absolute integrability is assumed in the improper FTC. -/
lemma unitChoquard_radial_derivative_moment :
    IntegrableOn (fun r : ℝ => r ^ 2 * unitChoquardRadialProfile r *
      deriv unitChoquardRadialProfile r) (Ioi 0) volume ∧
    (∫ r in Ioi (0 : ℝ), r ^ 2 * unitChoquardRadialProfile r *
      deriv unitChoquardRadialProfile r) =
      -(∫ r in Ioi (0 : ℝ), r * unitChoquardRadialProfile r ^ 2) := by
  let q := unitChoquardRadialProfile
  let J : ℝ → ℝ := fun r => r ^ 2 * q r * deriv q r
  let F : ℝ → ℝ := fun r => r * q r ^ 2
  let I : ℝ := ∫ r in Ioi (0 : ℝ), F r
  let A : ℝ → ℝ := fun r => -(r ^ 2 * q r ^ 2) + 2 * ∫ s in (0 : ℝ)..r, F s
  have hq := unitChoquardRadialProfile_contDiff
  have hFc : Continuous F := continuous_id.mul (hq.continuous.pow 2)
  have hAd (r : ℝ) : HasDerivAt A (-2 * J r) r := by
    have hqd := ((hq.differentiable (by simp)) r).hasDerivAt
    have hprim : HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..t, F s) (F r) r :=
      intervalIntegral.integral_hasDerivAt_right (hFc.intervalIntegrable _ _)
        hFc.aestronglyMeasurable.stronglyMeasurableAtFilter hFc.continuousAt
    have hd := (((hasDerivAt_id r).pow 2).mul (hqd.pow 2)).neg.add (hprim.const_mul 2)
    convert hd using 1
    · funext t
      simp only [A, q, Pi.add_apply, Pi.neg_apply, Pi.mul_apply, Pi.pow_apply, id_eq]
    · simp only [F, J, q, Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
      ring
  have hpos (r : ℝ) (hr : r ∈ Ioi 0) : 0 ≤ -2 * J r := by
    have hn : J r ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (sq_nonneg r) (unitChoquardRadialProfile_pos r).le)
      (unitChoquardRadialProfile_deriv_neg hr).le
    linarith
  have hprimlim : Tendsto (fun r : ℝ => ∫ s in (0 : ℝ)..r, F s) atTop (𝓝 I) :=
    intervalIntegral_tendsto_integral_Ioi 0 unitChoquard_first_square_integrable tendsto_id
  have hAlim : Tendsto A atTop (𝓝 (2 * I)) := by
    have h := (unitChoquardRadialProfile_polynomial_sq_tendsto 2).neg.add (hprimlim.const_mul 2)
    simpa only [neg_zero, zero_add] using h
  have hAi := integrableOn_Ioi_deriv_of_nonneg' (fun r hr => hAd r) hpos hAlim
  have hAe := integral_Ioi_of_hasDerivAt_of_nonneg' (fun r hr => hAd r) hpos hAlim
  have hA0 : A 0 = 0 := by simp [A]
  rw [hA0, sub_zero] at hAe
  have hJi : IntegrableOn J (Ioi 0) volume := by
    apply (hAi.const_mul (-1 / 2 : ℝ)).congr
    exact Eventually.of_forall (fun r => by ring)
  have hJe : (∫ r in Ioi (0 : ℝ), J r) = -I := by
    have he := integral_const_mul (-2 : ℝ) J (μ := (volume : Measure ℝ).restrict (Ioi 0))
    rw [he] at hAe
    linarith
  exact ⟨hJi, hJe⟩

/-- The dilation derivative R has moment σ(R) = V(0). -/
theorem unitDilationRadialProfile_sigma :
    IntegrableOn (fun r : ℝ => r * unitChoquardRadialProfile r * unitDilationRadialProfile r)
      (Ioi 0) volume ∧
    radialHomogeneousSigma unitDilationRadialProfile = (unitChoquardPotential 0).re := by
  obtain ⟨hJi, hJe⟩ := unitChoquard_radial_derivative_moment
  have hi := (unitChoquard_first_square_integrable.const_mul 2).add hJi
  have hfun : (fun r : ℝ => 2 * (r * unitChoquardRadialProfile r ^ 2) +
      r ^ 2 * unitChoquardRadialProfile r * deriv unitChoquardRadialProfile r) =
      (fun r => r * unitChoquardRadialProfile r * unitDilationRadialProfile r) := by
    funext r
    unfold unitDilationRadialProfile
    ring
  refine ⟨?_, ?_⟩
  · exact hi.congr (Eventually.of_forall (congrFun hfun))
  unfold radialHomogeneousSigma
  rw [← hfun, integral_add (unitChoquard_first_square_integrable.const_mul 2) hJi,
    integral_const_mul, hJe, unitChoquardPotential_zero_moment]
  ring

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped Interval ContDiff
namespace StrongCoupling.Pekar

lemma unitDilationRadialProfile_contDiff : ContDiff ℝ ∞ unitDilationRadialProfile :=
  (contDiff_const.mul unitChoquardRadialProfile_contDiff).add
    (contDiff_id.mul (contDiff_infty_iff_deriv.mp unitChoquardRadialProfile_contDiff).2)

/-- At m=1 and m=2 these are exactly the finite moments entering Newton's
formula for C(QR). -/
theorem unitDilationRadialProfile_finite_moment (m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ s in (0 : ℝ)..r, s ^ m * unitChoquardRadialProfile s * unitDilationRadialProfile s) =
      r ^ (m + 1) * unitChoquardRadialProfile r ^ 2 / 2 +
        (3 - (m : ℝ)) / 2 * ∫ s in (0 : ℝ)..r, s ^ m * unitChoquardRadialProfile s ^ 2 := by
  let q := unitChoquardRadialProfile
  let R := unitDilationRadialProfile
  let F : ℝ → ℝ := fun s => s ^ (m + 1) * q s ^ 2
  let A : ℝ → ℝ := fun s => s ^ m * q s * R s
  let B : ℝ → ℝ := fun s => s ^ m * q s ^ 2
  have hq := unitChoquardRadialProfile_contDiff
  have hAc : Continuous A := ((continuous_id.pow m).mul hq.continuous).mul
    unitDilationRadialProfile_contDiff.continuous
  have hBc : Continuous B := (continuous_id.pow m).mul (hq.continuous.pow 2)
  have hFc : Continuous F := (continuous_id.pow (m + 1)).mul (hq.continuous.pow 2)
  have hd (s : ℝ) : HasDerivAt F (2 * A s + ((m : ℝ) - 3) * B s) s := by
    have hqd := ((hq.differentiable (by simp)) s).hasDerivAt
    have h := ((hasDerivAt_id s).pow (m + 1)).mul (hqd.pow 2)
    convert h using 1
    · funext t
      simp only [F, q, Pi.mul_apply, Pi.pow_apply, id_eq]
    · simp only [A, B, R, q, unitDilationRadialProfile, Pi.pow_apply, id_eq, Nat.add_sub_cancel,
        Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, mul_one, pow_succ]
      ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hFc.continuousOn
    (fun s hs => hd s)
    (((hAc.const_mul 2).add (hBc.const_mul ((m : ℝ) - 3))).intervalIntegrable 0 r)
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero] at hi
  have hsum := intervalIntegral.integral_add
    ((hAc.const_mul 2).intervalIntegrable (μ := (volume : Measure ℝ)) 0 r)
    ((hBc.const_mul ((m : ℝ) - 3)).intervalIntegrable (μ := (volume : Measure ℝ)) 0 r)
  rw [hsum, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hi
  change (∫ s in (0 : ℝ)..r, A s) = F r / 2 +
    (3 - (m : ℝ)) / 2 * ∫ s in (0 : ℝ)..r, B s
  linarith

end StrongCoupling.Pekar

end
