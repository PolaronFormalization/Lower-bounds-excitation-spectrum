module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Analysis.Sobolev.Regularity
public import StrongCoupling.Classical.Hessian.Radial.DilationPotential

/-!
# Weak and pointwise equations for the infinitesimal dilation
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
open scoped ContDiff Topology
namespace StrongCoupling.Pekar

lemma unitDilationRadialProfile_deriv (r : ℝ) :
    deriv unitDilationRadialProfile r = 3 * deriv unitChoquardRadialProfile r +
      r * deriv (deriv unitChoquardRadialProfile) r := by
  have hq := unitChoquardRadialProfile_contDiff
  have hq' := (contDiff_infty_iff_deriv.mp hq).2
  have hd := ((((hq.differentiable (by simp)) r).hasDerivAt).const_mul 2).add
    ((hasDerivAt_id r).mul (((hq'.differentiable (by simp)) r).hasDerivAt))
  have he : (fun t : ℝ => 2 * unitChoquardRadialProfile t + t * deriv unitChoquardRadialProfile t) =
      unitDilationRadialProfile := rfl
  change HasDerivAt (fun t : ℝ => 2 * unitChoquardRadialProfile t +
    t * deriv unitChoquardRadialProfile t) _ r at hd
  rw [he] at hd
  rw [hd.deriv]
  simp only [id_eq, one_mul]
  ring

lemma unitDilationRadialProfile_second_deriv (r : ℝ) :
    deriv (deriv unitDilationRadialProfile) r =
      4 * deriv (deriv unitChoquardRadialProfile) r +
        r * deriv (deriv (deriv unitChoquardRadialProfile)) r := by
  have hq' := (contDiff_infty_iff_deriv.mp unitChoquardRadialProfile_contDiff).2
  have hq'' := (contDiff_infty_iff_deriv.mp hq').2
  have he : deriv unitDilationRadialProfile = fun t =>
      3 * deriv unitChoquardRadialProfile t +
        t * deriv (deriv unitChoquardRadialProfile) t :=
    funext unitDilationRadialProfile_deriv
  rw [he]
  have hd := ((((hq'.differentiable (by simp)) r).hasDerivAt).const_mul 3).add
    ((hasDerivAt_id r).mul (((hq''.differentiable (by simp)) r).hasDerivAt))
  change HasDerivAt (fun t : ℝ => 3 * deriv unitChoquardRadialProfile t +
    t * deriv (deriv unitChoquardRadialProfile) t) _ r at hd
  rw [hd.deriv]
  simp only [id_eq, one_mul]
  ring

/-- The differentiated radial ground state equation at r > 0. -/
lemma unitChoquardRadialProfile_differentiated_equation {r : ℝ} (hr : 0 < r) :
    deriv (deriv (deriv unitChoquardRadialProfile)) r +
      2 / r * deriv (deriv unitChoquardRadialProfile) r -
      2 / r ^ 2 * deriv unitChoquardRadialProfile r =
      (1 - unitChoquardRadialPotential r) * deriv unitChoquardRadialProfile r -
        deriv unitChoquardRadialPotential r * unitChoquardRadialProfile r := by
  let q := unitChoquardRadialProfile
  let V := unitChoquardRadialPotential
  have hq := unitChoquardRadialProfile_contDiff
  have hq' := (contDiff_infty_iff_deriv.mp hq).2
  have hq'' := (contDiff_infty_iff_deriv.mp hq').2
  have hi : HasDerivAt (fun s : ℝ => 2 / s) (-2 / r ^ 2) r := by
    have h := (hasDerivAt_const r (2 : ℝ)).div (hasDerivAt_id r) hr.ne'
    have hfun : ((fun _ : ℝ => (2 : ℝ)) / id) = (fun s : ℝ => 2 / s) := by
      funext s
      rfl
    rw [hfun] at h
    simpa only [id_eq, zero_mul, mul_one, zero_sub] using h
  have hleft : HasDerivAt (fun s : ℝ => deriv (deriv q) s + 2 / s * deriv q s)
      (deriv (deriv (deriv q)) r + 2 / r * deriv (deriv q) r -
        2 / r ^ 2 * deriv q r) r := by
    have hd := (((hq''.differentiable (by simp)) r).hasDerivAt).add
      (hi.mul (((hq'.differentiable (by simp)) r).hasDerivAt))
    convert hd using 1
    simp only [q]
    ring
  have hVd : HasDerivAt V (deriv V r) r :=
    (unitChoquardRadialPotential_hasDerivAt hr).differentiableAt.hasDerivAt
  have hright : HasDerivAt (fun s : ℝ => (1 - V s) * q s)
      ((1 - V r) * deriv q r - deriv V r * q r) r := by
    have hd := ((hasDerivAt_const r (1 : ℝ)).sub hVd).mul
      (((hq.differentiable (by simp)) r).hasDerivAt)
    convert hd using 1
    simp only [q, Pi.sub_apply]
    ring
  have he : (fun s : ℝ => deriv (deriv q) s + 2 / s * deriv q s) =ᶠ[𝓝 r]
      (fun s => (1 - V s) * q s) := by
    filter_upwards [lt_mem_nhds hr] with s hs
    exact unitChoquardRadialProfile_second_equation hs
  exact hleft.unique (hright.congr_of_eventuallyEq he)

/-- The radial linearized operator applied to the dilation response gives −2q. -/
theorem unitDilation_linearized_radial {r : ℝ} (hr : 0 < r) :
    -deriv (deriv unitDilationRadialProfile) r - 2 / r * deriv unitDilationRadialProfile r +
      (1 - unitChoquardRadialPotential r) * unitDilationRadialProfile r -
      2 * unitChoquardRadialProfile r *
        (coulombPotential (fun y => ((unitChoquardRadialProfile ‖y‖ *
          unitDilationRadialProfile ‖y‖ : ℝ) : ℂ)) (r • axis 2)).re =
      -2 * unitChoquardRadialProfile r := by
  let q := unitChoquardRadialProfile
  let V := unitChoquardRadialPotential
  have h₀ : deriv (deriv q) r + 2 / r * deriv q r - (1 - V r) * q r = 0 := by
    have h := unitChoquardRadialProfile_second_equation hr
    change deriv (deriv q) r + 2 / r * deriv q r = (1 - V r) * q r at h
    linarith
  have h₁ : deriv (deriv (deriv q)) r + 2 / r * deriv (deriv q) r - 2 / r ^ 2 * deriv q r -
      ((1 - V r) * deriv q r - deriv V r * q r) = 0 := by
    have h := unitChoquardRadialProfile_differentiated_equation hr
    change deriv (deriv (deriv q)) r + 2 / r * deriv (deriv q) r - 2 / r ^ 2 * deriv q r =
      (1 - V r) * deriv q r - deriv V r * q r at h
    linarith
  rw [unitDilationRadialProfile_second_deriv, unitDilationRadialProfile_deriv,
    unitDilation_coulomb_radial hr]
  change -(4 * deriv (deriv q) r + r * deriv (deriv (deriv q)) r) -
      2 / r * (3 * deriv q r + r * deriv (deriv q) r) +
      (1 - V r) * (2 * q r + r * deriv q r) -
      2 * q r * (V r + r / 2 * deriv V r) = -2 * q r
  calc
    _ = -r * (deriv (deriv (deriv q)) r + 2 / r * deriv (deriv q) r - 2 / r ^ 2 * deriv q r -
          ((1 - V r) * deriv q r - deriv V r * q r)) -
        4 * (deriv (deriv q) r + 2 / r * deriv q r - (1 - V r) * q r) - 2 * q r := by
      field_simp [hr.ne']
      ring
    _ = _ := by rw [h₀, h₁]; ring

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped ContDiff
namespace StrongCoupling.Pekar

def unitDilationRealRepresentative (x : ℝ³) : ℝ :=
  (unitDilationRepresentative x).re

lemma unitDilationRealRepresentative_contDiff : ContDiff ℝ ∞ unitDilationRealRepresentative :=
  Complex.reCLM.contDiff.comp unitDilationRepresentative_contDiff

lemma unitDilationRealRepresentative_radial (x : ℝ³) :
    unitDilationRealRepresentative x = unitDilationRadialProfile ‖x‖ := by
  have h := congrArg Complex.re (unitDilationRepresentative_radial x)
  change (unitDilationRepresentative x).re = unitDilationRadialProfile ‖x‖
  simpa only [Complex.ofReal_re] using h

lemma unitDilationRealRepresentative_cast (x : ℝ³) :
    (unitDilationRealRepresentative x : ℂ) = unitDilationRepresentative x := by
  rw [unitDilationRealRepresentative_radial, unitDilationRepresentative_radial]

lemma unitDilationSobolev_real_ae :
    unitDilationSobolev.val (MultiIndex.zero 1) =ᵐ[volume]
      (fun x => (unitDilationRealRepresentative x : ℂ)) :=
  unitDilationSobolev_zeroth_ae.trans
    (Eventually.of_forall (fun x => (unitDilationRealRepresentative_cast x).symm))

private lemma unit_potential_density : unitChoquardPotential =
    coulombPotential (fun y => ((unitChoquardRadialProfile ‖y‖ ^ 2 : ℝ) : ℂ)) := by
  unfold unitChoquardPotential
  apply congrArg coulombPotential
  funext y
  rw [unitChoquardRepresentative_radial_profile, Complex.norm_real, Real.norm_eq_abs]
  simpa only [Complex.ofReal_pow] using
    congrArg (fun z : ℝ => (z : ℂ)) (sq_abs (unitChoquardRadialProfile ‖y‖))

private lemma real_radial_coulomb_value (ρ : ℝ → ℝ)
    (h₁ : MemLp (fun y : ℝ³ => ρ ‖y‖) 1 volume)
    (h₃ : MemLp (fun y : ℝ³ => ρ ‖y‖) 3 volume)
    (x : ℝ³) :
    coulombPotential (fun y => (ρ ‖y‖ : ℂ)) x =
      (((coulombPotential (fun y => (ρ ‖y‖ : ℂ)) (‖x‖ • axis 2)).re : ℝ) : ℂ) := by
  have he : coulombPotential (fun y => (ρ ‖y‖ : ℂ)) x =
      coulombPotential (fun y => (ρ ‖y‖ : ℂ)) (‖x‖ • axis 2) := by
    by_cases hx : x = 0
    · subst x
      simp
    · rw [coulombPotential_radial_newton ρ h₁ h₃ x hx,
        coulombPotential_radial_axis ρ h₁ h₃ (norm_pos_iff.mpr hx)]
  apply Complex.ext
  · rw [Complex.ofReal_re]
    exact congrArg Complex.re he
  · simp only [coulombPotential_ofReal_im, Complex.ofReal_im]

lemma unitChoquardPotential_radial_real (x : ℝ³) :
    unitChoquardPotential x = (unitChoquardRadialPotential ‖x‖ : ℂ) := by
  have he := real_radial_coulomb_value (fun r : ℝ => unitChoquardRadialProfile r ^ 2)
    unitChoquardRadial_square_memLp_one unitChoquardRadial_square_memLp_three x
  rw [← unit_potential_density] at he
  exact he

private lemma dilation_density_eq :
    (fun y => unitChoquardRepresentative y * (unitDilationRealRepresentative y : ℂ)) =
      (fun y : ℝ³ => ((unitChoquardRadialProfile ‖y‖ *
        unitDilationRadialProfile ‖y‖ : ℝ) : ℂ)) := by
  funext y
  rw [unitChoquardRepresentative_radial_profile, unitDilationRealRepresentative_radial,
    ← Complex.ofReal_mul]

private lemma dilation_laplacian_radial (y : ℝ³) (hy : y ≠ 0) :
    spatialClassicalLaplacian (fun z => (unitDilationRealRepresentative z : ℂ)) y =
      ((deriv (deriv unitDilationRadialProfile) ‖y‖ +
        2 / ‖y‖ * deriv unitDilationRadialProfile ‖y‖ : ℝ) : ℂ) := by
  have hfn : unitDilationRealRepresentative = fun z => unitDilationRadialProfile ‖z‖ :=
    funext unitDilationRealRepresentative_radial
  rw [spatialClassicalLaplacian_ofReal _ unitDilationRealRepresentative_contDiff, hfn,
    radialComposition_laplacian _ unitDilationRadialProfile_contDiff y hy]

private lemma dilation_linearized_continuous :
    Continuous (unitLinearizedExpression unitDilationRealRepresentative) := by
  have hPC : ContDiff ℝ ∞ (fun y => (unitDilationRealRepresentative y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp unitDilationRealRepresentative_contDiff
  have hC : Continuous (coulombPotential (fun y =>
      unitChoquardRepresentative y * (unitDilationRealRepresentative y : ℂ))) := by
    rw [dilation_density_eq]
    exact (coulombPotential_continuous_vanishes unitDilation_density_memLp_one.ofReal
      unitDilation_density_memLp_three.ofReal).1
  exact (((spatialClassicalLaplacian_continuous hPC).neg.add hPC.continuous).sub
    (unitChoquardPotential_continuous.mul hPC.continuous)).sub
    ((continuous_const.mul unitChoquardRepresentative_contDiff.continuous).mul hC)

private lemma dilation_linearized_off_origin (y : ℝ³) (hy : y ≠ 0) :
    unitLinearizedExpression unitDilationRealRepresentative y =
      (-2 : ℂ) * unitChoquardRepresentative y := by
  have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hCr := real_radial_coulomb_value
    (fun r : ℝ => unitChoquardRadialProfile r * unitDilationRadialProfile r)
    unitDilation_density_memLp_one unitDilation_density_memLp_three y
  have he := congrArg (fun z : ℝ => (z : ℂ)) (unitDilation_linearized_radial hr)
  push_cast at he
  unfold unitLinearizedExpression
  rw [dilation_laplacian_radial y hy, dilation_density_eq, hCr,
    unitDilationRealRepresentative_radial, unitChoquardPotential_radial_real,
    unitChoquardRepresentative_radial_profile]
  push_cast
  linear_combination he

/-- The smooth H¹ response satisfies L₊R=−2Q everywhere. -/
theorem unitDilation_linearized_spatial (x : ℝ³) :
    unitLinearizedExpression unitDilationRealRepresentative x =
      (-2 : ℂ) * unitChoquardRepresentative x := by
  have hright : Continuous (fun y => (-2 : ℂ) * unitChoquardRepresentative y) :=
    continuous_const.mul unitChoquardRepresentative_contDiff.continuous
  have hae : unitLinearizedExpression unitDilationRealRepresentative =ᵐ[volume]
      (fun y => (-2 : ℂ) * unitChoquardRepresentative y) := by
    filter_upwards [show ∀ᵐ y : ℝ³ ∂volume, y ≠ 0 from ae_iff.mpr (by simp)] with y hy
    exact dilation_linearized_off_origin y hy
  exact congrFun (continuous_eq_of_ae_eq_volume dilation_linearized_continuous hright hae) x

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped ContDiff ENNReal
namespace StrongCoupling.Pekar

/-- The dilation derivative solves L₊R = −2Q weakly. -/
theorem exists_unitDilation_weak_response :
    ∃ f : L²₃,
      f =ᵐ[volume] (fun x => unitChoquardPotential x * unitDilationRepresentative x +
        2 * coulombPotential (fun y => unitChoquardRepresentative y *
          (unitDilationRealRepresentative y : ℂ)) x * unitChoquardRepresentative x -
        2 * unitChoquardRepresentative x) ∧
      WeakLaplacianEquation 1 (unitDilationSobolev.val (MultiIndex.zero 1)) f := by
  let C : ℝ³ → ℂ := coulombPotential (fun y =>
    unitChoquardRepresentative y * (unitDilationRealRepresentative y : ℂ))
  have hden : (fun y => unitChoquardRepresentative y * (unitDilationRealRepresentative y : ℂ)) =
      (fun y : ℝ³ => ((unitChoquardRadialProfile ‖y‖ *
        unitDilationRadialProfile ‖y‖ : ℝ) : ℂ)) := by
    funext y
    rw [unitChoquardRepresentative_radial_profile, unitDilationRealRepresentative_radial,
      ← Complex.ofReal_mul]
  have hCtop : MemLp C ∞ (volume : Measure ℝ³) := by
    dsimp only [C]
    rw [hden]
    exact coulombPotential_memLp_top unitDilation_density_memLp_one.ofReal
      unitDilation_density_memLp_three.ofReal
  obtain ⟨B, hB, hb⟩ := exists_unitChoquardPotential_bound
  have hVtop : MemLp unitChoquardPotential ∞ (volume : Measure ℝ³) :=
    memLp_top_of_bound unitChoquardPotential_continuous.aestronglyMeasurable B
      (Eventually.of_forall hb)
  have hR₂ : MemLp unitDilationRepresentative 2 (volume : Measure ℝ³) :=
    (memLp_congr_ae unitDilationSobolev_zeroth_ae).mp
      (Lp.memLp (unitDilationSobolev.val (MultiIndex.zero 1)))
  let F : ℝ³ → ℂ := fun x =>
    unitChoquardPotential x * unitDilationRepresentative x +
      2 * C x * unitChoquardRepresentative x - 2 * unitChoquardRepresentative x
  have hF₂ : MemLp F 2 (volume : Measure ℝ³) := by
    have hA : MemLp (fun x => unitChoquardPotential x * unitDilationRepresentative x) 2 volume :=
      hVtop.mul hR₂
    have hB : MemLp (fun x => 2 * C x * unitChoquardRepresentative x) 2 volume := by
      have hprod : MemLp (fun x : ℝ³ => C x * unitChoquardRepresentative x)
          2 (volume : Measure ℝ³) :=
        hCtop.mul unitChoquardRepresentative_memLp_two
      have h := hprod.const_mul (2 : ℂ)
      convert h using 1
      funext x
      ring
    exact (hA.add hB).sub (unitChoquardRepresentative_memLp_two.const_mul (2 : ℂ))
  let f : L²₃ := hF₂.toLp F
  have hf : f =ᵐ[volume] F := hF₂.coeFn_toLp
  refine ⟨f, hf, ?_⟩
  apply weakLaplacianEquation_of_classical 1 _ f
    (fun x => (unitDilationRealRepresentative x : ℂ)) F
    (Complex.ofRealCLM.contDiff.comp unitDilationRealRepresentative_contDiff)
    unitDilationSobolev_real_ae hf
  intro x
  have he := unitDilation_linearized_spatial x
  unfold unitLinearizedExpression at he
  dsimp only [F, C]
  rw [← unitDilationRealRepresentative_cast x]
  simp only [Complex.ofReal_one, one_mul]
  linear_combination he

end StrongCoupling.Pekar

end
