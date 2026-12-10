module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Dilation
public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Analysis.Sobolev.Regularity
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Minimizers.Centered
public import StrongCoupling.Classical.Uniqueness.Laplacian
public import StrongCoupling.Classical.Uniqueness.RadialEquation

/-!
# Scaling the centered minimizer to the unit Choquard equation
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
open scoped ContDiff
namespace StrongCoupling.Pekar

/-- The prescribed length scale √μ, with μ = −3 eᴾᵉᵏ. -/
def unitChoquardScale : ℝ := Real.sqrt (-3 * massEnergy 1)

lemma unitChoquardScale_pos : 0 < unitChoquardScale := by
  apply Real.sqrt_pos.mpr
  linarith [massEnergy_one_neg]

/-- The normalization factor √c/μ with c = 1/(2π). -/
def unitChoquardAmplitude : ℝ :=
  Real.sqrt (1 / (2 * Real.pi)) / (-3 * massEnergy 1)

lemma unitChoquardAmplitude_pos : 0 < unitChoquardAmplitude := by
  apply div_pos (Real.sqrt_pos.mpr (by positivity))
  linarith [massEnergy_one_neg]

/-- The unit Choquard profile Q(x) = (√c/μ) ψ(x/√μ). -/
def unitChoquardRepresentative (x : ℝ³) : ℂ :=
  (unitChoquardAmplitude : ℂ) *
    centeredRepresentative (unitChoquardScale⁻¹ • x)

lemma unitChoquardRepresentative_contDiff :
    ContDiff ℝ ∞ unitChoquardRepresentative := by
  have hs : ContDiff ℝ ∞ (fun x : ℝ³ =>
      unitChoquardScale⁻¹ • x) :=
    by
      have hfun : ((fun _ : ℝ³ => unitChoquardScale⁻¹) •
          (id : ℝ³ → ℝ³)) =
          (fun x : ℝ³ => unitChoquardScale⁻¹ • x) := by
        funext x
        rfl
      rw [← hfun]
      exact contDiff_const.smul contDiff_id
  exact contDiff_const.mul (centeredRepresentative_contDiff.comp hs)

lemma unitChoquardRepresentative_im (x : ℝ³) :
    (unitChoquardRepresentative x).im = 0 := by
  simp only [unitChoquardRepresentative, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, centeredRepresentative_im, mul_zero, zero_mul, add_zero]

lemma unitChoquardRepresentative_re_pos (x : ℝ³) :
    0 < (unitChoquardRepresentative x).re := by
  change 0 < ((unitChoquardAmplitude : ℂ) *
    centeredRepresentative (unitChoquardScale⁻¹ • x)).re
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_pos unitChoquardAmplitude_pos (centeredRepresentative_pos _)

lemma unitChoquardRepresentative_radial (x y : ℝ³)
    (hxy : ‖x‖ = ‖y‖) :
    unitChoquardRepresentative x = unitChoquardRepresentative y := by
  unfold unitChoquardRepresentative
  rw [centeredRepresentative_radial (unitChoquardScale⁻¹ • x)
    (unitChoquardScale⁻¹ • y) (by simp only [norm_smul, hxy])]

lemma unitChoquardRepresentative_strict_radial {x y : ℝ³}
    (hxy : ‖x‖ < ‖y‖) :
    (unitChoquardRepresentative y).re < (unitChoquardRepresentative x).re := by
  have hs := centeredRepresentative_strict_radial
    (x := unitChoquardScale⁻¹ • x) (y := unitChoquardScale⁻¹ • y)
    (by
      simp only [norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr unitChoquardScale_pos)]
      exact mul_lt_mul_of_pos_left hxy (inv_pos.mpr unitChoquardScale_pos))
  change ((unitChoquardAmplitude : ℂ) *
    centeredRepresentative (unitChoquardScale⁻¹ • y)).re <
    ((unitChoquardAmplitude : ℂ) *
      centeredRepresentative (unitChoquardScale⁻¹ • x)).re
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_lt_mul_of_pos_left hs unitChoquardAmplitude_pos

/-- The profile's H¹ vector, using only the
Sobolev dilation and scalar action. -/
def unitChoquard : WeakSpace 1 :=
  (unitChoquardAmplitude / dilationAmplitude ℝ³ unitChoquardScale) •
    dilate unitChoquardScale unitChoquardScale_pos centeredMinimizer

lemma unitChoquard_zeroth_ae :
    unitChoquard.val (MultiIndex.zero 1) =ᵐ[volume]
      unitChoquardRepresentative := by
  let a := unitChoquardScale
  let b := unitChoquardAmplitude
  have ha : 0 < a := unitChoquardScale_pos
  have hA : dilationAmplitude ℝ³ a ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  have hp := (Measure.quasiMeasurePreserving_smul
    (volume : Measure ℝ³) (inv_ne_zero ha.ne')).ae
    centeredRepresentative_ae
  have he : unitChoquard.val (MultiIndex.zero 1) =
      (b / dilationAmplitude ℝ³ a) • dilation a ha
        (centeredMinimizer.val (MultiIndex.zero 1)) := by
    change (b / dilationAmplitude ℝ³ a) •
      (dilate a ha centeredMinimizer).val (MultiIndex.zero 1) = _
    rw [dilate_zeroth]
  rw [he]
  filter_upwards [Lp.coeFn_smul (b / dilationAmplitude ℝ³ a)
      (dilation a ha (centeredMinimizer.val (MultiIndex.zero 1))),
    dilationMap_ae a ha (centeredMinimizer.val (MultiIndex.zero 1)), hp]
      with x hs hd hp
  rw [hs]
  change (b / dilationAmplitude ℝ³ a) • dilationMap a ha
    (centeredMinimizer.val (MultiIndex.zero 1)) x = _
  rw [hd]
  change (b / dilationAmplitude ℝ³ a) • ((dilationAmplitude ℝ³ a : ℂ) •
    centeredMinimizer.val (MultiIndex.zero 1) (a⁻¹ • x)) = _
  rw [hp]
  change (b / dilationAmplitude ℝ³ a) • ((dilationAmplitude ℝ³ a : ℂ) •
    centeredRepresentative (a⁻¹ • x)) =
      (b : ℂ) * centeredRepresentative (a⁻¹ • x)
  simp only [Complex.real_smul, smul_eq_mul, ← Complex.ofReal_mul, ← mul_assoc]
  rw [div_mul_cancel₀ b hA]

lemma unitChoquardRepresentative_memLp_two :
    MemLp unitChoquardRepresentative 2 (volume : Measure ℝ³) :=
  (memLp_congr_ae unitChoquard_zeroth_ae).mp (Lp.memLp _)

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
namespace StrongCoupling.Pekar

/-- The unit Coulomb potential V = C(Q²). -/
def unitChoquardPotential (x : ℝ³) : ℂ :=
  coulombPotential (fun y => (‖unitChoquardRepresentative y‖ ^ 2 : ℂ)) x

private lemma real_integral_rescale (a : ℝ) (ha : 0 < a)
    (F : ℝ³ → ℝ) :
    (∫ x, F x) = a ^ 3 * ∫ x, F (a • x) := by
  have h := Measure.integral_comp_smul_of_nonneg
    (volume : Measure ℝ³) F a (hR := ha.le)
  rw [show Module.finrank ℝ ℝ³ = 3 by simp] at h
  change (∫ x, F (a • x)) = (a ^ 3)⁻¹ * ∫ x, F x at h
  rw [h, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 ha.ne'), one_mul]

private lemma real_coulomb_rescale (a : ℝ) (ha : 0 < a) (b : ℝ)
    (ρ : ℝ³ → ℝ) (x : ℝ³) :
    (∫ y, ‖x - y‖⁻¹ * (b ^ 2 * ρ (a⁻¹ • y))) =
      (b ^ 2 * a ^ 2) * ∫ y, ‖a⁻¹ • x - y‖⁻¹ * ρ y := by
  rw [real_integral_rescale a ha]
  have he : (fun y : ℝ³ =>
      ‖x - a • y‖⁻¹ * (b ^ 2 * ρ (a⁻¹ • (a • y)))) =
      (fun y => (a⁻¹ * b ^ 2) * (‖a⁻¹ • x - y‖⁻¹ * ρ y)) := by
    funext y
    have hx : x - a • y = a • (a⁻¹ • x - y) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    rw [hx, norm_smul, Real.norm_of_nonneg ha.le, mul_inv_rev,
      smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
    ring
  rw [he, integral_const_mul]
  have hcoef : a ^ 3 * (a⁻¹ * b ^ 2) = b ^ 2 * a ^ 2 := by
    field_simp [ha.ne']
  rw [← mul_assoc, hcoef]

lemma unitChoquard_amplitude_scale_identity :
    unitChoquardAmplitude ^ 2 * unitChoquardScale ^ 2 =
      (1 / (2 * Real.pi)) / (-3 * massEnergy 1) := by
  have hμ : 0 < -3 * massEnergy 1 := by linarith [massEnergy_one_neg]
  have hc : 0 ≤ (1 / (2 * Real.pi) : ℝ) := by positivity
  unfold unitChoquardAmplitude unitChoquardScale
  rw [div_pow, Real.sq_sqrt hc, Real.sq_sqrt hμ.le]
  field_simp [hμ.ne']

private lemma centered_coulomb_representative (x : ℝ³) :
    eulerPotential centeredMinimizer x =
      (1 / (2 * Real.pi) : ℂ) *
        coulombPotential (fun y => (‖centeredRepresentative y‖ ^ 2 : ℂ)) x := by
  unfold eulerPotential
  congr 1
  apply integral_congr_ae
  filter_upwards [centeredRepresentative_ae] with y hy

  unfold electronDensity density
  rw [hy]
  simp only [Complex.ofReal_pow]

/-- The exact V(x)=μ⁻¹ U(x/√μ) relation. -/
theorem unitChoquardPotential_eq (x : ℝ³) :
    unitChoquardPotential x =
      ((-3 * massEnergy 1)⁻¹ : ℂ) *
        eulerPotential centeredMinimizer (unitChoquardScale⁻¹ • x) := by
  let a := unitChoquardScale
  let b := unitChoquardAmplitude
  have hb : 0 < b := unitChoquardAmplitude_pos
  have hρcenter : (fun y : ℝ³ => (‖centeredRepresentative y‖ ^ 2 : ℂ)) =
      (fun y => ((‖centeredRepresentative y‖ ^ 2 : ℝ) : ℂ)) := by
    funext y
    norm_cast
  have hcenter : eulerPotential centeredMinimizer (a⁻¹ • x) =
      (1 / (2 * Real.pi) : ℂ) *
        ((∫ y, ‖a⁻¹ • x - y‖⁻¹ * ‖centeredRepresentative y‖ ^ 2 : ℝ) : ℂ) := by
    rw [centered_coulomb_representative]
    congr 1
    rw [hρcenter]
    exact coulombPotential_ofReal (ρ := fun y => ‖centeredRepresentative y‖ ^ 2) _
  have hden : (fun y : ℝ³ => ‖unitChoquardRepresentative y‖ ^ 2) =
      (fun y => b ^ 2 * ‖centeredRepresentative (a⁻¹ • y)‖ ^ 2) := by
    funext y
    change ‖(b : ℂ) * centeredRepresentative (a⁻¹ • y)‖ ^ 2 = _
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hb.le]
  have hρQ : (fun y : ℝ³ => (‖unitChoquardRepresentative y‖ ^ 2 : ℂ)) =
      (fun y => ((‖unitChoquardRepresentative y‖ ^ 2 : ℝ) : ℂ)) := by
    funext y
    norm_cast
  unfold unitChoquardPotential
  rw [hρQ]
  rw [coulombPotential_ofReal (ρ := fun y => ‖unitChoquardRepresentative y‖ ^ 2)]
  simp_rw [congrFun hden]
  rw [real_coulomb_rescale a unitChoquardScale_pos b
    (fun y => ‖centeredRepresentative y‖ ^ 2) x, Complex.ofReal_mul]
  have hc : b ^ 2 * a ^ 2 =
      (-3 * massEnergy 1)⁻¹ * (1 / (2 * Real.pi)) := by
    rw [unitChoquard_amplitude_scale_identity, div_eq_mul_inv, mul_comm]
  have hcoef : ((b ^ 2 * a ^ 2 : ℝ) : ℂ) =
      ((-3 * massEnergy 1)⁻¹ : ℂ) * (1 / (2 * Real.pi) : ℂ) := by
    rw [hc]
    push_cast
    ring
  rw [hcoef, hcenter]
  ring

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped ContDiff
namespace StrongCoupling.Pekar

private lemma scaled_direction (f : ℝ³ → ℂ)
    (hf : ContDiff ℝ ∞ f) (c : ℂ) (r : ℝ)
    (x v : ℝ³) :
    fderiv ℝ (fun y => c * f (r • y)) x v =
      c * (r : ℂ) * fderiv ℝ f (r • x) v := by
  let L : ℝ³ →L[ℝ] ℝ³ :=
    r • ContinuousLinearMap.id ℝ ℝ³
  have hd := ((((hf.differentiable (by simp)) (r • x)).hasFDerivAt).comp x
    L.hasFDerivAt).const_smul c
  have he := congrArg (fun T : ℝ³ →L[ℝ] ℂ => T v) hd.fderiv
  change fderiv ℝ (fun y => c * f (r • y)) x v =
    c • (fderiv ℝ f (r • x) (r • v)) at he
  rw [map_smul] at he
  simpa only [Complex.real_smul, smul_eq_mul, mul_assoc] using he

private lemma scaled_laplacian (f : ℝ³ → ℂ)
    (hf : ContDiff ℝ ∞ f) (c : ℂ) (r : ℝ) (x : ℝ³) :
    spatialClassicalLaplacian (fun y => c * f (r • y)) x =
      (c * (r : ℂ) ^ 2) * spatialClassicalLaplacian f (r • x) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := (contDiff_infty_iff_fderiv.mp hf).2
  have he (j : Fin 3) :
      (fun y => fderiv ℝ (fun z => c * f (r • z)) y (axis j)) =
      (fun y => (c * (r : ℂ)) * fderiv ℝ f (r • y) (axis j)) := by
    funext y
    exact scaled_direction f hf c r y (axis j)
  unfold spatialClassicalLaplacian
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [he j, scaled_direction _ (hd.clm_apply contDiff_const)]
  ring

/-- The ordinary profile satisfies −ΔQ+Q=VQ at every point,
with V the unnormalized Coulomb convolution C(|Q|²). -/
theorem unitChoquard_classical_equation (x : ℝ³) :
    -spatialClassicalLaplacian unitChoquardRepresentative x +
      unitChoquardRepresentative x =
        unitChoquardPotential x * unitChoquardRepresentative x := by
  let μ : ℝ := -3 * massEnergy 1
  let a := unitChoquardScale
  let b := unitChoquardAmplitude
  have hμ : 0 < μ := by dsimp only [μ]; linarith [massEnergy_one_neg]
  have hs : (a⁻¹ : ℝ) ^ 2 = μ⁻¹ := by
    change (Real.sqrt μ)⁻¹ ^ 2 = μ⁻¹
    rw [inv_pow, Real.sq_sqrt hμ.le]
  have hsc : ((a⁻¹ : ℝ) : ℂ) ^ 2 = (μ⁻¹ : ℝ) := by
    exact_mod_cast hs
  have he := real_minimizer_classical_euler centeredMinimizer
    centeredMinimizer_mass centeredMinimizer_energy
    (RealWeakSpace.coordinate_ae_real centeredRealMinimizer
      (MultiIndex.zero 1)) (a⁻¹ • x)
  change -spatialClassicalLaplacian centeredRepresentative (a⁻¹ • x) +
      (μ : ℂ) * centeredRepresentative (a⁻¹ • x) =
      eulerPotential centeredMinimizer (a⁻¹ • x) *
        centeredRepresentative (a⁻¹ • x) at he
  have hnorm : ((μ⁻¹ : ℝ) : ℂ) * (μ : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hμ.ne', Complex.ofReal_one]
  rw [unitChoquardPotential_eq]
  have hμcast : ((μ⁻¹ : ℝ) : ℂ) = (-3 * (massEnergy 1 : ℂ))⁻¹ := by
    dsimp only [μ]
    push_cast
    rfl
  rw [← hμcast]
  change -spatialClassicalLaplacian (fun y => (b : ℂ) *
      centeredRepresentative (a⁻¹ • y)) x +
      (b : ℂ) * centeredRepresentative (a⁻¹ • x) =
      ((μ⁻¹ : ℝ) : ℂ) * eulerPotential centeredMinimizer (a⁻¹ • x) *
        ((b : ℂ) * centeredRepresentative (a⁻¹ • x))
  rw [scaled_laplacian _ centeredRepresentative_contDiff, hsc]
  calc
    _ = (b : ℂ) * ((μ⁻¹ : ℝ) : ℂ) *
        (-spatialClassicalLaplacian centeredRepresentative (a⁻¹ • x) +
          (μ : ℂ) * centeredRepresentative (a⁻¹ • x)) := by
      rw [mul_add]
      have hcancel : (b : ℂ) * ((μ⁻¹ : ℝ) : ℂ) *
          ((μ : ℂ) * centeredRepresentative (a⁻¹ • x)) =
          (b : ℂ) * centeredRepresentative (a⁻¹ • x) := by
        rw [mul_assoc, ← mul_assoc ((μ⁻¹ : ℝ) : ℂ), hnorm, one_mul]
      rw [hcancel]
      ring
    _ = _ := by rw [he]; ring

end StrongCoupling.Pekar

end
