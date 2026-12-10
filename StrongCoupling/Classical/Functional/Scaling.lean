module

public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Analysis.Sobolev.Dilation

/-!
# Scaling the Pekar functional

Under the mass-preserving dilation by a positive factor `a`, the kinetic
energy scales by `a⁻²` and the Coulomb attraction by `a⁻¹`. Multiplying the
wave function by `√m` after dilation by `1/m` scales the energy by `m³`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz
open MathPhys.L2

namespace StrongCoupling.Pekar

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private lemma integral_rescale (a : ℝ) (ha : 0 < a)
    (F : ℝ³ → ℝ) :
    (∫ x, F x) = a ^ 3 * ∫ x, F (a • x) := by
  have h := Measure.integral_comp_smul_of_nonneg
    (volume : Measure ℝ³) F a (hR := ha.le)
  rw [show Module.finrank ℝ ℝ³ = 3 by simp] at h
  change (∫ x, F (a • x)) = (a ^ 3)⁻¹ * ∫ x, F x at h
  rw [h, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 ha.ne'), one_mul]

private lemma coulombPairing_diagonal_congr_ae
    {ρ σ : ℝ³ → ℝ} (he : ρ =ᵐ[volume] σ) :
    coulombPairing ρ ρ = coulombPairing σ σ := by
  have hi (x : ℝ³) :
      (∫ y, ‖x - y‖⁻¹ * ρ y) = ∫ y, ‖x - y‖⁻¹ * σ y :=
    integral_congr_ae (he.mono (fun y hy =>
      congrArg (fun r : ℝ => ‖x - y‖⁻¹ * r) hy))
  apply integral_congr_ae
  filter_upwards [he] with x hx
  change ρ x * (∫ y, ‖x - y‖⁻¹ * ρ y) = σ x * ∫ y, ‖x - y‖⁻¹ * σ y
  rw [hx, hi]

private lemma coulombPairing_density_dilation (a : ℝ) (ha : 0 < a)
    (ρ : ℝ³ → ℝ) :
    coulombPairing (fun x => dilationAmplitude ℝ³ a ^ 2 * ρ (a⁻¹ • x))
      (fun x => dilationAmplitude ℝ³ a ^ 2 * ρ (a⁻¹ • x)) =
        a⁻¹ * coulombPairing ρ ρ := by
  let A := dilationAmplitude ℝ³ a ^ 2
  have hinner (x : ℝ³) :
      (∫ y, ‖a • x - y‖⁻¹ * (A * ρ (a⁻¹ • y))) =
        a ^ 3 * (a⁻¹ * A) * ∫ y, ‖x - y‖⁻¹ * ρ y := by
    rw [integral_rescale a ha]
    have he : (fun y : ℝ³ =>
        ‖a • x - a • y‖⁻¹ * (A * ρ (a⁻¹ • (a • y)))) =
        (fun y => (a⁻¹ * A) * (‖x - y‖⁻¹ * ρ y)) := by
      funext y
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg ha.le,
        mul_inv_rev, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
      ring
    rw [he, integral_const_mul]
    ring
  change coulombPairing (fun x => A * ρ (a⁻¹ • x)) (fun x => A * ρ (a⁻¹ • x)) = _
  unfold coulombPairing
  rw [integral_rescale a ha]
  have he : (fun x : ℝ³ =>
      (A * ρ (a⁻¹ • (a • x))) *
        ∫ y, ‖a • x - y‖⁻¹ * (A * ρ (a⁻¹ • y))) =
      (fun x => (A * (a ^ 3 * (a⁻¹ * A))) *
        (ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y)) := by
    funext x
    rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul, hinner]
    ring
  rw [he, integral_const_mul]
  calc
    _ = a⁻¹ * (A * a ^ 3) ^ 2 * (∫ x, ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y) := by ring
    _ = _ := by
      have hA : A * a ^ 3 = 1 := by
        simpa only [A, show Module.finrank ℝ ℝ³ = 3 by simp] using
          (dilationAmplitude_sq (V := ℝ³) a ha)
      rw [hA]
      ring

lemma electronDensity_dilate_ae (a : ℝ) (ha : 0 < a) (u : WeakSpace 1) :
    electronDensity (dilate a ha u) =ᵐ[volume]
      (fun x => dilationAmplitude ℝ³ a ^ 2 * electronDensity u (a⁻¹ • x)) := by
  filter_upwards [dilationMap_ae a ha (u.val (MultiIndex.zero 1))] with x hx
  change ‖(dilate a ha u).val (MultiIndex.zero 1) x‖ ^ 2 =
    dilationAmplitude ℝ³ a ^ 2 * ‖u.val (MultiIndex.zero 1) (a⁻¹ • x)‖ ^ 2
  rw [dilate_zeroth]
  change ‖dilationMap a ha (u.val (MultiIndex.zero 1)) x‖ ^ 2 =
    dilationAmplitude ℝ³ a ^ 2 * ‖u.val (MultiIndex.zero 1) (a⁻¹ • x)‖ ^ 2
  rw [hx]
  change ‖(dilationAmplitude ℝ³ a : ℂ) • u.val (MultiIndex.zero 1) (a⁻¹ • x)‖ ^ 2 = _
  simp only [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem norm_optimalField_dilate_sq (a : ℝ) (ha : 0 < a) (u : WeakSpace 1) :
    ‖optimalField (dilate a ha u)‖ ^ 2 = a⁻¹ * ‖optimalField u‖ ^ 2 := by
  rw [norm_optimalField_sq, norm_optimalField_sq,
    coulombPairing_diagonal_congr_ae (electronDensity_dilate_ae a ha u),
    coulombPairing_density_dilation a ha]
  ring

theorem electronEnergy_dilate (a : ℝ) (ha : 0 < a) (u : WeakSpace 1) :
    electronEnergy (dilate a ha u) =
      (a⁻¹) ^ 2 * gradientNorm u ^ 2 - a⁻¹ * ‖optimalField u‖ ^ 2 := by
  rw [electronEnergy, gradientNorm_dilate_sq, norm_optimalField_dilate_sq]

lemma electronDensity_real_smul_ae (c : ℝ) (u : WeakSpace 1) :
    electronDensity (c • u) =ᵐ[volume]
      (fun x => c ^ 2 * electronDensity u x) := by
  filter_upwards [Lp.coeFn_smul c (u.val (MultiIndex.zero 1))] with x hx
  change (c • u).val (MultiIndex.zero 1) x = c • u.val (MultiIndex.zero 1) x at hx
  change ‖(c • u).val (MultiIndex.zero 1) x‖ ^ 2 =
    c ^ 2 * ‖u.val (MultiIndex.zero 1) x‖ ^ 2
  rw [hx]
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- The optimal field is homogeneous of degree two in the wave function. -/
theorem optimalField_real_smul (c : ℝ) (u : WeakSpace 1) :
    optimalField (c • u) = ((c ^ 2 : ℝ) : ℂ) • optimalField u := by
  apply Lp.ext
  filter_upwards [optimalField_ae (c • u), optimalField_ae u,
    Lp.coeFn_smul ((c ^ 2 : ℝ) : ℂ) (optimalField u)] with x hv hu hs
  have h : (∫ y, rieszKernel (x - y) * electronDensity (c • u) y) =
      c ^ 2 * ∫ y, rieszKernel (x - y) * electronDensity u y := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [electronDensity_real_smul_ae c u] with y hy
    rw [hy]
    ring
  rw [hv, hs, Pi.smul_apply, hu, h, Complex.ofReal_mul, smul_eq_mul]

theorem norm_optimalField_real_smul_sq (c : ℝ) (u : WeakSpace 1) :
    ‖optimalField (c • u)‖ ^ 2 = c ^ 4 * ‖optimalField u‖ ^ 2 := by
  rw [optimalField_real_smul, norm_smul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg c)]
  ring

theorem electronEnergy_real_smul (c : ℝ) (u : WeakSpace 1) :
    electronEnergy (c • u) = c ^ 2 * gradientNorm u ^ 2 -
      c ^ 4 * ‖optimalField u‖ ^ 2 := by
  unfold electronEnergy
  rw [gradientNorm_real_smul_sq, norm_optimalField_real_smul_sq]

/-- Rescale mass by a positive factor `m`, taking `u(x)` to `m² u(mx)`. -/
def rescaleMass (m : ℝ) (hm : 0 < m) (u : WeakSpace 1) : WeakSpace 1 :=
  (Real.sqrt m : ℝ) • dilate m⁻¹ (inv_pos.mpr hm) u

lemma rescaleMass_mass (m : ℝ) (hm : 0 < m) (u : WeakSpace 1) :
    ‖(rescaleMass m hm u).val (MultiIndex.zero 1)‖ ^ 2 =
      m * ‖u.val (MultiIndex.zero 1)‖ ^ 2 := by
  change ‖(Real.sqrt m : ℝ) •
    (dilate m⁻¹ (inv_pos.mpr hm) u).val (MultiIndex.zero 1)‖^2 = _
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt hm.le, dilate_mass]

lemma rescaleMass_energy (m : ℝ) (hm : 0 < m) (u : WeakSpace 1) :
    electronEnergy (rescaleMass m hm u) = m ^ 3 * electronEnergy u := by
  have hT : gradientNorm (dilate m⁻¹ (inv_pos.mpr hm) u)^2 =
      m^2 * gradientNorm u^2 := by
    rw [gradientNorm_dilate_sq, inv_inv]
  have h4 : Real.sqrt m ^ 4 = m ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hm.le]
  unfold rescaleMass
  rw [electronEnergy_real_smul, Real.sq_sqrt hm.le, h4, hT,
    norm_optimalField_dilate_sq, inv_inv]
  unfold electronEnergy
  ring

end StrongCoupling.Pekar
