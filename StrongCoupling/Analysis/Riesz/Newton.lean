module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import StrongCoupling.Analysis.Riesz
public import StrongCoupling.Analysis.Riesz.NearField
public import StrongCoupling.Analysis.Riesz.RadialIntegration
public import StrongCoupling.Analysis.Riesz.RealDensities
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Analysis.Sobolev.Test

/-!
# The spherical average of the Coulomb kernel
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
open scoped Interval

namespace StrongCoupling.Analysis.Riesz

/-- The angular Coulomb kernel with the source normalization. -/
def coulombAngularKernel (r s u : ℝ) : ℝ :=
  (r ^ 2 + s ^ 2 - 2 * r * s * u) ^ (-(1 : ℝ) / 2)

/-- The full interval is integrable, including the singular endpoint for equal radii. -/
lemma intervalIntegrable_coulombAngularKernel {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    IntervalIntegrable (coulombAngularKernel r s) volume (-1) 1 := by
  let A := r ^ 2 + s ^ 2
  let B := 2 * r * s
  have hB : 0 < B := mul_pos (mul_pos (by norm_num) hr) hs
  have hi : IntervalIntegrable (fun t : ℝ => t ^ (-(1 : ℝ) / 2)) volume
      (A - B) (A + B) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hj := hi.comp_sub_left A
  have hj' : IntervalIntegrable (fun t : ℝ => (A - t) ^ (-(1 : ℝ) / 2))
      volume B (-B) := by
    convert hj using 1 <;> ring
  have hk := hj'.comp_mul_left (c := B)
  have hl : IntervalIntegrable (fun u : ℝ => (A - B * u) ^ (-(1 : ℝ) / 2))
      volume 1 (-1) := by
    simpa only [div_self hB.ne', neg_div, neg_one_mul] using hk
  exact hl.symm

lemma integrableOn_coulombAngularKernel {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    IntegrableOn (coulombAngularKernel r s) (Icc (-1) 1) volume :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mp
    (intervalIntegrable_coulombAngularKernel hr hs)

private lemma sum_sub_abs_sub_div_mul {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ((r + s) - |r - s|) / (r * s) = 2 / max r s := by
  rcases le_total r s with hrs | hsr
  · rw [max_eq_right hrs, abs_of_nonpos (sub_nonpos.mpr hrs)]
    field_simp [hr.ne', hs.ne']
    ring
  · rw [max_eq_left hsr, abs_of_nonneg (sub_nonneg.mpr hsr)]
    field_simp [hr.ne', hs.ne']
    ring

/-- The unweighted angular integral is twice the reciprocal of the larger radius. -/
theorem integral_coulombAngularKernel {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (∫ u in (-1 : ℝ)..1, coulombAngularKernel r s u) = 2 / max r s := by
  let A := r ^ 2 + s ^ 2
  let B := 2 * r * s
  have hB : 0 < B := mul_pos (mul_pos (by norm_num) hr) hs
  have hlo : A - B * 1 = (r - s) ^ 2 := by dsimp [A, B]; ring
  have hhi : A - B * (-1) = (r + s) ^ 2 := by dsimp [A, B]; ring
  have hp : -(1 : ℝ) / 2 + 1 = 1 / 2 := by norm_num
  calc
    (∫ u in (-1 : ℝ)..1, coulombAngularKernel r s u) =
        B⁻¹ * (∫ t in (r - s) ^ 2..(r + s) ^ 2, t ^ (-(1 : ℝ) / 2)) := by
      change (∫ u in (-1 : ℝ)..1, (A - B * u) ^ (-(1 : ℝ) / 2)) = _
      rw [intervalIntegral.integral_comp_sub_mul (fun t : ℝ => t ^ (-(1 : ℝ) / 2)) hB.ne' A, hlo, hhi, smul_eq_mul]
    _ = B⁻¹ * (((r + s) - |r - s|) / (1 / 2)) := by
      rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2)), hp,
        ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs,
        Real.sqrt_sq_eq_abs, abs_of_pos (add_pos hr hs)]
    _ = ((r + s) - |r - s|) / (r * s) := by
      dsimp [B]
      field_simp [hr.ne', hs.ne']
    _ = 2 / max r s := sum_sub_abs_sub_div_mul hr hs

/-- Exactly the `2π`-weighted scalar identity used in the angular reduction. -/
theorem two_pi_mul_integral_coulombAngularKernel {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (2 * Real.pi) * (∫ u in (-1 : ℝ)..1, coulombAngularKernel r s u) =
      (4 * Real.pi) / max r s := by
  rw [integral_coulombAngularKernel hr hs]
  ring

end StrongCoupling.Analysis.Riesz

end

section

open MeasureTheory
namespace StrongCoupling.Analysis.Riesz

/-- The exact derivative of the Newton radial expression. The constant is
the full first radial moment in the later potential application. -/
theorem newton_radial_combination_hasDerivAt (ρ : ℝ → ℝ) (hρ : Continuous ρ)
    (C r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun t : ℝ =>
      (∫ s in (0 : ℝ)..t, s ^ 2 * ρ s) / t + C -
        ∫ s in (0 : ℝ)..t, s * ρ s)
      (-(∫ s in (0 : ℝ)..r, s ^ 2 * ρ s) / r ^ 2) r := by
  let f : ℝ → ℝ := fun s => s ^ 2 * ρ s
  let g : ℝ → ℝ := fun s => s * ρ s
  have hf : Continuous f := by fun_prop
  have hg : Continuous g := by fun_prop
  have hF : HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..t, f s) (f r) r :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have hG : HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..t, g s) (g r) r :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have h := ((hF.div (hasDerivAt_id r) hr).add_const C).sub hG
  convert h using 1
  · funext t
    dsimp [f, g]
  · dsimp [f, g]
    field_simp [hr]
    ring

end StrongCoupling.Analysis.Riesz

end

section

open MeasureTheory Set
open scoped InnerProductSpace Interval
namespace StrongCoupling.Analysis.Riesz

lemma norm_sub_spatialPolarPoint_sq {r s u θ : ℝ} (hs : 0 < s)
    (hu : u ∈ Ioo (-1 : ℝ) 1) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    ‖r • axis 2 - spatialPolarPoint s u θ‖ ^ 2 =
      r ^ 2 + s ^ 2 - 2 * r * s * u := by
  have hcoord : (spatialPolarPoint s u θ) (2 : Fin 3) = s * u := rfl
  have hi : ⟪r • axis 2, spatialPolarPoint s u θ⟫_ℝ = r * (s * u) := by
    rw [real_inner_smul_left]
    simp only [axis, EuclideanSpace.inner_single_left]
    simpa using congrArg (fun t : ℝ => r * t) hcoord
  rw [norm_sub_sq_real, norm_smul, axis_norm, mul_one,
    Real.norm_eq_abs, sq_abs, norm_spatialPolarPoint hs hu hθ, hi]
  ring

lemma inv_norm_sub_spatialPolarPoint {r s u θ : ℝ} (hs : 0 < s)
    (hu : u ∈ Ioo (-1 : ℝ) 1) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    ‖r • axis 2 - spatialPolarPoint s u θ‖⁻¹ =
      coulombAngularKernel r s u := by
  have he := norm_sub_spatialPolarPoint_sq (r := r) hs hu hθ
  have hn : 0 ≤ r ^ 2 + s ^ 2 - 2 * r * s * u := by
    rw [← he]
    exact sq_nonneg _
  have hsqrt : ‖r • axis 2 - spatialPolarPoint s u θ‖ =
      Real.sqrt (r ^ 2 + s ^ 2 - 2 * r * s * u) := by
    rw [← he, Real.sqrt_sq (norm_nonneg _)]
  rw [hsqrt]
  unfold coulombAngularKernel
  rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring,
    Real.rpow_neg hn, ← Real.sqrt_eq_rpow]

lemma integrable_newton_angular_kernel {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Integrable (fun p : ℝ × ℝ => ‖r • axis 2 - spatialPolarPoint s p.1 p.2‖⁻¹)
      (((volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 1)).prod
        ((volume : Measure ℝ).restrict (Ioo (-Real.pi) Real.pi))) := by
  have hu : Integrable (coulombAngularKernel r s)
      ((volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 1)) :=
    (integrableOn_coulombAngularKernel hr hs).mono_set Ioo_subset_Icc_self
  have hθ : Integrable (fun _ : ℝ => (1 : ℝ))
      ((volume : Measure ℝ).restrict (Ioo (-Real.pi) Real.pi)) := integrable_const 1
  have hp := hu.mul_prod hθ
  rw [Measure.prod_restrict] at hp ⊢
  apply hp.congr
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
  change coulombAngularKernel r s p.1 * 1 = _
  rw [mul_one]
  exact (inv_norm_sub_spatialPolarPoint hs hp.1 hp.2).symm

private lemma angular_real_mass :
    (volume : Measure ℝ).real (Ioo (-Real.pi) Real.pi) = 2 * Real.pi := by
  change ((volume : Measure ℝ) (Ioo (-Real.pi) Real.pi)).toReal = _
  rw [Real.volume_Ioo, ENNReal.toReal_ofReal
    (show 0 ≤ Real.pi - (-Real.pi) by linarith [Real.pi_pos])]
  ring

theorem integral_newton_angular_kernel {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (∫ u in Ioo (-1 : ℝ) 1, ∫ θ in Ioo (-Real.pi) Real.pi,
      ‖r • axis 2 - spatialPolarPoint s u θ‖⁻¹) =
      (4 * Real.pi) / max r s := by
  have hrow (u : ℝ) (hu : u ∈ Ioo (-1 : ℝ) 1) :
      (∫ θ in Ioo (-Real.pi) Real.pi,
        ‖r • axis 2 - spatialPolarPoint s u θ‖⁻¹) =
      (2 * Real.pi) * coulombAngularKernel r s u := by
    calc
      _ = ∫ _θ in Ioo (-Real.pi) Real.pi, coulombAngularKernel r s u := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro θ hθ
        exact inv_norm_sub_spatialPolarPoint hs hu hθ
      _ = _ := by
        rw [integral_const, measureReal_restrict_apply_univ, angular_real_mass, smul_eq_mul]
  calc
    _ = ∫ u in Ioo (-1 : ℝ) 1, (2 * Real.pi) * coulombAngularKernel r s u := by
      apply setIntegral_congr_fun measurableSet_Ioo
      exact hrow
    _ = (2 * Real.pi) * ∫ u in Ioo (-1 : ℝ) 1, coulombAngularKernel r s u := integral_const_mul _ _
    _ = (2 * Real.pi) * ∫ u in (-1 : ℝ)..1, coulombAngularKernel r s u := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]
    _ = _ := two_pi_mul_integral_coulombAngularKernel hr hs

end StrongCoupling.Analysis.Riesz

end

section

open MeasureTheory Filter Set
open scoped InnerProductSpace
namespace StrongCoupling.Analysis.Riesz

private lemma weighted_newton_angular {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (ρ : ℝ → ℝ) :
    (∫ u in Ioo (-1 : ℝ) 1, ∫ θ in Ioo (-Real.pi) Real.pi,
      (s ^ 2 : ℝ) • ((‖r • axis 2 - spatialPolarPoint s u θ‖⁻¹ : ℂ) *
        (ρ ‖spatialPolarPoint s u θ‖ : ℂ))) =
      ((4 * Real.pi * ((s ^ 2 / max r s) * ρ s) : ℝ) : ℂ) := by
  calc
    _ = ∫ u in Ioo (-1 : ℝ) 1, ∫ θ in Ioo (-Real.pi) Real.pi,
        ((s ^ 2 * (‖r • axis 2 - spatialPolarPoint s u θ‖⁻¹ * ρ s) : ℝ) : ℂ) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro u hu
      apply setIntegral_congr_fun measurableSet_Ioo
      intro θ hθ
      dsimp only
      rw [norm_spatialPolarPoint hs hu hθ]
      simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv]
    _ = ((∫ u in Ioo (-1 : ℝ) 1, ∫ θ in Ioo (-Real.pi) Real.pi,
        s ^ 2 * (‖r • axis 2 - spatialPolarPoint s u θ‖⁻¹ * ρ s) : ℝ) : ℂ) := by
      simp only [integral_complex_ofReal]
    _ = _ := by
      congr 1
      have hinner (u : ℝ) :
          (∫ θ in Ioo (-Real.pi) Real.pi,
            s ^ 2 * (‖r • axis 2 - spatialPolarPoint s u θ‖⁻¹ * ρ s)) =
          (s ^ 2 * ρ s) * ∫ θ in Ioo (-Real.pi) Real.pi,
            ‖r • axis 2 - spatialPolarPoint s u θ‖⁻¹ := by
        simp_rw [show ∀ θ : ℝ, s ^ 2 *
          (‖r • axis 2 - spatialPolarPoint s u θ‖⁻¹ * ρ s) =
          (s ^ 2 * ρ s) * ‖r • axis 2 - spatialPolarPoint s u θ‖⁻¹ by
            intro θ; ring]
        exact integral_const_mul _ _
      simp_rw [hinner]
      rw [integral_const_mul, integral_newton_angular_kernel hr hs]
      ring

theorem coulombPotential_radial_axis (ρ : ℝ → ℝ)
    (h₁ : MemLp (fun y : ℝ³ => ρ ‖y‖) 1 volume)
    (h₃ : MemLp (fun y : ℝ³ => ρ ‖y‖) 3 volume)
    {r : ℝ} (hr : 0 < r) :
    coulombPotential (fun y => (ρ ‖y‖ : ℂ)) (r • axis 2) =
      ((4 * Real.pi * ∫ s in Ioi (0 : ℝ), (s ^ 2 / max r s) * ρ s : ℝ) : ℂ) := by
  let F : ℝ³ → ℂ := fun y =>
    (‖r • axis 2 - y‖⁻¹ : ℂ) * (ρ ‖y‖ : ℂ)
  have hi : Integrable F (volume : Measure ℝ³) :=
    integrable_coulombPotential (ρ := fun y : ℝ³ => (ρ ‖y‖ : ℂ))
      h₁.ofReal h₃.ofReal (r • axis 2)
  unfold coulombPotential
  change (∫ y : ℝ³, F y) = _
  calc
    _ = ∫ s in Ioi (0 : ℝ), ∫ u in Ioo (-1 : ℝ) 1,
        ∫ θ in Ioo (-Real.pi) Real.pi, (s ^ 2 : ℝ) • F (spatialPolarPoint s u θ) :=
      integral_spatialPolarChart_eq_iterated F hi
    _ = ∫ s in Ioi (0 : ℝ), ((4 * Real.pi * ((s ^ 2 / max r s) * ρ s) : ℝ) : ℂ) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      exact weighted_newton_angular hr hs ρ
    _ = _ := by rw [integral_complex_ofReal, integral_const_mul]

lemma coulombPotential_radial_orthogonal (ρ : ℝ → ℝ)
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (x : ℝ³) :
    coulombPotential (fun y => (ρ ‖y‖ : ℂ)) (U x) =
      coulombPotential (fun y => (ρ ‖y‖ : ℂ)) x := by
  unfold coulombPotential
  have he := (measurePreserving_spatialOrthogonal U).integral_comp
    U.toHomeomorph.measurableEmbedding
    (fun y : ℝ³ => (‖U x - y‖⁻¹ : ℂ) * (ρ ‖y‖ : ℂ))
  calc
    _ = ∫ y : ℝ³, (‖U x - U y‖⁻¹ : ℂ) * (ρ ‖U y‖ : ℂ) := he.symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with y
      rw [← U.map_sub, U.norm_map, U.norm_map]

/-- The exact Newton integral before the scalar split at the observation radius. -/
theorem coulombPotential_radial_newton (ρ : ℝ → ℝ)
    (h₁ : MemLp (fun y : ℝ³ => ρ ‖y‖) 1 volume)
    (h₃ : MemLp (fun y : ℝ³ => ρ ‖y‖) 3 volume)
    (x : ℝ³) (hx : x ≠ 0) :
    coulombPotential (fun y => (ρ ‖y‖ : ℂ)) x =
      ((4 * Real.pi * ∫ s in Ioi (0 : ℝ), (s ^ 2 / max ‖x‖ s) * ρ s : ℝ) : ℂ) := by
  have hn : ‖x‖ = ‖‖x‖ • axis 2‖ := by
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), axis_norm, mul_one]
  let U : ℝ³ ≃ₗᵢ[ℝ] ℝ³ :=
    (ℝ ∙ (x - ‖x‖ • axis 2))ᗮ.reflection
  have haxis : U x = ‖x‖ • axis 2 := Submodule.reflection_sub hn
  have he := coulombPotential_radial_orthogonal ρ U x
  rw [haxis] at he
  rw [← he]
  exact coulombPotential_radial_axis ρ h₁ h₃ (norm_pos_iff.mpr hx)

theorem coulombPotential_radial_zero (ρ : ℝ → ℝ)
    (h₁ : MemLp (fun y : ℝ³ => ρ ‖y‖) 1 volume)
    (h₃ : MemLp (fun y : ℝ³ => ρ ‖y‖) 3 volume) :
    coulombPotential (fun y => (ρ ‖y‖ : ℂ)) 0 =
      ((4 * Real.pi * ∫ s in Ioi (0 : ℝ), s * ρ s : ℝ) : ℂ) := by
  have hi : Integrable (fun y : ℝ³ =>
      (‖(0 : ℝ³) - y‖⁻¹ : ℂ) * (ρ ‖y‖ : ℂ))
      (volume : Measure ℝ³) :=
    integrable_coulombPotential (ρ := fun y : ℝ³ => (ρ ‖y‖ : ℂ))
      h₁.ofReal h₃.ofReal 0
  have hF : Integrable (fun y : ℝ³ =>
      ((‖y‖⁻¹ * ρ ‖y‖ : ℝ) : ℂ)) volume := by
    refine hi.congr (Eventually.of_forall ?_)
    intro y
    simp only [zero_sub, norm_neg, Complex.ofReal_mul, Complex.ofReal_inv]
  have he : (∫ s in Ioi (0 : ℝ), (s ^ 2 : ℝ) • ((s⁻¹ * ρ s : ℝ) : ℂ)) =
      ∫ s in Ioi (0 : ℝ), ((s * ρ s : ℝ) : ℂ) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := hs
    rw [Complex.real_smul, ← Complex.ofReal_mul]
    congr 1
    field_simp [hs0.ne']

  calc
    _ = ∫ y : ℝ³, ((‖y‖⁻¹ * ρ ‖y‖ : ℝ) : ℂ) := by
      unfold coulombPotential
      apply integral_congr_ae
      filter_upwards [] with y
      simp only [zero_sub, norm_neg, Complex.ofReal_mul, Complex.ofReal_inv]
    _ = (4 * Real.pi : ℝ) •
        ∫ s in Ioi (0 : ℝ), (s ^ 2 : ℝ) • ((s⁻¹ * ρ s : ℝ) : ℂ) :=
      integral_radial_spatial (fun s => ((s⁻¹ * ρ s : ℝ) : ℂ)) hF
    _ = _ := by rw [he, integral_complex_ofReal, Complex.real_smul, ← Complex.ofReal_mul]

/-- The source's Euler potential has coefficient `1/(2π)`, so its
Newton coefficient is exactly `2`, not `4π`. -/
theorem scaled_coulombPotential_radial_newton (ρ : ℝ → ℝ)
    (h₁ : MemLp (fun y : ℝ³ => ρ ‖y‖) 1 volume)
    (h₃ : MemLp (fun y : ℝ³ => ρ ‖y‖) 3 volume)
    (x : ℝ³) (hx : x ≠ 0) :
    (1 / (2 * Real.pi) : ℂ) * coulombPotential (fun y => (ρ ‖y‖ : ℂ)) x =
      ((2 * ∫ s in Ioi (0 : ℝ), (s ^ 2 / max ‖x‖ s) * ρ s : ℝ) : ℂ) := by
  rw [coulombPotential_radial_newton ρ h₁ h₃ x hx]
  have hpref : (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [hpref, ← Complex.ofReal_mul]
  congr 1
  field_simp [Real.pi_ne_zero]
  ring

end StrongCoupling.Analysis.Riesz

end
