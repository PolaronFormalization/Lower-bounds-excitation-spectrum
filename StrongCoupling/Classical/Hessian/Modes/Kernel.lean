module

public import StrongCoupling.Analysis.Riesz.RealDensities
public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Analysis.Sobolev.ReflectionIntegral
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Hessian.Modes.Equation
public import StrongCoupling.Classical.Reflection.KernelGap

/-!
# The reflected Coulomb kernel

Reflection reduces the potential of the odd cross density to a symmetric kernel on
a single half-space.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open scoped InnerProductSpace
namespace StrongCoupling.Pekar

def halfSpaceModeKernel (n : ℝ³)
    (x y : ℝ³) : ℝ :=
  2 * unitChoquardRadialProfile ‖x‖ *
    unitChoquardRadialProfile ‖y‖ *
      (‖x - y‖⁻¹ - ‖x - normalReflection n y‖⁻¹)

theorem halfSpaceModeKernel_pos
    (n : ℝ³) (hn : ‖n‖ = 1)
    {x y : ℝ³}
    (hx : x ∈ positiveNormalHalfSpace n)
    (hy : y ∈ positiveNormalHalfSpace n) (hxy : x ≠ y) :
    0 < halfSpaceModeKernel n x y := by
  have hgap : 0 < ‖x - y‖⁻¹ - ‖x - normalReflection n y‖⁻¹ := by
    have he : halfSpaceReflection n 0 y = normalReflection n y := by
      rw [halfSpaceReflection_apply]
      simp only [zero_smul, sub_zero, add_zero]
    rw [← he]
    exact halfSpaceReflection_coulomb_kernel_gap_pos n hn 0 hx hy hxy
  exact mul_pos
    (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 2)
      (unitChoquardRadialProfile_pos _))
      (unitChoquardRadialProfile_pos _)) hgap

end StrongCoupling.Pekar

end

section

namespace StrongCoupling.Pekar

theorem halfSpaceModeKernel_symmetric
    (n : ℝ³)
    (x y : ℝ³) :
    halfSpaceModeKernel n x y = halfSpaceModeKernel n y x := by
  have hs (z : ℝ³) :
      halfSpaceReflection n 0 z = normalReflection n z := by
    rw [halfSpaceReflection_apply]
    simp only [zero_smul, sub_zero, add_zero]
  have hcross : ‖x - normalReflection n y‖ =
      ‖y - normalReflection n x‖ := by
    have he := (halfSpaceReflection n 0).isometry.dist_eq
      x (halfSpaceReflection n 0 y)
    rw [halfSpaceReflection_involutive] at he
    simp only [dist_eq_norm] at he
    rw [← hs x, ← hs y]
    calc
      ‖x - halfSpaceReflection n 0 y‖ =
          ‖halfSpaceReflection n 0 x - y‖ := he.symm
      _ = ‖y - halfSpaceReflection n 0 x‖ := norm_sub_rev _ _
  unfold halfSpaceModeKernel
  rw [norm_sub_rev x y, hcross]
  ring

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

theorem halfSpaceModeRepresentative_odd
    (n : ℝ³) (hn : ‖n‖ = 1)
    (x : ℝ³) :
    halfSpaceModeRepresentative n (normalReflection n x) =
      -halfSpaceModeRepresentative n x := by
  have hae : (fun y => halfSpaceModeRepresentative n (normalReflection n y))
      =ᵐ[volume] (fun y => -halfSpaceModeRepresentative n y) := by
    have hne : ∀ᵐ y : ℝ³ ∂volume, y ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with y hy
    have hsy : normalReflection n y ≠ 0 := by
      intro hz
      have hnorm := congrArg (fun z : ℝ³ => ‖z‖) hz
      rw [(normalReflection n).norm_map] at hnorm
      exact hy (norm_eq_zero.mp (by simpa only [norm_zero] using hnorm))
    change -fderiv ℝ unitChoquardRepresentative
      (normalReflection n y) n = -(-fderiv ℝ unitChoquardRepresentative y n)
    rw [← halfSpaceModeProfile_eq_neg_derivative n hsy,
      ← halfSpaceModeProfile_eq_neg_derivative n hy,
      halfSpaceModeProfile_odd n hn, Complex.ofReal_neg]
  exact congrFun (continuous_eq_of_ae_eq_volume
    ((halfSpaceModeRepresentative_contDiff n).continuous.comp
      (normalReflection n).continuous)
    (halfSpaceModeRepresentative_contDiff n).continuous.neg hae) x

theorem halfSpaceModeDensity_odd
    (n : ℝ³) (hn : ‖n‖ = 1)
    (x : ℝ³) :
    (unitChoquardRepresentative (normalReflection n x)).re *
        (halfSpaceModeRepresentative n (normalReflection n x)).re =
      -((unitChoquardRepresentative x).re *
        (halfSpaceModeRepresentative n x).re) := by
  have hQ : unitChoquardRepresentative (normalReflection n x) =
      unitChoquardRepresentative x := by
    rw [unitChoquardRepresentative_radial_profile,
      unitChoquardRepresentative_radial_profile,
      (normalReflection n).norm_map]
  rw [hQ, halfSpaceModeRepresentative_odd n hn x, Complex.neg_re]
  ring

end StrongCoupling.Pekar

end

section

open MeasureTheory
namespace StrongCoupling.Pekar

def halfSpaceModeRealDensity (n : ℝ³)
    (x : ℝ³) : ℝ :=
  (unitChoquardRepresentative x).re *
    (halfSpaceModeRepresentative n x).re

lemma halfSpaceMode_crossDensity_ae (n : ℝ³) :
    crossDensity unitChoquard (halfSpaceModeSobolev n)
      =ᵐ[volume] halfSpaceModeRealDensity n := by
  filter_upwards [unitChoquard_zeroth_ae,
    halfSpaceModeSobolev_zeroth_ae n] with x hq hp
  unfold crossDensity halfSpaceModeRealDensity
    halfSpaceModeRepresentative
  rw [hq, hp]
  rw [unitChoquardRepresentative_radial_profile]
  simp only [Complex.star_def, Complex.conj_ofReal, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

lemma halfSpaceModeRealDensity_memLp_one (n : ℝ³) :
    MemLp (halfSpaceModeRealDensity n) 1 volume :=
  (memLp_congr_ae (halfSpaceMode_crossDensity_ae n)).mp
    (crossDensity_memLp_one unitChoquard
      (halfSpaceModeSobolev n))

lemma halfSpaceModeRealDensity_memLp_three (n : ℝ³) :
    MemLp (halfSpaceModeRealDensity n) 3 volume :=
  (memLp_congr_ae (halfSpaceMode_crossDensity_ae n)).mp
    (crossDensity_memLp_three unitChoquard
      (halfSpaceModeSobolev n))

lemma halfSpaceModeRealDensity_odd (n : ℝ³)
    (hn : ‖n‖ = 1) (x : ℝ³) :
    halfSpaceModeRealDensity n (normalReflection n x) =
      -halfSpaceModeRealDensity n x :=
  halfSpaceModeDensity_odd n hn x

end StrongCoupling.Pekar

end

section

open MeasureTheory
namespace StrongCoupling.Pekar

theorem halfSpaceMode_realCoulomb_split
    (n : ℝ³) (hn : ‖n‖ = 1)
    (x : ℝ³) :
    (∫ y, ‖x - y‖⁻¹ * halfSpaceModeRealDensity n y) =
      ∫ y in positiveNormalHalfSpace n,
        (‖x - y‖⁻¹ - ‖x - normalReflection n y‖⁻¹) *
          halfSpaceModeRealDensity n y := by
  let ρ := halfSpaceModeRealDensity n
  have hi : Integrable (fun y => ‖x - y‖⁻¹ * ρ y) volume :=
    integrable_real_coulombIntegrand
      (halfSpaceModeRealDensity_memLp_one n)
      (halfSpaceModeRealDensity_memLp_three n) x
  rw [integral_halfSpaceReflection_pair n hn 0 hi]
  apply setIntegral_congr_fun (isOpen_affinePositiveHalfSpace n 0).measurableSet
  intro y _
  have he : halfSpaceReflection n 0 y = normalReflection n y := by
    rw [halfSpaceReflection_apply]
    simp only [zero_smul, sub_zero, add_zero]
  change ‖x - y‖⁻¹ * ρ y +
    ‖x - halfSpaceReflection n 0 y‖⁻¹ * ρ (halfSpaceReflection n 0 y) =
      (‖x - y‖⁻¹ - ‖x - normalReflection n y‖⁻¹) * ρ y
  rw [he]
  dsimp only [ρ]
  rw [halfSpaceModeRealDensity_odd n hn]
  ring

end StrongCoupling.Pekar

end

section

open MeasureTheory
namespace StrongCoupling.Pekar

theorem halfSpaceMode_coulomb_halfSpace
    (n : ℝ³) (hn : ‖n‖ = 1)
    (x : ℝ³) :
    unitLinearizedCoulomb (halfSpaceModeSobolev n) x =
      ((∫ y in positiveNormalHalfSpace n,
        (‖x - y‖⁻¹ - ‖x - normalReflection n y‖⁻¹) *
          halfSpaceModeRealDensity n y : ℝ) : ℂ) := by
  have he : unitLinearizedCoulomb (halfSpaceModeSobolev n) x =
      coulombPotential (fun y => (halfSpaceModeRealDensity n y : ℂ)) x := by
    unfold unitLinearizedCoulomb coulombPotential
    apply integral_congr_ae
    filter_upwards [halfSpaceMode_crossDensity_ae n] with y hy
    rw [hy]
  rw [he, coulombPotential_ofReal,
    halfSpaceMode_realCoulomb_split n hn x]

end StrongCoupling.Pekar

end
