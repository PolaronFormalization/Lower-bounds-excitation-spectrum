module

public import StrongCoupling.Analysis.Riesz.Pairing
public import StrongCoupling.Analysis.Sobolev.ReflectionIntegral
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Hessian.Modes.OddTests
public import StrongCoupling.Classical.Hessian.Radial.RealForm
public import StrongCoupling.Classical.Hessian.Radial.Response

/-!
# The real linearized form on odd tests

Split the local and nonlocal contributions of an odd extension. The reflected
Coulomb kernel supplies the entire nonlocal term.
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
namespace StrongCoupling.Pekar

theorem oddTest_potential_split
    (n : ℝ³) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    (∫ x, (unitChoquardPotential x).re *
      (oddRealTest n φ x) ^ 2) =
      ∫ x in positiveNormalHalfSpace n,
        2 * (unitChoquardPotential x).re *
          (oddRealTest n φ x) ^ 2 := by
  let F := oddRealTest n φ
  have hF : Continuous F := (oddRealTest_smooth n φ).continuous
  have hc : Continuous (fun x => (unitChoquardPotential x).re * F x ^ 2) :=
    (Complex.continuous_re.comp unitChoquardPotential_continuous).mul (hF.pow 2)
  have hi : Integrable (fun x => (unitChoquardPotential x).re * F x ^ 2) volume :=
    hc.integrable_of_hasCompactSupport (by
      change HasCompactSupport (fun x => (unitChoquardPotential x).re * F x ^ 2)
      have hs : HasCompactSupport (fun x => F x ^ 2) :=
        (oddRealTest_compact n φ).comp_left
          (g := fun v : ℝ => v ^ 2) (by norm_num)
      exact hs.mul_left)
  rw [integral_halfSpaceReflection_pair n hn 0 hi]
  apply setIntegral_congr_fun (isOpen_affinePositiveHalfSpace n 0).measurableSet
  intro x _
  have hs : halfSpaceReflection n 0 x = normalReflection n x := by
    rw [halfSpaceReflection_apply]
    simp only [zero_smul, sub_zero, add_zero]
  have hV : (unitChoquardPotential (normalReflection n x)).re =
      (unitChoquardPotential x).re := by
    rw [unitChoquardPotential_radial_real,
      unitChoquardPotential_radial_real,
      (normalReflection n).norm_map]
  change (unitChoquardPotential x).re * F x ^ 2 +
    (unitChoquardPotential (halfSpaceReflection n 0 x)).re *
      F (halfSpaceReflection n 0 x) ^ 2 =
        2 * (unitChoquardPotential x).re * F x ^ 2
  dsimp only [F]
  rw [hs, hV, oddRealTest_odd]
  ring

end StrongCoupling.Pekar

end

section

open MeasureTheory
namespace StrongCoupling.Pekar

theorem oddRealTestExtension_local_form_split
    (n : ℝ³) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    let g := RealWeakSpace.toComplex (oddRealTestExtension n φ)
    ‖g.val (MultiIndex.zero 1)‖ ^ 2 +
        (∑ j : Fin 3, ‖g.val (firstIndex j)‖ ^ 2) -
        (∫ x, (unitChoquardPotential x).re *
          (oddRealTest n φ x) ^ 2) =
      2 * (‖halfSpaceL2Restriction n (g.val (MultiIndex.zero 1))‖ ^ 2 +
        (∑ j : Fin 3,
          ‖halfSpaceL2Restriction n (g.val (firstIndex j))‖ ^ 2) -
        ∫ x in positiveNormalHalfSpace n,
          (unitChoquardPotential x).re *
            (oddRealTest n φ x) ^ 2) := by
  dsimp only
  let g := RealWeakSpace.toComplex (oddRealTestExtension n φ)
  have ho := oddRealTestExtension_odd n φ
  have hm := oddSobolev_mass_norm_sq_halfSpace n hn g ho
  have hg := oddSobolev_gradient_norm_sq_halfSpace n hn g ho
  have hv := oddTest_potential_split n hn φ
  simp_rw [mul_assoc] at hv
  rw [integral_const_mul] at hv
  linear_combination hm + hg - hv

end StrongCoupling.Pekar

end

section

open MeasureTheory Set
namespace StrongCoupling.Pekar

theorem oddTest_coulomb_pairing_eq_kernel
    (n : ℝ³) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    (∫ x, oddTestDensity n φ x *
      ∫ y, ‖x - y‖⁻¹ * oddTestDensity n φ y) =
      ∫ x in positiveNormalHalfSpace n,
        ∫ y in positiveNormalHalfSpace n,
          halfSpaceModeKernel n x y *
            oddRealTest n φ x *
            oddRealTest n φ y := by
  rw [coulombPairing_eq_odd_halfSpace n hn
    (oddTestDensity_memLp_one n φ)
    (oddTestDensity_memLp_three n φ)
    (oddTestDensity_odd n hn φ)]
  apply setIntegral_congr_fun (isOpen_affinePositiveHalfSpace n 0).measurableSet
  intro x _
  apply setIntegral_congr_fun (isOpen_affinePositiveHalfSpace n 0).measurableSet
  intro y _
  unfold oddTestDensity halfSpaceModeKernel
  dsimp only
  rw [unitChoquardRepresentative_radial_profile,
    unitChoquardRepresentative_radial_profile]
  simp only [Complex.ofReal_re]
  ring

end StrongCoupling.Pekar

end

section

open MeasureTheory
namespace StrongCoupling.Pekar

lemma oddRealTestExtension_crossDensity_ae
    (n : ℝ³) (φ : HalfSpaceCompactTest n) :
    crossDensity unitChoquard
      (RealWeakSpace.toComplex (oddRealTestExtension n φ))
      =ᵐ[volume] oddTestDensity n φ := by
  filter_upwards [unitChoquard_zeroth_ae,
    oddRealTestExtension_zeroth_ae n φ] with x hq hf
  unfold crossDensity oddTestDensity
  rw [hq, hf, unitChoquardRepresentative_radial_profile]
  simp only [Complex.star_def, Complex.conj_ofReal, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem oddRealTestExtension_coulomb_real
    (n : ℝ³) (φ : HalfSpaceCompactTest n)
    (x : ℝ³) :
    unitLinearizedCoulomb
      (RealWeakSpace.toComplex (oddRealTestExtension n φ)) x =
      ((∫ y, ‖x - y‖⁻¹ * oddTestDensity n φ y : ℝ) : ℂ) := by
  have he : unitLinearizedCoulomb
      (RealWeakSpace.toComplex (oddRealTestExtension n φ)) x =
      coulombPotential (fun y => (oddTestDensity n φ y : ℂ)) x := by
    unfold unitLinearizedCoulomb coulombPotential
    apply integral_congr_ae
    filter_upwards [oddRealTestExtension_crossDensity_ae n φ] with y hy
    rw [hy]
  rw [he, coulombPotential_ofReal]

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

private lemma real_source_inner_algebra (a b c d : ℝ) :
    (⟪(a : ℂ) * (b : ℂ) + (2 : ℂ) * ((c : ℂ) * (d : ℂ)),
      (b : ℂ)⟫_ℂ).re = a * b ^ 2 + 2 * ((d * b) * c) := by
  have he : (a : ℂ) * (b : ℂ) + (2 : ℂ) * ((c : ℂ) * (d : ℂ)) =
      ((a * b + 2 * c * d : ℝ) : ℂ) := by
    push_cast
    ring
  rw [he, RCLike.inner_apply', Complex.conj_ofReal,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

theorem oddRealTestExtension_source_pairing
    (n : ℝ³) (φ : HalfSpaceCompactTest n) :
    (⟪unitLinearizedSource
        (RealWeakSpace.toComplex (oddRealTestExtension n φ)),
      (RealWeakSpace.toComplex (oddRealTestExtension n φ)).val
        (MultiIndex.zero 1)⟫_ℂ).re =
      (∫ x, (unitChoquardPotential x).re *
        (oddRealTest n φ x) ^ 2) +
      2 * (∫ x, oddTestDensity n φ x *
        ∫ y, ‖x - y‖⁻¹ * oddTestDensity n φ y) := by
  let g := RealWeakSpace.toComplex (oddRealTestExtension n φ)
  let F := oddRealTest n φ
  let ρ := oddTestDensity n φ
  have hρ₁ := oddTestDensity_memLp_one n φ
  have hρ₃ := oddTestDensity_memLp_three n φ
  have hVcont : Continuous (fun x => (unitChoquardPotential x).re * F x ^ 2) :=
    (Complex.continuous_re.comp unitChoquardPotential_continuous).mul
      ((oddRealTest_smooth n φ).continuous.pow 2)
  have hVi : Integrable (fun x => (unitChoquardPotential x).re * F x ^ 2) volume :=
    hVcont.integrable_of_hasCompactSupport (by
      have hs : HasCompactSupport (fun x => F x ^ 2) :=
        (oddRealTest_compact n φ).comp_left
          (g := fun v : ℝ => v ^ 2) (by norm_num)
      exact hs.mul_left)
  have hCi : Integrable (fun x => ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y) volume := by
    have hi := (integrable_real_coulombPairing hρ₁ hρ₁ hρ₃).integral_prod_left
    convert hi using 1
    funext x
    exact (integral_const_mul _ _).symm
  have hinner : (⟪unitLinearizedSource g,
      g.val (MultiIndex.zero 1)⟫_ℂ).re =
      ∫ x, ((⟪unitLinearizedSource g x,
        g.val (MultiIndex.zero 1) x⟫_ℂ).re) := by
    rw [L2.inner_def]
    exact (integral_re (L2.integrable_inner (𝕜 := ℂ)
      (unitLinearizedSource g) (g.val (MultiIndex.zero 1)))).symm
  rw [hinner]
  have hpoint : (fun x => (⟪unitLinearizedSource g x,
        g.val (MultiIndex.zero 1) x⟫_ℂ).re) =ᵐ[volume]
      (fun x => (unitChoquardPotential x).re * F x ^ 2 +
        2 * (ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y)) := by
    filter_upwards [unitLinearizedSource_ae g,
      oddRealTestExtension_zeroth_ae n φ] with x hs hf
    rw [hs, hf, oddRealTestExtension_coulomb_real n φ x,
      unitChoquardPotential_radial_real,
      unitChoquardRepresentative_radial_profile]
    have hρx : ρ x = unitChoquardRadialProfile ‖x‖ * F x := by
      dsimp only [ρ, oddTestDensity]
      rw [unitChoquardRepresentative_radial_profile, Complex.ofReal_re]
    rw [hρx]
    change (⟪(unitChoquardRadialPotential ‖x‖ : ℂ) * (F x : ℂ) +
      (2 : ℂ) * (((∫ y, ‖x - y‖⁻¹ * ρ y : ℝ) : ℂ) *
        (unitChoquardRadialProfile ‖x‖ : ℂ)), (F x : ℂ)⟫_ℂ).re = _
    exact real_source_inner_algebra _ _ _ _
  rw [integral_congr_ae hpoint]
  rw [integral_add hVi (hCi.const_mul 2), integral_const_mul]

end StrongCoupling.Pekar

end

section

open MeasureTheory
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

theorem oddRealTestExtension_form_eq_halfSpace
    (n : ℝ³) (hn : ‖n‖ = 1)
    (φ : HalfSpaceCompactTest n) :
    unitLinearizedRealForm
      (oddRealTestExtension n φ)
      (oddRealTestExtension n φ) =
      2 * (‖halfSpaceL2Restriction n
          ((RealWeakSpace.toComplex (oddRealTestExtension n φ)).val
            (MultiIndex.zero 1))‖ ^ 2 +
          (∑ j : Fin 3,
            ‖halfSpaceL2Restriction n
              ((RealWeakSpace.toComplex (oddRealTestExtension n φ)).val
                (firstIndex j))‖ ^ 2) -
          (∫ x in positiveNormalHalfSpace n,
            (unitChoquardPotential x).re *
              (oddRealTest n φ x) ^ 2) -
          (∫ x in positiveNormalHalfSpace n,
            ∫ y in positiveNormalHalfSpace n,
              halfSpaceModeKernel n x y *
                oddRealTest n φ x *
                oddRealTest n φ y)) := by
  let h := oddRealTestExtension n φ
  let g := RealWeakSpace.toComplex h
  have hform : unitLinearizedRealForm h h =
      ‖g.val (MultiIndex.zero 1)‖ ^ 2 +
        (∑ j : Fin 3, ‖g.val (firstIndex j)‖ ^ 2) -
        (⟪unitLinearizedSource g,
          g.val (MultiIndex.zero 1)⟫_ℂ).re := by
    unfold unitLinearizedRealForm unitLinearizedTestPairing
    rw [Complex.sub_re, Complex.add_re,
      inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    change ((‖gradientMap g‖ : ℂ) ^ 2).re +
      ((‖g.val (MultiIndex.zero 1)‖ : ℂ) ^ 2).re -
      (⟪unitLinearizedSource g,
        g.val (MultiIndex.zero 1)⟫_ℂ).re = _
    simp only [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [gradientMap_apply]
    ring
  have hlocal := oddRealTestExtension_local_form_split n hn φ
  dsimp only at hlocal
  have hsource := oddRealTestExtension_source_pairing n φ
  have hnonlocal := oddTest_coulomb_pairing_eq_kernel n hn φ
  dsimp only
  linear_combination hform + hlocal - hsource - 2 * hnonlocal

end StrongCoupling.Pekar

end
