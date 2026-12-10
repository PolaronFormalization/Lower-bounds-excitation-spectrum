module

public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Riesz.Potential
public import StrongCoupling.Analysis.Riesz.RealDensities
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Functional.CrossDensity
public import StrongCoupling.Classical.Functional.Polarization
public import StrongCoupling.Classical.Functional.Virial
public import StrongCoupling.Classical.Minimizers.Existence
public import StrongCoupling.Classical.Reflection.FirstVariation
public import StrongCoupling.Classical.Reflection.MinimizerModulus

/-!
# The weak Euler equation for a minimizer

The Coulomb potential is a bounded multiplier. Its pairing identifies the
potential term in the first variation and the virial identity gives the
multiplier.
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
open scoped ENNReal InnerProductSpace
namespace StrongCoupling.Pekar

def eulerPotential (u : WeakSpace 1) (x : ℝ³) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * coulombPotential (fun y => (electronDensity u y : ℂ)) x

lemma eulerPotential_eq_ofReal (u : WeakSpace 1) (x : ℝ³) :
    eulerPotential u x =
      (((1 / (2 * Real.pi)) * ∫ y, ‖x - y‖⁻¹ * electronDensity u y : ℝ) : ℂ) := by
  unfold eulerPotential
  rw [coulombPotential_ofReal]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]

lemma eulerPotential_im (u : WeakSpace 1) (x : ℝ³) :
    (eulerPotential u x).im = 0 := by
  rw [eulerPotential_eq_ofReal]
  rfl

lemma eulerPotential_continuous (u : WeakSpace 1) :
    Continuous (eulerPotential u) :=
  (ContinuousLinearMap.lsmul ℂ ℂ (E := ℂ) (1 / (2 * Real.pi) : ℂ)).continuous.comp
    (coulombPotential_continuous_vanishes
      (memLp_electronDensity_one u).ofReal
      (memLp_electronDensity_three u).ofReal).1

lemma eulerPotential_memLp_top (u : WeakSpace 1) :
    MemLp (eulerPotential u) ∞ volume := by
  have hC : MemLp (coulombPotential (fun y => (electronDensity u y : ℂ))) ∞
      (volume : Measure ℝ³) := coulombPotential_memLp_top
    (memLp_electronDensity_one u).ofReal
    (memLp_electronDensity_three u).ofReal
  have h := hC.const_smul (1 / (2 * Real.pi) : ℂ)
  change MemLp (fun x : ℝ³ => (1 / (2 * Real.pi) : ℂ) *
    coulombPotential (fun y => (electronDensity u y : ℂ)) x) ∞
      (volume : Measure ℝ³) at h
  change MemLp (fun x => (1 / (2 * Real.pi) : ℂ) *
    coulombPotential (fun y => (electronDensity u y : ℂ)) x) ∞ volume
  exact h

lemma potentialMul_memLp (u : WeakSpace 1) (h : L²₃) :
    MemLp (fun x => eulerPotential u x * h x) 2 volume :=
  (eulerPotential_memLp_top u).mul (Lp.memLp h)

def potentialMul (u : WeakSpace 1) (h : L²₃) : L²₃ :=
  (potentialMul_memLp u h).toLp (fun x => eulerPotential u x * h x)

lemma potentialMul_ae (u : WeakSpace 1) (h : L²₃) :
    potentialMul u h =ᵐ[volume] (fun x => eulerPotential u x * h x) :=
  (potentialMul_memLp u h).coeFn_toLp

def potentialTimesElectron (u : WeakSpace 1) : L²₃ :=
  potentialMul u (u.val (MultiIndex.zero 1))

private lemma re_inner_potentialTimesElectron (u h : WeakSpace 1) :
    (⟪potentialTimesElectron u, h.val (MultiIndex.zero 1)⟫_ℂ).re =
      (1 / (2 * Real.pi)) * coulombPairing (crossDensity u h) (electronDensity u) := by
  have he := Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ)
    (potentialTimesElectron u) (h.val (MultiIndex.zero 1)))
  change (∫ x, (⟪potentialTimesElectron u x, h.val (MultiIndex.zero 1) x⟫_ℂ).re) =
    (∫ x, ⟪potentialTimesElectron u x, h.val (MultiIndex.zero 1) x⟫_ℂ).re at he
  rw [L2.inner_def, ← he]
  calc
    _ = ∫ x, (1 / (2 * Real.pi)) * (crossDensity u h x *
        ∫ y, ‖x - y‖⁻¹ * electronDensity u y) := by
      apply integral_congr_ae
      filter_upwards [potentialMul_ae u (u.val (MultiIndex.zero 1))] with x hx
      change potentialTimesElectron u x = eulerPotential u x *
        u.val (MultiIndex.zero 1) x at hx
      change (⟪potentialTimesElectron u x, h.val (MultiIndex.zero 1) x⟫_ℂ).re =
        (1 / (2 * Real.pi)) * (crossDensity u h x *
          ∫ y, ‖x - y‖⁻¹ * electronDensity u y)
      rw [hx, RCLike.inner_apply', eulerPotential_eq_ofReal]
      change (star (((((1 / (2 * Real.pi)) *
        ∫ y, ‖x - y‖⁻¹ * electronDensity u y : ℝ) : ℂ) *
          u.val (MultiIndex.zero 1) x)) * h.val (MultiIndex.zero 1) x).re =
        (1 / (2 * Real.pi)) *
          ((star (u.val (MultiIndex.zero 1) x) * h.val (MultiIndex.zero 1) x).re *
            ∫ y, ‖x - y‖⁻¹ * electronDensity u y)
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      ring
    _ = _ := integral_const_mul _ _

/-- The exact interaction variation pairing, with U_u=(2π)⁻¹ Cρ_u. -/
theorem eulerPotential_pairing (u h : WeakSpace 1) :
    2 * (⟪optimalField u, crossDensityField u h⟫_ℂ).re =
      (⟪potentialTimesElectron u, h.val (MultiIndex.zero 1)⟫_ℂ).re := by
  have hp := re_inner_densityValue
    (memLp_electronDensity_one u) (memLp_electronDensity_three u)
    (crossDensity_memLp_one u h) (crossDensity_memLp_three u h)
  rw [← optimalField_eq_densityValue u] at hp
  change (⟪optimalField u, crossDensityField u h⟫_ℂ).re =
    (1 / (4 * Real.pi)) * coulombPairing (electronDensity u) (crossDensity u h) at hp
  rw [coulombPairing_symm (memLp_electronDensity_one u)
    (memLp_electronDensity_three u) (crossDensity_memLp_one u h)
    (crossDensity_memLp_three u h)] at hp
  rw [hp, re_inner_potentialTimesElectron]
  field_simp [Real.pi_ne_zero]
  ring

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
open scoped InnerProductSpace
namespace StrongCoupling.Pekar

/-- The complex weak equation −Δu−U_u u=3e(1)u. Inner products are linear in the test
vector, and U has the coefficient 1/(2π). -/
theorem weak_euler_equation_of_minimizer (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) (h : WeakSpace 1) :
    ⟪gradientMap u, gradientMap h⟫_ℂ -
      ⟪potentialTimesElectron u, h.val (MultiIndex.zero 1)⟫_ℂ =
      ((3 * massEnergy 1 : ℝ) : ℂ) *
        ⟪u.val (MultiIndex.zero 1), h.val (MultiIndex.zero 1)⟫_ℂ := by
  have hreal (g : WeakSpace 1) :
      (⟪gradientMap u, gradientMap g⟫_ℂ).re -
        (⟪potentialTimesElectron u, g.val (MultiIndex.zero 1)⟫_ℂ).re =
        3 * massEnergy 1 *
          (⟪u.val (MultiIndex.zero 1), g.val (MultiIndex.zero 1)⟫_ℂ).re := by
    have ht := first_variation_of_minimizer u g hmass henergy
    rw [eulerPotential_pairing] at ht
    exact ht
  have hi := hreal (Complex.I • h)
  have hcoord : (Complex.I • h).val (MultiIndex.zero 1) =
      Complex.I • h.val (MultiIndex.zero 1) := rfl
  rw [map_smul, hcoord] at hi
  simp only [inner_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub] at hi
  apply Complex.ext
  · simpa only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] using hreal h
  · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    linarith [hi]

/-- Taking the modulus gives a normalized minimizer in the nonnegative cone of real H¹. -/
theorem exists_real_nonnegative_minimizer : ∃ v : RealWeakSpace 1,
    (∀ᵐ x ∂volume, 0 ≤ (v.val (MultiIndex.zero 1) x).re) ∧
      ‖v.val (MultiIndex.zero 1)‖ ^ 2 = 1 ∧
      electronEnergy (RealWeakSpace.toComplex v) = massEnergy 1 := by
  obtain ⟨u, hm, he⟩ := exists_minimizer
  obtain ⟨v, hv, hpos, hmass, henergy, hkin⟩ := exists_modulus_minimizer u hm he
  exact ⟨v, hpos, hmass, henergy.trans he⟩

end StrongCoupling.Pekar

end
