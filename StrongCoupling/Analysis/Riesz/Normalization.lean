module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Riesz.DensityApproximation
public import StrongCoupling.Analysis.Riesz.Duality
public import StrongCoupling.Analysis.Riesz.Fourier
public import StrongCoupling.Analysis.Riesz.Pairing
public import StrongCoupling.Analysis.Riesz.RealDensities
public import StrongCoupling.Analysis.Riesz.TestEnergy
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Riesz.Interpolation

/-!
# The dual potential of an integrable L³ density
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter
open scoped ENNReal NNReal
namespace StrongCoupling.Analysis.Riesz
local instance normalizationThree : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
private lemma sixFifths_coe : ((6 / 5 : ℝ≥0) : ℝ≥0∞) = (6 / 5 : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0)]
  norm_num
local instance normalizationSixFifths : Fact (1 ≤ (6 / 5 : ℝ≥0∞)) := ⟨by
  rw [← sixFifths_coe]
  exact_mod_cast (show (1 : ℝ≥0) ≤ 6 / 5 by
    exact_mod_cast (show (1 : ℝ) ≤ 6 / 5 by norm_num))⟩

lemma coulombKernel_eq_coulombKernel (x : ℝ³) :
    coulombKernel x = (1 / (4 * Real.pi)) * ‖x‖⁻¹ := by
  simp only [coulombKernel, one_div, mul_inv_rev]
  exact mul_comm _ _

theorem coulombQuadraticPairing_ofReal_re {ρ : ℝ³ → ℝ}
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume) :
    (coulombQuadraticPairing (fun x => (ρ x : ℂ))).re =
      ∫ x, ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y := by
  have hC₁ : MemLp (fun x => (ρ x : ℂ)) 1 volume := h₁.ofReal
  have hC₃ : MemLp (fun x => (ρ x : ℂ)) 3 volume := h₃.ofReal
  have hi : Integrable (fun x => star (ρ x : ℂ) *
      coulombPotential (fun y => (ρ y : ℂ)) x) volume :=
    hC₁.star.integrable_mul (coulombPotential_memLp_top hC₁ hC₃)
  have he := Complex.reCLM.integral_comp_comm hi
  change (∫ x, (star (ρ x : ℂ) * coulombPotential (fun y => (ρ y : ℂ)) x).re) =
    (coulombQuadraticPairing (fun x => (ρ x : ℂ))).re at he
  rw [← he]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  change (star (ρ x : ℂ) * coulombPotential (fun y => (ρ y : ℂ)) x).re =
    ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y
  rw [coulombPotential_ofReal]
  simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem integral_coulombKernel_realTest (φ : Test)
    (hreal : ∀ x, (φ.val x).im = 0) :
    (∫ q : ℝ³ × ℝ³,
      (φ.val q.1).re * (φ.val q.2).re * coulombKernel (q.1 - q.2)) =
        (1 / (4 * Real.pi)) * (coulombQuadraticPairing φ.val).re := by
  let ρ := fun x : ℝ³ => (φ.val x).re
  have h₁ : MemLp ρ 1 volume :=
    (φ.val.memLp 1 volume).continuousLinearMap_comp Complex.reCLM
  have h₃ : MemLp ρ 3 volume :=
    (φ.val.memLp 3 volume).continuousLinearMap_comp Complex.reCLM
  have hφ : (fun x => (ρ x : ℂ)) = (φ.val : ℝ³ → ℂ) := by
    funext x
    apply Complex.ext <;> simp [ρ, hreal]
  have hEnergy := coulombQuadraticPairing_ofReal_re h₁ h₃
  rw [hφ] at hEnergy
  have hi := (realTest_square_pairing φ hreal).1
  rw [Measure.volume_eq_prod ℝ³ ℝ³,
    integral_prod _ hi]
  calc
    _ = ∫ x, (1 / (4 * Real.pi)) *
        (ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y) := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      calc
        _ = ∫ y, ((1 / (4 * Real.pi)) * ρ x) * (‖x - y‖⁻¹ * ρ y) := by
          apply integral_congr_ae
          exact Eventually.of_forall (fun y => by
            change ρ x * ρ y * coulombKernel (x - y) =
              ((1 / (4 * Real.pi)) * ρ x) * (‖x - y‖⁻¹ * ρ y)
            rw [coulombKernel_eq_coulombKernel]
            ring)
        _ = _ := by rw [integral_const_mul]; ring
    _ = (1 / (4 * Real.pi)) * (∫ x, ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y) := integral_const_mul _ _
    _ = _ := congrArg (fun t : ℝ => (1 / (4 * Real.pi)) * t) hEnergy.symm

theorem norm_realTest_sq_coulomb (φ : Test)
    (hreal : ∀ x, (φ.val x).im = 0) :
    ‖testConvolutionLp φ‖ ^ 2 =
      (1 / (4 * Real.pi)) * (coulombQuadraticPairing φ.val).re :=
  (realTest_square_pairing φ hreal).2.trans (integral_coulombKernel_realTest φ hreal)

theorem norm_dual_realTest_sq_coulomb (φ : Test)
    (hreal : ∀ x, (φ.val x).im = 0) :
    ‖dualSobolevOperator (Test.toLp (6 / 5) φ)‖ ^ 2 =
      (1 / (4 * Real.pi)) * (coulombQuadraticPairing φ.val).re := by
  rw [dualSobolevOperator_test]
  exact norm_realTest_sq_coulomb φ hreal

end StrongCoupling.Analysis.Riesz

end

section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace StrongCoupling.Analysis.Riesz

private lemma sixFifths_coe_RieszDensityCoulombIdentity : ((6 / 5 : ℝ≥0) : ℝ≥0∞) = (6 / 5 : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0)]
  norm_num
local instance normalizationThree2 : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance normalizationSixFifths2 : Fact (1 ≤ (6 / 5 : ℝ≥0∞)) := ⟨by
  rw [← sixFifths_coe_RieszDensityCoulombIdentity]
  exact_mod_cast (show (1 : ℝ≥0) ≤ 6 / 5 by
    exact_mod_cast (show (1 : ℝ) ≤ 6 / 5 by norm_num))⟩

/-- The exact Coulomb normalization holds for arbitrary signed real densities;
nonnegativity is unnecessary. -/
theorem norm_dual_density_sq_coulomb
    {ρ : ℝ³ → ℝ}
    (h1 : MemLp ρ 1 volume) (h3 : MemLp ρ 3 volume) :
    ‖dualSobolevOperator
        ((memLp_sixFifths_of_one_three h1 h3).ofReal (K := ℂ)
          |>.toLp (fun x => (ρ x : ℂ)))‖ ^ 2 =
      (1 / (4 * Real.pi)) * (coulombQuadraticPairing (fun x => (ρ x : ℂ))).re := by
  obtain ⟨φ, hreal, ht1, ht3, ht65⟩ := exists_real_coulombDensity_approximation ρ h1 h3
  have hc1 (n : ℕ) : MemLp ((φ n).val : ℝ³ → ℂ) 1 volume :=
    (φ n).val.memLp 1 volume
  have hc3 (n : ℕ) : MemLp ((φ n).val : ℝ³ → ℂ) 3 volume :=
    (φ n).val.memLp 3 volume
  have he1 (n : ℕ) : (hc1 n).toLp (φ n).val = Test.toLp 1 (φ n) :=
    Lp.ext ((hc1 n).coeFn_toLp.trans (Test.toLp_ae 1 (φ n)).symm)
  have he3 (n : ℕ) : (hc3 n).toLp (φ n).val = Test.toLp 3 (φ n) :=
    Lp.ext ((hc3 n).coeFn_toLp.trans (Test.toLp_ae 3 (φ n)).symm)
  have ht1' : Tendsto (fun n => (hc1 n).toLp (φ n).val) atTop
      (𝓝 (h1.ofReal (K := ℂ) |>.toLp (fun x => (ρ x : ℂ)))) := by
    simpa only [he1] using ht1
  have ht3' : Tendsto (fun n => (hc3 n).toLp (φ n).val) atTop
      (𝓝 (h3.ofReal (K := ℂ) |>.toLp (fun x => (ρ x : ℂ)))) := by
    simpa only [he3] using ht3
  have he := tendsto_coulombQuadraticPairing hc1 hc3 h1.ofReal h3.ofReal ht1' ht3'
  have heR := ((Complex.continuous_re.tendsto _).comp he).const_mul (1 / (4 * Real.pi))
  have hn := ((dualSobolevOperator.continuous.tendsto _).comp ht65).norm.pow 2
  simp only [Function.comp_def] at hn
  have hEq : (fun n => ‖dualSobolevOperator
        (Test.toLp (6 / 5) (φ n))‖ ^ 2) =
      (fun n => (1 / (4 * Real.pi)) * (coulombQuadraticPairing (φ n).val).re) :=
    funext (fun n => norm_dual_realTest_sq_coulomb (φ n) (hreal n))
  rw [hEq] at hn
  exact tendsto_nhds_unique hn heR

/-- The same identity in ordinary real spatial integrals. -/
theorem norm_dual_density_sq_integral
    {ρ : ℝ³ → ℝ}
    (h1 : MemLp ρ 1 volume) (h3 : MemLp ρ 3 volume) :
    ‖dualSobolevOperator
        ((memLp_sixFifths_of_one_three h1 h3).ofReal (K := ℂ)
          |>.toLp (fun x => (ρ x : ℂ)))‖ ^ 2 =
      (1 / (4 * Real.pi)) * ∫ x, ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y := by
  rw [norm_dual_density_sq_coulomb h1 h3, coulombQuadraticPairing_ofReal_re h1 h3]

end StrongCoupling.Analysis.Riesz

end
