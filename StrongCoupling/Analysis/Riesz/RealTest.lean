module

public import StrongCoupling.Analysis.Riesz.DensityApproximation
public import StrongCoupling.Analysis.Riesz.Duality

/-!
# Reality of the potential of a real density
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2 StrongCoupling.Analysis.Sobolev

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace StrongCoupling.Analysis.Riesz

private lemma sixFifths_coe : ((6 / 5 : ℝ≥0) : ℝ≥0∞) = (6 / 5 : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0)]
  norm_num
local instance instRieszRealDensity1 : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance instRieszRealDensity2 : Fact (1 ≤ (6 / 5 : ℝ≥0∞)) := ⟨by
  rw [← sixFifths_coe]
  exact_mod_cast (show (1 : ℝ≥0) ≤ 6 / 5 by
    exact_mod_cast (show (1 : ℝ) ≤ 6 / 5 by norm_num))⟩

theorem testConvolution_im_eq_zero (φ : Test)
    (hreal : ∀ x, (φ.val x).im = 0) (x : ℝ³) :
    (testConvolution φ x).im = 0 := by
  have he := Complex.imCLM.integral_comp_comm (integrable_testConvolution_integrand φ x)
  change (∫ a, (rieszKernel a • φ.val (x - a)).im) =
    (∫ a, rieszKernel a • φ.val (x - a)).im at he
  rw [testConvolution_apply, ← he]
  simp only [Complex.smul_im, hreal, smul_zero, integral_zero]

def imaginaryLp : L²₃ →L[ℝ]
    Lp ℝ 2 (volume : Measure ℝ³) :=
  Complex.imCLM.compLpL 2 volume

private lemma imaginaryLp_dual_test_zero (φ : Test)
    (hreal : ∀ x, (φ.val x).im = 0) :
    imaginaryLp (dualSobolevOperator (Test.toLp (6 / 5) φ)) = 0 := by
  apply Lp.ext
  filter_upwards [Complex.imCLM.coeFn_compLpL (p := 2) (μ := volume)
      (dualSobolevOperator (Test.toLp (6 / 5) φ)),
    dualSobolevOperator_test_ae φ,
    Lp.coeFn_zero ℝ 2 (volume : Measure ℝ³)] with x hi hr hz
  change imaginaryLp (dualSobolevOperator (Test.toLp (6 / 5) φ)) x =
    (dualSobolevOperator (Test.toLp (6 / 5) φ) x).im at hi
  rw [hi, hr, hz]
  exact testConvolution_im_eq_zero φ hreal x

/-- Approximation by real compact tests shows that real densities generate real fields. -/
theorem dual_realDensity_im_ae {ρ : ℝ³ → ℝ}
    (h1 : MemLp ρ 1 volume) (h3 : MemLp ρ 3 volume) :
    ∀ᵐ x ∂volume, (dualSobolevOperator
      ((memLp_sixFifths_of_one_three h1 h3).ofReal (K := ℂ)
        |>.toLp (fun y => (ρ y : ℂ))) x).im = 0 := by
  obtain ⟨φ, hreal, _, _, ht⟩ := exists_real_coulombDensity_approximation ρ h1 h3
  let u := dualSobolevOperator
    ((memLp_sixFifths_of_one_three h1 h3).ofReal (K := ℂ)
      |>.toLp (fun y => (ρ y : ℂ)))
  have hlim := (imaginaryLp.continuous.tendsto u).comp
    ((dualSobolevOperator.continuous.tendsto _).comp ht)
  have heq : (fun n => imaginaryLp (dualSobolevOperator
      (Test.toLp (6 / 5) (φ n)))) =
      (fun _ : ℕ => (0 : Lp ℝ 2 (volume : Measure ℝ³))) :=
    funext (fun n => imaginaryLp_dual_test_zero (φ n) (hreal n))
  simp only [Function.comp_def] at hlim
  rw [heq] at hlim
  have hz : imaginaryLp u = 0 := tendsto_nhds_unique hlim tendsto_const_nhds
  have hi := Complex.imCLM.coeFn_compLpL (p := 2) (μ := volume) u
  change imaginaryLp u =ᵐ[volume] (fun x => (u x).im) at hi
  rw [hz] at hi
  exact hi.symm.trans (Lp.coeFn_zero ℝ 2 volume)

end StrongCoupling.Analysis.Riesz

end
