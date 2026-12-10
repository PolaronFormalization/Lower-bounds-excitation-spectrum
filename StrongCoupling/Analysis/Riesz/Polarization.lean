module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Riesz.Fourier
public import StrongCoupling.Analysis.Riesz.Normalization
public import StrongCoupling.Analysis.Riesz.Pairing
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Riesz.Interpolation

/-!
# The bilinear Coulomb identity for signed densities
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
open scoped ENNReal NNReal InnerProductSpace
namespace StrongCoupling.Analysis.Riesz
local instance polarizationThree : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
private lemma sixFifths_coe : ((6 / 5 : ℝ≥0) : ℝ≥0∞) = (6 / 5 : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0)]
  norm_num
local instance polarizationSixFifths : Fact (1 ≤ (6 / 5 : ℝ≥0∞)) := ⟨by
  rw [← sixFifths_coe]
  exact_mod_cast (show (1 : ℝ≥0) ≤ 6 / 5 by
    exact_mod_cast (show (1 : ℝ) ≤ 6 / 5 by norm_num))⟩

lemma integrable_coulombPairing_outer {ρ σ : ℝ³ → ℝ}
    (hρ : MemLp ρ 1 volume) (hσ₁ : MemLp σ 1 volume) (hσ₃ : MemLp σ 3 volume) :
    Integrable (fun x => ρ x * ∫ y, ‖x - y‖⁻¹ * σ y) volume := by
  have h := (integrable_real_coulombPairing hρ hσ₁ hσ₃).integral_prod_left
  simpa only [integral_const_mul] using h

lemma coulombPairing_symm {ρ σ : ℝ³ → ℝ}
    (hρ₁ : MemLp ρ 1 volume) (hρ₃ : MemLp ρ 3 volume)
    (hσ₁ : MemLp σ 1 volume) (hσ₃ : MemLp σ 3 volume) :
    coulombPairing ρ σ = coulombPairing σ ρ :=
  real_coulombPairing_symmetric hρ₁ hρ₃ hσ₁ hσ₃

lemma coulombPairing_add_left {ρ σ τ : ℝ³ → ℝ}
    (hρ : MemLp ρ 1 volume) (hσ : MemLp σ 1 volume)
    (hτ₁ : MemLp τ 1 volume) (hτ₃ : MemLp τ 3 volume) :
    coulombPairing (ρ + σ) τ = coulombPairing ρ τ + coulombPairing σ τ := by
  unfold coulombPairing
  simp only [Pi.add_apply, add_mul]
  exact integral_add (integrable_coulombPairing_outer hρ hτ₁ hτ₃)
    (integrable_coulombPairing_outer hσ hτ₁ hτ₃)

lemma coulombPairing_add_right {ρ σ τ : ℝ³ → ℝ}
    (hρ₁ : MemLp ρ 1 volume) (hρ₃ : MemLp ρ 3 volume)
    (hσ₁ : MemLp σ 1 volume) (hσ₃ : MemLp σ 3 volume)
    (hτ₁ : MemLp τ 1 volume) (hτ₃ : MemLp τ 3 volume) :
    coulombPairing ρ (σ + τ) = coulombPairing ρ σ + coulombPairing ρ τ := by
  rw [coulombPairing_symm hρ₁ hρ₃ (hσ₁.add hτ₁) (hσ₃.add hτ₃),
    coulombPairing_add_left hσ₁ hτ₁ hρ₁ hρ₃,
    coulombPairing_symm hσ₁ hσ₃ hρ₁ hρ₃,
    coulombPairing_symm hτ₁ hτ₃ hρ₁ hρ₃]

lemma coulombPairing_diagonal_add {ρ σ : ℝ³ → ℝ}
    (hρ₁ : MemLp ρ 1 volume) (hρ₃ : MemLp ρ 3 volume)
    (hσ₁ : MemLp σ 1 volume) (hσ₃ : MemLp σ 3 volume) :
    coulombPairing (ρ + σ) (ρ + σ) = coulombPairing ρ ρ +
      coulombPairing σ σ + 2 * coulombPairing ρ σ := by
  rw [coulombPairing_add_left hρ₁ hσ₁ (hρ₁.add hσ₁) (hρ₃.add hσ₃),
    coulombPairing_add_right hρ₁ hρ₃ hρ₁ hρ₃ hσ₁ hσ₃,
    coulombPairing_add_right hσ₁ hσ₃ hρ₁ hρ₃ hσ₁ hσ₃,
    coulombPairing_symm hσ₁ hσ₃ hρ₁ hρ₃]
  ring

/-- Evaluation of the dual Riesz map at the class of a real density. -/
def densityValue (ρ : ℝ³ → ℝ)
    (h1 : MemLp ρ 1 volume) (h3 : MemLp ρ 3 volume) : L²₃ :=
  dualSobolevOperator ((memLp_sixFifths_of_one_three h1 h3).ofReal (K := ℂ)
    |>.toLp (fun x => (ρ x : ℂ)))

lemma densityValue_norm_sq (ρ : ℝ³ → ℝ)
    (h1 : MemLp ρ 1 volume) (h3 : MemLp ρ 3 volume) :
    ‖densityValue ρ h1 h3‖ ^ 2 = (1 / (4 * Real.pi)) * coulombPairing ρ ρ :=
  norm_dual_density_sq_integral h1 h3

lemma densityValue_add {ρ σ : ℝ³ → ℝ}
    (hρ₁ : MemLp ρ 1 volume) (hρ₃ : MemLp ρ 3 volume)
    (hσ₁ : MemLp σ 1 volume) (hσ₃ : MemLp σ 3 volume) :
    densityValue (ρ + σ) (hρ₁.add hσ₁) (hρ₃.add hσ₃) =
      densityValue ρ hρ₁ hρ₃ + densityValue σ hσ₁ hσ₃ := by
  let hA := (memLp_sixFifths_of_one_three hρ₁ hρ₃).ofReal (K := ℂ)
  let hB := (memLp_sixFifths_of_one_three hσ₁ hσ₃).ofReal (K := ℂ)
  let hS := (memLp_sixFifths_of_one_three (hρ₁.add hσ₁) (hρ₃.add hσ₃)).ofReal (K := ℂ)
  have he : hS.toLp (fun x => ((ρ + σ) x : ℂ)) =
      hA.toLp (fun x => (ρ x : ℂ)) + hB.toLp (fun x => (σ x : ℂ)) := by
    apply Lp.ext
    filter_upwards [hS.coeFn_toLp, hA.coeFn_toLp, hB.coeFn_toLp,
      Lp.coeFn_add (hA.toLp (fun x => (ρ x : ℂ)))
        (hB.toLp (fun x => (σ x : ℂ)))] with x hs hρ hσ ha
    simp only [Pi.add_apply] at ha
    calc
      _ = ((ρ + σ) x : ℂ) := hs
      _ = (ρ x : ℂ) + (σ x : ℂ) := by simp only [Pi.add_apply, Complex.ofReal_add]
      _ = _ := (congrArg₂ (fun a b : ℂ => a + b) hρ hσ).symm
      _ = _ := ha.symm
  change dualSobolevOperator (hS.toLp (fun x => ((ρ + σ) x : ℂ))) =
    dualSobolevOperator (hA.toLp (fun x => (ρ x : ℂ))) +
      dualSobolevOperator (hB.toLp (fun x => (σ x : ℂ)))
  rw [he, map_add]

/-- The real part of the genuine complex Hilbert pairing is exactly the
ordinary real Coulomb cross pairing, with the source normalization. -/
theorem re_inner_densityValue {ρ σ : ℝ³ → ℝ}
    (hρ₁ : MemLp ρ 1 volume) (hρ₃ : MemLp ρ 3 volume)
    (hσ₁ : MemLp σ 1 volume) (hσ₃ : MemLp σ 3 volume) :
    (⟪densityValue ρ hρ₁ hρ₃, densityValue σ hσ₁ hσ₃⟫_ℂ).re =
      (1 / (4 * Real.pi)) * coulombPairing ρ σ := by
  have hp := densityValue_norm_sq (ρ + σ) (hρ₁.add hσ₁) (hρ₃.add hσ₃)
  rw [densityValue_add hρ₁ hρ₃ hσ₁ hσ₃,
    norm_add_sq (𝕜 := ℂ), coulombPairing_diagonal_add hρ₁ hρ₃ hσ₁ hσ₃] at hp
  have hρ := densityValue_norm_sq ρ hρ₁ hρ₃
  have hσ := densityValue_norm_sq σ hσ₁ hσ₃
  change ‖densityValue ρ hρ₁ hρ₃‖ ^ 2 +
      2 * (⟪densityValue ρ hρ₁ hρ₃, densityValue σ hσ₁ hσ₃⟫_ℂ).re +
      ‖densityValue σ hσ₁ hσ₃‖ ^ 2 =
    (1 / (4 * Real.pi)) * (coulombPairing ρ ρ + coulombPairing σ σ +
      2 * coulombPairing ρ σ) at hp
  nlinarith [hρ, hσ]

end StrongCoupling.Analysis.Riesz

end
