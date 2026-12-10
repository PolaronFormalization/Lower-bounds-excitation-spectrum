module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import StrongCoupling.Analysis.Riesz.Approximation
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Riesz.Fourier
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Riesz.Interpolation

/-!
# Simultaneous approximation of real densities in L¹, L³ and L⁶⁄⁵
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
open scoped ENNReal NNReal Topology
namespace StrongCoupling.Analysis.Riesz

private lemma sixFifths_coe : ((6 / 5 : ℝ≥0) : ℝ≥0∞) = (6 / 5 : ℝ≥0∞) := by
  rw [ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0)]
  norm_num
local instance densityApproximationThree : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance densityApproximationSixFifths : Fact (1 ≤ (6 / 5 : ℝ≥0∞)) := ⟨by
  rw [← sixFifths_coe]
  exact_mod_cast (show (1 : ℝ≥0) ≤ 6 / 5 by
    exact_mod_cast (show (1 : ℝ) ≤ 6 / 5 by norm_num))⟩
private lemma sixFifths_ne_top : (6 / 5 : ℝ≥0∞) ≠ ⊤ := by
  rw [← sixFifths_coe]
  exact ENNReal.coe_ne_top

private def realTestProjection (φ : Test) : Test :=
  Test.ofRealFunction (fun x => (φ.val x).re)
    (Complex.reCLM.contDiff.comp (φ.val.smooth (⊤ : ℕ∞)))
    (φ.property.comp_left (g := Complex.re) (by simp))

private def realProjectionCLM : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM

private lemma toLp_realTestProjection (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (φ : Test) :
    Test.toLp p (realTestProjection φ) =
      realProjectionCLM.compLpL p volume (Test.toLp p φ) := by
  apply Lp.ext
  filter_upwards [Test.toLp_ae p (realTestProjection φ),
    realProjectionCLM.coeFn_compLpL (p := p) (μ := volume) (Test.toLp p φ),
    Test.toLp_ae p φ] with x hr hc hφ
  rw [hr, hc, hφ]
  rfl

/-- Real projection preserves a common finite-family approximation and its real target. -/
theorem exists_real_simultaneous_compactSchwartzTest_approximation
    {ι : Type*} [Fintype ι] (p : ι → ℝ≥0∞) [∀ i, Fact (1 ≤ p i)]
    (hp : ∀ i, p i ≠ ⊤) (ρ : ℝ³ → ℝ)
    (hρ : ∀ i, MemLp ρ (p i) volume) :
    ∃ f : ℕ → Test,
      (∀ n x, ((f n).val x).im = 0) ∧ ∀ i,
      Tendsto (fun n => Test.toLp (p i) (f n)) atTop
        (𝓝 ((hρ i).ofReal (K := ℂ) |>.toLp (fun x => (ρ x : ℂ)))) := by
  obtain ⟨f, hf⟩ := exists_simultaneous_compactSchwartzTest_approximation p hp
    (fun x => (ρ x : ℂ)) (fun i => (hρ i).ofReal)
  refine ⟨fun n => realTestProjection (f n), ?_, ?_⟩
  · intro n x
    exact Complex.ofReal_im _
  · intro i
    have ht := (realProjectionCLM.compLpL (p i) volume).continuous.tendsto
      ((hρ i).ofReal (K := ℂ) |>.toLp (fun x => (ρ x : ℂ)))
    have hfix : realProjectionCLM.compLpL (p i) volume
        ((hρ i).ofReal (K := ℂ) |>.toLp (fun x => (ρ x : ℂ))) =
        ((hρ i).ofReal (K := ℂ) |>.toLp (fun x => (ρ x : ℂ))) := by
      apply Lp.ext
      filter_upwards [realProjectionCLM.coeFn_compLpL (p := p i) (μ := volume)
          ((hρ i).ofReal (K := ℂ) |>.toLp (fun x => (ρ x : ℂ))),
        ((hρ i).ofReal (K := ℂ)).coeFn_toLp] with x hc hx
      rw [hc]
      change (((hρ i).ofReal (K := ℂ)).toLp (fun x => (ρ x : ℂ))) x = (ρ x : ℂ) at hx
      change realProjectionCLM ((((hρ i).ofReal (K := ℂ)).toLp
        (fun x => (ρ x : ℂ))) x) =
          (((hρ i).ofReal (K := ℂ)).toLp (fun x => (ρ x : ℂ))) x
      rw [hx]
      simp [realProjectionCLM]
    simpa only [Function.comp_def, ← toLp_realTestProjection, hfix] using ht.comp (hf i)

/-- A single real-valued test sequence approximates a real Coulomb density in
L¹, L³ and L^(6/5), all with the same representative. -/
theorem exists_real_coulombDensity_approximation
    (ρ : ℝ³ → ℝ) (h1 : MemLp ρ 1 volume)
    (h3 : MemLp ρ 3 volume) :
    ∃ f : ℕ → Test,
      (∀ n x, ((f n).val x).im = 0) ∧
      Tendsto (fun n => Test.toLp 1 (f n)) atTop
        (𝓝 (h1.ofReal (K := ℂ) |>.toLp (fun x => (ρ x : ℂ)))) ∧
      Tendsto (fun n => Test.toLp 3 (f n)) atTop
        (𝓝 (h3.ofReal (K := ℂ) |>.toLp (fun x => (ρ x : ℂ)))) ∧
      Tendsto (fun n => Test.toLp (6 / 5) (f n)) atTop
        (𝓝 ((memLp_sixFifths_of_one_three h1 h3).ofReal (K := ℂ)
          |>.toLp (fun x => (ρ x : ℂ)))) := by
  let p : Fin 3 → ℝ≥0∞ := ![1, 3, 6 / 5]
  have : ∀ i, Fact (1 ≤ p i) := by
    intro i
    fin_cases i <;> dsimp [p] <;> infer_instance
  have hp : ∀ i, p i ≠ ⊤ := by
    intro i
    fin_cases i
    · norm_num [p]
    · norm_num [p]
    · exact sixFifths_ne_top
  have hρ : ∀ i, MemLp ρ (p i) volume := by
    intro i
    fin_cases i
    · exact h1
    · exact h3
    · exact memLp_sixFifths_of_one_three h1 h3
  obtain ⟨f, hf, ht⟩ :=
    exists_real_simultaneous_compactSchwartzTest_approximation p hp ρ hρ
  exact ⟨f, hf, ht 0, ht 1, ht 2⟩

end StrongCoupling.Analysis.Riesz

end
