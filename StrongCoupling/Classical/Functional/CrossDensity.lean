module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Riesz.Fourier
public import StrongCoupling.Analysis.Riesz.Polarization
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Classical.Functional.Coercivity

/-!
# Cross densities of Sobolev functions
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev
open StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter
open scoped NNReal ENNReal
namespace StrongCoupling.Pekar

local instance crossDensityHolder : ENNReal.HolderTriple 2 2 1 := ⟨by
  rw [inv_one]
  have h2 : ((2 : ℝ≥0) : ℝ≥0∞) = 2 := by norm_num
  calc
    (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ =
        (((2 : ℝ≥0)⁻¹ + (2 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      simp only [ENNReal.coe_add, ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0), h2]
    _ = 1 := by norm_num⟩
local instance crossDensityHolder2 : ENNReal.HolderTriple 6 6 3 := ⟨by
  have h6 : ((6 : ℝ≥0) : ℝ≥0∞) = 6 := by norm_num
  have h3 : ((3 : ℝ≥0) : ℝ≥0∞) = 3 := by norm_num
  calc
    (6 : ℝ≥0∞)⁻¹ + (6 : ℝ≥0∞)⁻¹ =
        (((6 : ℝ≥0)⁻¹ + (6 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      simp only [ENNReal.coe_add, ENNReal.coe_inv (by norm_num : (6 : ℝ≥0) ≠ 0), h6]
    _ = (((3 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by congr 1; norm_num
    _ = (3 : ℝ≥0∞)⁻¹ := by rw [ENNReal.coe_inv (by norm_num : (3 : ℝ≥0) ≠ 0), h3]⟩
local instance crossDensitySixFifths : Fact (1 ≤ (6 / 5 : ℝ≥0∞)) := ⟨by
  have hc : ((6 / 5 : ℝ≥0) : ℝ≥0∞) = (6 / 5 : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0)]
    norm_num
  rw [← hc]
  exact_mod_cast (show (1 : ℝ≥0) ≤ 6 / 5 by
    exact_mod_cast (show (1 : ℝ) ≤ 6 / 5 by norm_num))⟩

/-- The real cross density of the original zeroth H¹ representatives. -/
def crossDensity (u h : WeakSpace 1) (x : ℝ³) : ℝ :=
  (star (u.val (MultiIndex.zero 1) x) * h.val (MultiIndex.zero 1) x).re

lemma crossDensity_memLp_one (u h : WeakSpace 1) :
    MemLp (crossDensity u h) 1 volume := by
  have hp : MemLp (fun x : ℝ³ =>
      star (u.val (MultiIndex.zero 1) x) * h.val (MultiIndex.zero 1) x) 1 volume :=
    (Lp.memLp (u.val (MultiIndex.zero 1))).star.mul
      (Lp.memLp (h.val (MultiIndex.zero 1)))
  have hr := hp.re
  change MemLp (fun x : ℝ³ =>
    (star (u.val (MultiIndex.zero 1) x) * h.val (MultiIndex.zero 1) x).re) 1 volume at hr
  exact hr

lemma crossDensity_memLp_three (u h : WeakSpace 1) :
    MemLp (crossDensity u h) 3 volume := by
  have hp : MemLp (fun x : ℝ³ =>
      star (u.val (MultiIndex.zero 1) x) * h.val (MultiIndex.zero 1) x) 3 volume :=
    (memLp_six u).star.mul (memLp_six h)
  have hr := hp.re
  change MemLp (fun x : ℝ³ =>
    (star (u.val (MultiIndex.zero 1) x) * h.val (MultiIndex.zero 1) x).re) 3 volume at hr
  exact hr

lemma crossDensity_memLp_sixFifths (u h : WeakSpace 1) :
    MemLp (crossDensity u h) (6 / 5) volume :=
  memLp_sixFifths_of_one_three (crossDensity_memLp_one u h) (crossDensity_memLp_three u h)

/-- I₁ of the genuine cross density, using the real-density interface. -/
def crossDensityField (u h : WeakSpace 1) : L²₃ :=
  densityValue (crossDensity u h)
    (crossDensity_memLp_one u h) (crossDensity_memLp_three u h)

/-- Canonical L² representatives need only agree AE with the raw sum. -/
theorem electronDensity_add_ae (u h : WeakSpace 1) :
    electronDensity (u + h) =ᵐ[volume]
      (fun x => electronDensity u x + 2 * crossDensity u h x + electronDensity h x) := by
  filter_upwards [Lp.coeFn_add (u.val (MultiIndex.zero 1))
    (h.val (MultiIndex.zero 1))] with x hx
  simp only [Pi.add_apply] at hx
  change (u + h).val (MultiIndex.zero 1) x = _ at hx
  unfold electronDensity density crossDensity
  rw [hx]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma densityValue_congr_ae {ρ σ : ℝ³ → ℝ}
    (hρ1 : MemLp ρ 1 volume) (hρ3 : MemLp ρ 3 volume)
    (hσ1 : MemLp σ 1 volume) (hσ3 : MemLp σ 3 volume) (he : ρ =ᵐ[volume] σ) :
    densityValue ρ hρ1 hρ3 = densityValue σ hσ1 hσ3 := by
  unfold densityValue
  apply congrArg dualSobolevOperator
  apply Lp.ext
  filter_upwards [((memLp_sixFifths_of_one_three hρ1 hρ3).ofReal (K := ℂ)).coeFn_toLp,
    ((memLp_sixFifths_of_one_three hσ1 hσ3).ofReal (K := ℂ)).coeFn_toLp, he] with x hρ hσ hx
  exact hρ.trans ((congrArg (fun r : ℝ => (r : ℂ)) hx).trans hσ.symm)

/-- The Riesz density field has cross coefficient exactly two. -/
theorem densityValue_electronDensity_add (u h : WeakSpace 1) :
    densityValue (electronDensity (u + h))
      (memLp_electronDensity_one (u + h)) (memLp_electronDensity_three (u + h)) =
    densityValue (electronDensity u)
      (memLp_electronDensity_one u) (memLp_electronDensity_three u) +
      (2 : ℝ) • crossDensityField u h +
    densityValue (electronDensity h)
      (memLp_electronDensity_one h) (memLp_electronDensity_three h) := by
  let ρ := electronDensity u
  let σ := crossDensity u h
  let τ := electronDensity h
  have hρ1 := memLp_electronDensity_one u
  have hρ3 := memLp_electronDensity_three u
  have hσ1 := crossDensity_memLp_one u h
  have hσ3 := crossDensity_memLp_three u h
  have hτ1 := memLp_electronDensity_one h
  have hτ3 := memLp_electronDensity_three h
  have he : electronDensity (u + h) =ᵐ[volume] ((ρ + σ) + (σ + τ)) := by
    filter_upwards [electronDensity_add_ae u h] with x hx
    rw [hx]
    change ρ x + 2 * σ x + τ x = (ρ x + σ x) + (σ x + τ x)
    ring
  rw [densityValue_congr_ae (memLp_electronDensity_one (u + h))
    (memLp_electronDensity_three (u + h))
    ((hρ1.add hσ1).add (hσ1.add hτ1)) ((hρ3.add hσ3).add (hσ3.add hτ3)) he]
  rw [densityValue_add (hρ1.add hσ1) (hρ3.add hσ3) (hσ1.add hτ1) (hσ3.add hτ3),
    densityValue_add hρ1 hρ3 hσ1 hσ3,
    densityValue_add hσ1 hσ3 hτ1 hτ3]
  change (densityValue ρ hρ1 hρ3 + densityValue σ hσ1 hσ3) +
      (densityValue σ hσ1 hσ3 + densityValue τ hτ1 hτ3) = _
  change _ = densityValue ρ hρ1 hρ3 +
    (2 : ℝ) • densityValue σ hσ1 hσ3 + densityValue τ hτ1 hτ3
  module

end StrongCoupling.Pekar

end
