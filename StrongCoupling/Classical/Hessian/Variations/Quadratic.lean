module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Classical.Electron.Potential
public import StrongCoupling.Classical.Functional.FieldEnergy
public import StrongCoupling.Classical.Minimizers.Centered
public import StrongCoupling.Classical.Hessian.Variations.Expansion

/-!
# The Hessian term in the normalized expansion
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz StrongCoupling.Pekar

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace
namespace StrongCoupling.Pekar

local instance instQuadraticLeTop : Fact (1 ≤ (∞ : ENNReal)) := ⟨by simp⟩

def quarticShiftCoefficient (x : ℝ³) : ℂ :=
  -eulerPotential centeredMinimizer x - (3 * massEnergy 1 : ℝ)

lemma quarticShift_memLp :
    MemLp quarticShiftCoefficient ∞ (volume : Measure ℝ³) := by
  unfold quarticShiftCoefficient
  change MemLp ((-eulerPotential centeredMinimizer) -
    (fun _ : ℝ³ => ((3 * massEnergy 1 : ℝ) : ℂ))) ∞
    (volume : Measure ℝ³)
  simpa only [Pi.neg_apply, Pi.sub_apply] using
    (eulerPotential_memLp_top centeredMinimizer).neg.sub
      (memLp_top_const ((3 * massEnergy 1 : ℝ) : ℂ))

def shiftMultiplierBound : ℝ := ‖quarticShift_memLp.toLp quarticShiftCoefficient‖

lemma shiftMultiplierBound_nonneg : 0 ≤ shiftMultiplierBound := norm_nonneg _

lemma quarticShift_ae_bound :
    ∀ᵐ x ∂(volume : Measure ℝ³),
      ‖quarticShiftCoefficient x‖ ≤ shiftMultiplierBound := by
  have hn : shiftMultiplierBound =
      (eLpNormEssSup quarticShiftCoefficient volume).toReal := by
    rw [shiftMultiplierBound, Lp.norm_toLp,
      eLpNorm_exponent_top quarticShift_memLp.aestronglyMeasurable]
  have hlt : eLpNormEssSup quarticShiftCoefficient volume < ⊤ := by
    have h := quarticShift_memLp.eLpNorm_lt_top
    rwa [eLpNorm_exponent_top quarticShift_memLp.aestronglyMeasurable] at h
  filter_upwards [ae_le_eLpNormEssSup
    (f := quarticShiftCoefficient) (μ := (volume : Measure ℝ³))] with x hx
  rw [hn]
  simpa using ENNReal.toReal_mono hlt.ne hx

lemma quarticShiftCoefficient_measurable : Measurable quarticShiftCoefficient :=
  ((eulerPotential_continuous centeredMinimizer).neg.sub continuous_const).measurable

def quarticShiftMultiplier : L²₃ →L[ℂ] L²₃ :=
  boundedMultiplier quarticShiftCoefficient quarticShiftCoefficient_measurable quarticShift_ae_bound

lemma quarticShiftMultiplier_norm : ‖quarticShiftMultiplier‖ ≤ shiftMultiplierBound :=
  boundedMultiplier_opNorm_le _ _ shiftMultiplierBound_nonneg quarticShift_ae_bound

lemma quarticShiftMultiplier_eq (f : L²₃) :
    quarticShiftMultiplier f = -potentialMul centeredMinimizer f -
      ((3 * massEnergy 1 : ℝ) : ℂ) • f := by
  apply Lp.ext
  have hm := boundedMultiplier_ae quarticShiftCoefficient quarticShiftCoefficient_measurable
    quarticShift_ae_bound f
  filter_upwards [hm, potentialMul_ae centeredMinimizer f,
    Lp.coeFn_neg (potentialMul centeredMinimizer f),
    Lp.coeFn_smul ((3 * massEnergy 1 : ℝ) : ℂ) f,
    Lp.coeFn_sub (-potentialMul centeredMinimizer f)
      (((3 * massEnergy 1 : ℝ) : ℂ) • f)] with x hx hp hn hs hd
  change quarticShiftCoefficient x • f x = quarticShiftMultiplier f x at hx
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply] at hn hs hd
  rw [← hx, hd, hn, hp, hs]
  change quarticShiftCoefficient x * f x =
    -(eulerPotential centeredMinimizer x * f x) -
      ((3 * massEnergy 1 : ℝ) : ℂ) * f x
  unfold quarticShiftCoefficient
  ring

lemma quarticShift_pairing_bound (f : L²₃) :
    |⟪quarticShiftMultiplier f, f⟫_ℝ| ≤ shiftMultiplierBound * ‖f‖ ^ 2 := by
  calc
    _ ≤ ‖quarticShiftMultiplier f‖ * ‖f‖ := abs_real_inner_le_norm _ _
    _ ≤ (shiftMultiplierBound * ‖f‖) * ‖f‖ := mul_le_mul_of_nonneg_right
      ((quarticShiftMultiplier.le_opNorm f).trans
        (mul_le_mul_of_nonneg_right quarticShiftMultiplier_norm (norm_nonneg _)))
      (norm_nonneg _)
    _ = _ := by ring

lemma quartic_electron_form_shift (z : WeakSpace 1) :
    electronForm centeredMinimizer z = gradientNorm z ^ 2 +
      ⟪quarticShiftMultiplier (z.val (MultiIndex.zero 1)),
        z.val (MultiIndex.zero 1)⟫_ℝ := by
  rw [electronForm_eq_potential, quarticShiftMultiplier_eq,
    inner_sub_left (𝕜 := ℝ), inner_neg_left (𝕜 := ℝ)]
  have hs : (((3 * massEnergy 1 : ℝ) : ℂ) • z.val (MultiIndex.zero 1)) =
      (3 * massEnergy 1 : ℝ) • z.val (MultiIndex.zero 1) :=
    (RCLike.real_smul_eq_coe_smul (K := ℂ) (E := L²₃) _ _).symm
  rw [hs, real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring

end StrongCoupling.Pekar

end

section

open scoped ENNReal InnerProductSpace
namespace StrongCoupling.Pekar

local instance instQuadraticLeThree : Fact (1 ≤ (3 : ENNReal)) := ⟨by norm_num⟩

def quadraticBoundParameter : ℝ :=
  2 * (4 / Real.sqrt 3) * ‖toLpThree centeredMinimizer‖

def quarticLinearField (z : WeakSpace 1) : L²₃ :=
  (2 : ℝ) • crossDensityField centeredMinimizer z

def quadraticForm (z : WeakSpace 1) : ℝ :=
  electronForm centeredMinimizer z - ‖quarticLinearField z‖ ^ 2

def quadraticFormBound : ℝ := 1 + shiftMultiplierBound + quadraticBoundParameter ^ 2

lemma quadraticBoundParameter_nonneg : 0 ≤ quadraticBoundParameter := by
  unfold quadraticBoundParameter
  positivity

lemma quadraticFormBound_pos : 0 < quadraticFormBound := by
  have hb := shiftMultiplierBound_nonneg
  have hs := sq_nonneg quadraticBoundParameter
  unfold quadraticFormBound
  linarith

lemma quarticLinearField_norm (z : WeakSpace 1) :
    ‖quarticLinearField z‖ = 2 * ‖crossDensityField centeredMinimizer z‖ := by
  unfold quarticLinearField
  rw [norm_smul]
  norm_num

lemma quarticLinearField_norm_le (z : WeakSpace 1) :
    ‖quarticLinearField z‖ ≤ quadraticBoundParameter * ‖z‖ := by
  rw [quarticLinearField_norm]
  calc
    _ ≤ 2 * ((4 / Real.sqrt 3) * ‖toLpThree centeredMinimizer‖ * ‖z‖) :=
      mul_le_mul_of_nonneg_left (quartic_cross_norm_le centeredMinimizer z) (by norm_num)
    _ = _ := by unfold quadraticBoundParameter; ring

lemma quadraticForm_eq_constrained (z : WeakSpace 1) :
    quadraticForm z = electronVariationQuadratic centeredMinimizer z -
      3 * massEnergy 1 * ‖z.val (MultiIndex.zero 1)‖ ^ 2 := by
  rw [quadraticForm, electronForm_eq_constrained_plus_cross, quarticLinearField_norm]
  ring

lemma quartic_electron_form_upper (z : WeakSpace 1) :
    electronForm centeredMinimizer z ≤ (1 + shiftMultiplierBound) * ‖z‖ ^ 2 := by
  rw [quartic_electron_form_shift]
  calc
    _ ≤ gradientNorm z ^ 2 + shiftMultiplierBound * ‖z.val (MultiIndex.zero 1)‖ ^ 2 :=
      add_le_add_right (abs_le.mp (quarticShift_pairing_bound _)).2 _
    _ ≤ ‖z‖ ^ 2 + shiftMultiplierBound * ‖z‖ ^ 2 := add_le_add
      (quartic_gradient_sq_le z)
      (mul_le_mul_of_nonneg_left (quartic_mass_sq_le z) shiftMultiplierBound_nonneg)
    _ = _ := by ring

/-- The C_Q estimate for complex H¹ perturbations. -/
theorem quadraticForm_abs_le (z : WeakSpace 1) :
    |quadraticForm z| ≤ quadraticFormBound * ‖z‖ ^ 2 := by
  have ha := electronForm_nonneg centeredMinimizer
    centeredMinimizer_mass centeredMinimizer_energy z
  have hb : ‖quarticLinearField z‖ ^ 2 ≤ quadraticBoundParameter ^ 2 * ‖z‖ ^ 2 := by
    simpa only [mul_pow] using
      pow_le_pow_left₀ (norm_nonneg _) (quarticLinearField_norm_le z) 2
  have hs : electronForm centeredMinimizer z + ‖quarticLinearField z‖ ^ 2 ≤
      quadraticFormBound * ‖z‖ ^ 2 := by
    calc
      _ ≤ (1 + shiftMultiplierBound) * ‖z‖ ^ 2 + quadraticBoundParameter ^ 2 * ‖z‖ ^ 2 :=
        add_le_add (quartic_electron_form_upper z) hb
      _ = _ := by unfold quadraticFormBound; ring
  have h : |electronForm centeredMinimizer z - ‖quarticLinearField z‖ ^ 2| ≤
      |electronForm centeredMinimizer z| + |‖quarticLinearField z‖ ^ 2| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le
      (electronForm centeredMinimizer z) (-(‖quarticLinearField z‖ ^ 2))
  have hsq : |‖quarticLinearField z‖ ^ 2| = ‖quarticLinearField z‖ ^ 2 :=
    abs_of_nonneg (sq_nonneg _)
  rw [abs_of_nonneg ha, hsq] at h
  exact h.trans hs

end StrongCoupling.Pekar

end
