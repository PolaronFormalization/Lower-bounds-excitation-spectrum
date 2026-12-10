module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Riesz.Fourier
public import StrongCoupling.Analysis.Riesz.Transform
public import StrongCoupling.Analysis.Sobolev

/-!
# Convergence of the heat cutoffs on Fourier transforms of tests
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace StrongCoupling.Analysis.Riesz

def multiplierLower (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
def multiplierUpper (n : ℕ) : ℝ := (n : ℝ) + 1
private lemma multiplierLower_pos (n : ℕ) : 0 < multiplierLower n := by
  unfold multiplierLower
  positivity
private lemma multiplierLower_le_upper (n : ℕ) : multiplierLower n ≤ multiplierUpper n := by
  unfold multiplierLower multiplierUpper
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]

private lemma stronglyMeasurable_cutoff_norm (ε R : ℝ) :
    StronglyMeasurable (fun p : ℝ³ => cutoffMultiplier ε R ‖p‖) := by
  have h₁ : Measurable (fun q : ℝ³ × ℝ => q.2 ^ (-(1 : ℝ) / 2)) :=
    measurable_snd.pow_const _
  have h₂ : Measurable (fun q : ℝ³ × ℝ => Real.exp (-q.2 * ‖q.1‖ ^ 2)) := by
    fun_prop
  have hm : Measurable (fun q : ℝ³ × ℝ =>
      q.2 ^ (-(1 : ℝ) / 2) * Real.exp (-q.2 * ‖q.1‖ ^ 2)) := by
    simpa only [Pi.mul_def] using h₁.mul h₂
  have hi := hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Icc ε R))
  change StronglyMeasurable (fun p : ℝ³ => (1 / Real.sqrt Real.pi) *
    ∫ t in Icc ε R, t ^ (-(1 : ℝ) / 2) * Real.exp (-t * ‖p‖ ^ 2))
  exact hi.const_mul _

/-- The frequency representative of the finite-time cutoff applied to a test. -/
def cutoffFourierTest (n : ℕ) (φ : Test) (p : ℝ³) : ℂ :=
  cutoffMultiplier (multiplierLower n) (multiplierUpper n) ‖p‖ •
    fourierIntegral φ.val p

/-- The inverse-radius Fourier representative for that same compact test. -/
def inverseRadiusFourierTest (φ : Test) (p : ℝ³) : ℂ :=
  (‖p‖⁻¹ : ℝ) • fourierIntegral φ.val p

private lemma stronglyMeasurable_testFourier (φ : Test) :
    StronglyMeasurable (fourierIntegral φ.val) := by
  have he : fourierIntegral φ.val = (schwartzFourier φ.val : ℝ³ → ℂ) :=
    funext (fun p => (schwartzFourier_apply φ.val p).symm)
  rw [he]
  exact (schwartzFourier φ.val).continuous.stronglyMeasurable

private lemma stronglyMeasurable_cutoffFourierTest (n : ℕ) (φ : Test) :
    StronglyMeasurable (cutoffFourierTest n φ) := by
  change StronglyMeasurable (fun p =>
    cutoffMultiplier (multiplierLower n) (multiplierUpper n) ‖p‖ •
      fourierIntegral φ.val p)
  simpa only [Pi.smul_def'] using
    (stronglyMeasurable_cutoff_norm _ _).smul (stronglyMeasurable_testFourier φ)

private lemma stronglyMeasurable_inverseRadiusFourierTest (φ : Test) :
    StronglyMeasurable (inverseRadiusFourierTest φ) := by
  change StronglyMeasurable (fun p : ℝ³ => (‖p‖⁻¹ : ℝ) • fourierIntegral φ.val p)
  have hm : Measurable (fun p : ℝ³ => (‖p‖⁻¹ : ℝ)) := measurable_norm.fun_inv
  simpa only [Pi.smul_def'] using
    hm.stronglyMeasurable.smul (stronglyMeasurable_testFourier φ)

private lemma cutoffFourierTest_bounds (n : ℕ) (φ : Test)
    {p : ℝ³} (hp : p ≠ 0) :
    ‖cutoffFourierTest n φ p‖ ≤ ‖inverseRadiusFourierTest φ p‖ ∧
    ‖cutoffFourierTest n φ p - inverseRadiusFourierTest φ p‖ ≤
      ‖inverseRadiusFourierTest φ p‖ := by
  let m := cutoffMultiplier (multiplierLower n) (multiplierUpper n) ‖p‖
  have hm : 0 ≤ m := cutoffMultiplier_nonneg (multiplierLower_pos n) ‖p‖
  have hb : m ≤ ‖p‖⁻¹ := cutoffMultiplier_le (multiplierLower_pos n)
    (multiplierLower_le_upper n) (norm_pos_iff.mpr hp)
  have hd : |m - ‖p‖⁻¹| ≤ ‖p‖⁻¹ := abs_le.mpr ⟨by linarith, by linarith⟩
  constructor
  · change ‖m • fourierIntegral φ.val p‖ ≤ ‖(‖p‖⁻¹ : ℝ) • fourierIntegral φ.val p‖
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hm,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg p))]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  · change ‖m • fourierIntegral φ.val p - (‖p‖⁻¹ : ℝ) • fourierIntegral φ.val p‖ ≤ _
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    change |m - ‖p‖⁻¹| * ‖fourierIntegral φ.val p‖ ≤ ‖(‖p‖⁻¹ : ℝ) • fourierIntegral φ.val p‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg p))]
    exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)

lemma memLp_cutoffFourierTest (n : ℕ) (φ : Test) :
    MemLp (cutoffFourierTest n φ) 2 volume := by
  apply (memLp_inverse_radius_physicalFourier_test φ).of_le
    (stronglyMeasurable_cutoffFourierTest n φ).aestronglyMeasurable
  have hn : ∀ᵐ p : ℝ³ ∂volume, p ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hn] with p hp
  exact (cutoffFourierTest_bounds n φ hp).1

lemma tendsto_eLpNorm_cutoffFourierTest_sub (φ : Test) :
    Tendsto (fun n : ℕ => eLpNorm
      (cutoffFourierTest n φ - inverseRadiusFourierTest φ) 2 volume) atTop (𝓝 0) := by
  have hlim : MemLp (inverseRadiusFourierTest φ) 2 volume := memLp_inverse_radius_physicalFourier_test φ
  have hD : Tendsto (fun n : ℕ => ∫⁻ p,
      ‖cutoffFourierTest n φ p - inverseRadiusFourierTest φ p‖ₑ ^ (2 : ℝ)) atTop (𝓝 0) := by
    suffices Tendsto (fun n : ℕ => ∫⁻ p,
        ‖cutoffFourierTest n φ p - inverseRadiusFourierTest φ p‖ₑ ^ (2 : ℝ))
        atTop (𝓝 (∫⁻ _p : ℝ³, (0 : ℝ≥0∞))) by simpa only [lintegral_zero] using this
    apply tendsto_lintegral_of_dominated_convergence (fun p => ‖inverseRadiusFourierTest φ p‖ₑ ^ (2 : ℝ))
    · intro n
      have hm : Measurable (fun p =>
          ‖cutoffFourierTest n φ p - inverseRadiusFourierTest φ p‖ₑ) := by
        simpa only [Pi.sub_def] using
          ((stronglyMeasurable_cutoffFourierTest n φ).sub
            (stronglyMeasurable_inverseRadiusFourierTest φ)).measurable.eNorm
      simpa only [Function.comp_def] using
        (ENNReal.continuous_rpow_const (y := (2 : ℝ))).measurable.comp hm
    · intro n
      have hn : ∀ᵐ p : ℝ³ ∂volume, p ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hn] with p hp
      exact ENNReal.rpow_le_rpow ((eNorm_le_iff_norm_le).mpr (cutoffFourierTest_bounds n φ hp).2)
        (by norm_num)
    · simpa only [ENNReal.toReal_ofNat] using
        (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hlim.eLpNorm_lt_top).ne
    · have hn : ∀ᵐ p : ℝ³ ∂volume, p ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hn] with p hp
      have ht : Tendsto (fun n => cutoffFourierTest n φ p) atTop
          (𝓝 (inverseRadiusFourierTest φ p)) := by
        exact (tendsto_cutoffMultiplier (norm_pos_iff.mpr hp)).smul
          (tendsto_const_nhds (x := fourierIntegral φ.val p))
      have hz := ht.sub (tendsto_const_nhds (x := inverseRadiusFourierTest φ p))
      have he := (ENNReal.continuous_rpow_const (y := (2 : ℝ))).continuousAt.tendsto.comp hz.eNorm
      simpa only [Function.comp_def, sub_self, eNorm_zero,
        ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] using he
  have hm (n : ℕ) := ((memLp_cutoffFourierTest n φ).sub hlim).aestronglyMeasurable
  have ht := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).continuousAt.tendsto.comp hD
  simpa only [Function.comp_def, Pi.sub_apply,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (hm _), ENNReal.toReal_ofNat,
    ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using ht

/-- Actual convergence of canonical L² classes of the finite-time multipliers. -/
theorem tendsto_cutoffFourierTest_toLp (φ : Test) :
    Tendsto (fun n : ℕ => (memLp_cutoffFourierTest n φ).toLp (cutoffFourierTest n φ))
      atTop (𝓝 ((memLp_inverse_radius_physicalFourier_test φ).toLp (inverseRadiusFourierTest φ))) :=
  (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (cutoffFourierTest · φ)
    (fun n => memLp_cutoffFourierTest n φ) (inverseRadiusFourierTest φ)
    (memLp_inverse_radius_physicalFourier_test φ)).mpr (tendsto_eLpNorm_cutoffFourierTest_sub φ)

end StrongCoupling.Analysis.Riesz

end
