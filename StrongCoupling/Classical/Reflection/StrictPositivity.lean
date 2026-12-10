module

public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Riesz.RealDensities
public import StrongCoupling.Analysis.Sobolev.YukawaResolvent
public import StrongCoupling.Classical.Functional.Basic
public import StrongCoupling.Classical.Reflection.EulerEquation
public import StrongCoupling.Classical.Reflection.YukawaRepresentation

/-!
# Strict positivity of the continuous representative

The Coulomb potential is positive. Convolution with the positive Yukawa kernel
then gives pointwise strict positivity for the representative of a nonnegative
minimizer.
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
namespace StrongCoupling.Pekar

lemma electronDensity_not_ae_zero_of_mass_one (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1) :
    ¬ electronDensity u =ᵐ[volume] 0 := by
  intro hz
  have hu : u.val (MultiIndex.zero 1) = 0 := by
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    filter_upwards [hz] with x hx
    have hn : ‖u.val (MultiIndex.zero 1) x‖ ^ 2 = 0 := hx
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
  norm_num [hu] at hmass

/-- The real Euler potential of a normalized electron is strictly positive at every point.
-/
theorem eulerPotential_re_pos (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (x : ℝ³) : 0 < (eulerPotential u x).re := by
  have hp := coulombPotential_ofReal_re_pos (memLp_electronDensity_one u)
    (memLp_electronDensity_three u)
    (Eventually.of_forall (electronDensity_nonneg u))
    (electronDensity_not_ae_zero_of_mass_one u hmass) x
  rw [coulombPotential_ofReal, Complex.ofReal_re] at hp
  rw [eulerPotential_eq_ofReal, Complex.ofReal_re]
  exact mul_pos (by positivity) hp

lemma potentialTimesElectron_re_memLp (u : WeakSpace 1) :
    MemLp (fun x => (potentialTimesElectron u x).re) 2 volume :=
  (Lp.memLp (potentialTimesElectron u)).re

/-- For a real nonnegative normalized electron, the L² source in the Yukawa equation is
real, nonnegative and nonzero. -/
theorem potentialTimesElectron_real_nonneg_nonzero (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (hreal : ∀ᵐ x ∂volume, (u.val (MultiIndex.zero 1) x).im = 0)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re) :
    (∀ᵐ x ∂volume, (potentialTimesElectron u x).im = 0) ∧
      (∀ᵐ x ∂volume, 0 ≤ (potentialTimesElectron u x).re) ∧
      potentialTimesElectron u ≠ 0 ∧
      ¬ (fun x => (potentialTimesElectron u x).re) =ᵐ[volume] 0 := by
  have hrep := potentialMul_ae u (u.val (MultiIndex.zero 1))
  have hfi : ∀ᵐ x ∂volume, (potentialTimesElectron u x).im = 0 := by
    filter_upwards [hrep, hreal] with x hx hr
    change potentialTimesElectron u x = eulerPotential u x *
      u.val (MultiIndex.zero 1) x at hx
    rw [hx, Complex.mul_im, eulerPotential_im, hr, mul_zero, zero_mul, add_zero]
  have hfp : ∀ᵐ x ∂volume, 0 ≤ (potentialTimesElectron u x).re := by
    filter_upwards [hrep, hpos] with x hx hp
    change potentialTimesElectron u x = eulerPotential u x *
      u.val (MultiIndex.zero 1) x at hx
    rw [hx, Complex.mul_re, eulerPotential_im, zero_mul, sub_zero]
    exact mul_nonneg (eulerPotential_re_pos u hmass x).le hp
  have hfne : potentialTimesElectron u ≠ 0 := by
    intro hfzero
    have hu : u.val (MultiIndex.zero 1) = 0 := by
      apply Lp.eq_zero_iff_ae_eq_zero.mpr
      have hzero := Lp.eq_zero_iff_ae_eq_zero.mp hfzero
      filter_upwards [hrep, hzero] with x hp hz
      change potentialTimesElectron u x = eulerPotential u x *
        u.val (MultiIndex.zero 1) x at hp
      have hprod : eulerPotential u x * u.val (MultiIndex.zero 1) x = 0 :=
        hp.symm.trans hz
      have hUne : eulerPotential u x ≠ 0 := by
        intro h
        have ht := eulerPotential_re_pos u hmass x
        rw [h] at ht
        exact (lt_irrefl 0) ht
      exact (mul_eq_zero.mp hprod).resolve_left hUne
    norm_num [hu] at hmass
  refine ⟨hfi, hfp, hfne, ?_⟩
  intro hre
  apply hfne
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [hre, hfi] with x hr hi
  apply Complex.ext <;> assumption

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
namespace StrongCoupling.Pekar

lemma yukawaConvolution_ofReal (μ : ℝ) (ρ : ℝ³ → ℝ)
    (x : ℝ³) :
    yukawaConvolution μ (fun y => (ρ y : ℂ)) x =
      ((∫ y, yukawaKernel μ (x - y) * ρ y : ℝ) : ℂ) := by
  unfold yukawaConvolution
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  exact Eventually.of_forall (fun y => (Complex.ofReal_mul _ _).symm)

lemma integrable_real_yukawaConvolution {μ : ℝ} (hμ : 0 < μ)
    {ρ : ℝ³ → ℝ} (hρ : MemLp ρ 2 volume)
    (x : ℝ³) :
    Integrable (fun y => yukawaKernel μ (x - y) * ρ y) volume := by
  have hi := Complex.reCLM.integrable_comp (integrable_yukawaConvolution hμ hρ.ofReal x)
  change Integrable (fun y : ℝ³ =>
    (((yukawaKernel μ (x - y) : ℂ) * (ρ y : ℂ)).re)) volume at hi
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] using hi

lemma ae_pos_translated_yukawaKernel (μ : ℝ) (x : ℝ³) :
    ∀ᵐ y : ℝ³ ∂volume, 0 < yukawaKernel μ (x - y) := by
  have hn : ∀ᵐ y : ℝ³ ∂volume, y ≠ x := by
    rw [ae_iff]
    simp
  filter_upwards [hn] with y hy
  exact yukawaKernel_pos μ (sub_ne_zero.mpr (Ne.symm hy))

theorem yukawaConvolution_ofReal_re_pos {μ : ℝ} (hμ : 0 < μ)
    {ρ : ℝ³ → ℝ} (hρ : MemLp ρ 2 volume)
    (hpos : ∀ᵐ y ∂volume, 0 ≤ ρ y) (hne : ¬ ρ =ᵐ[volume] 0)
    (x : ℝ³) :
    0 < (yukawaConvolution μ (fun y => (ρ y : ℂ)) x).re := by
  rw [yukawaConvolution_ofReal, Complex.ofReal_re]
  exact integral_pos_of_ae_pos_mul (ae_pos_translated_yukawaKernel μ x) hpos hne
    (integrable_real_yukawaConvolution hμ hρ x)

lemma yukawaConvolution_ofReal_im (μ : ℝ) (ρ : ℝ³ → ℝ)
    (x : ℝ³) :
    (yukawaConvolution μ (fun y => (ρ y : ℂ)) x).im = 0 := by
  rw [yukawaConvolution_ofReal, Complex.ofReal_im]

end StrongCoupling.Pekar

end

section

open MeasureTheory Filter
namespace StrongCoupling.Pekar

/-- The ordinary, everywhere absolutely convergent Yukawa integral. -/
def minimizerRepresentative (u : WeakSpace 1) (x : ℝ³) : ℂ :=
  yukawaConvolution (-3 * massEnergy 1) (potentialTimesElectron u) x

lemma continuous_minimizerRepresentative (u : WeakSpace 1) :
    Continuous (minimizerRepresentative u) := continuous_minimizer_yukawa u

lemma minimizerRepresentative_ae (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1) :
    u.val (MultiIndex.zero 1) =ᵐ[volume] minimizerRepresentative u :=
  minimizer_yukawa_ae u hmass henergy

private lemma representative_eq_real_source (u : WeakSpace 1)
    (hreal : ∀ᵐ y ∂volume, (potentialTimesElectron u y).im = 0)
    (x : ℝ³) :
    minimizerRepresentative u x =
      yukawaConvolution (-3 * massEnergy 1)
        (fun y => ((potentialTimesElectron u y).re : ℂ)) x := by
  apply integral_congr_ae
  filter_upwards [hreal] with y hy
  have he : potentialTimesElectron u y = ((potentialTimesElectron u y).re : ℂ) := by
    apply Complex.ext
    · simp only [Complex.ofReal_re]
    · simpa only [Complex.ofReal_im] using hy
  exact congrArg (fun z : ℂ => (yukawaKernel (-3 * massEnergy 1) (x - y) : ℂ) * z) he

/-- Strict positivity of the same continuous ordinary integral. -/
theorem minimizerRepresentative_re_pos (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (hreal : ∀ᵐ x ∂volume, (u.val (MultiIndex.zero 1) x).im = 0)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re)
    (x : ℝ³) : 0 < (minimizerRepresentative u x).re := by
  obtain ⟨hfi, hfp, hfne, hfre⟩ := potentialTimesElectron_real_nonneg_nonzero u hmass hreal hpos
  rw [representative_eq_real_source u hfi x]
  exact yukawaConvolution_ofReal_re_pos neg_three_mul_massEnergy_pos
    (potentialTimesElectron_re_memLp u) hfp hfre x

lemma minimizerRepresentative_im (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (hreal : ∀ᵐ x ∂volume, (u.val (MultiIndex.zero 1) x).im = 0)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re)
    (x : ℝ³) : (minimizerRepresentative u x).im = 0 := by
  have hfi := (potentialTimesElectron_real_nonneg_nonzero u hmass hreal hpos).1
  rw [representative_eq_real_source u hfi x]
  exact yukawaConvolution_ofReal_im _ _ _

/-- The continuous representative of a nonnegative minimizer is real and strictly positive
everywhere. -/
theorem exists_strictly_positive_representative (u : WeakSpace 1)
    (hmass : ‖u.val (MultiIndex.zero 1)‖ ^ 2 = 1)
    (henergy : electronEnergy u = massEnergy 1)
    (hreal : ∀ᵐ x ∂volume, (u.val (MultiIndex.zero 1) x).im = 0)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ (u.val (MultiIndex.zero 1) x).re) :
    ∃ f : ℝ³ → ℝ, Continuous f ∧ (∀ x, 0 < f x) ∧
      u.val (MultiIndex.zero 1) =ᵐ[volume] (fun x => (f x : ℂ)) := by
  refine ⟨fun x => (minimizerRepresentative u x).re,
    Complex.continuous_re.comp (continuous_minimizerRepresentative u),
    minimizerRepresentative_re_pos u hmass hreal hpos, ?_⟩
  filter_upwards [minimizerRepresentative_ae u hmass henergy] with x hx
  rw [hx]
  apply Complex.ext
  · simp only [Complex.ofReal_re]
  · simpa only [Complex.ofReal_im] using minimizerRepresentative_im u hmass hreal hpos x

end StrongCoupling.Pekar

end
