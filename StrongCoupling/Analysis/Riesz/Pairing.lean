module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Integral.Prod
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Riesz.Fourier
public import StrongCoupling.Analysis.Riesz.Potential
public import StrongCoupling.Analysis.Riesz.RealDensities
public import StrongCoupling.Analysis.Sobolev

/-!
# Symmetry and continuity of the Coulomb pairing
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
open scoped ENNReal Topology
namespace StrongCoupling.Analysis.Riesz
local instance pairingThree : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance pairingTop : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨by simp⟩

def coulombPotentialLpTop {ρ : ℝ³ → ℂ}
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume) :
    Lp ℂ ∞ (volume : Measure ℝ³) :=
  (coulombPotential_memLp_top h₁ h₃).toLp (coulombPotential ρ)

lemma norm_coulombPotentialLpTop_sub_le {ρ σ : ℝ³ → ℂ}
    (hρ₁ : MemLp ρ 1 volume) (hρ₃ : MemLp ρ 3 volume)
    (hσ₁ : MemLp σ 1 volume) (hσ₃ : MemLp σ 3 volume) :
    ‖coulombPotentialLpTop hρ₁ hρ₃ - coulombPotentialLpTop hσ₁ hσ₃‖ ≤
      (8 * Real.pi / 3) ^ (2 / 3 : ℝ) * ‖hρ₃.toLp ρ - hσ₃.toLp σ‖ +
        ‖hρ₁.toLp ρ - hσ₁.toLp σ‖ := by
  have he : coulombPotentialLpTop hρ₁ hρ₃ - coulombPotentialLpTop hσ₁ hσ₃ =
      coulombPotentialLpTop (hρ₁.sub hσ₁) (hρ₃.sub hσ₃) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (coulombPotentialLpTop hρ₁ hρ₃)
      (coulombPotentialLpTop hσ₁ hσ₃),
      (coulombPotential_memLp_top hρ₁ hρ₃).coeFn_toLp,
      (coulombPotential_memLp_top hσ₁ hσ₃).coeFn_toLp,
      (coulombPotential_memLp_top (hρ₁.sub hσ₁) (hρ₃.sub hσ₃)).coeFn_toLp]
      with x hs hρ hσ hd
    change coulombPotentialLpTop hρ₁ hρ₃ x = coulombPotential ρ x at hρ
    change coulombPotentialLpTop hσ₁ hσ₃ x = coulombPotential σ x at hσ
    change coulombPotentialLpTop (hρ₁.sub hσ₁) (hρ₃.sub hσ₃) x =
      coulombPotential (ρ - σ) x at hd
    rw [hs]
    change coulombPotentialLpTop hρ₁ hρ₃ x - coulombPotentialLpTop hσ₁ hσ₃ x = _
    rw [hρ, hσ, hd, coulombPotential_sub hρ₁ hρ₃ hσ₁ hσ₃]
  rw [he]
  have hb := norm_coulombPotential_top_le (hρ₁.sub hσ₁) (hρ₃.sub hσ₃) 1 (by norm_num)
  rw [MemLp.toLp_sub, MemLp.toLp_sub] at hb
  simpa only [coulombPotentialLpTop, mul_one, inv_one, one_mul] using hb

theorem tendsto_coulombPotentialLpTop {ρₙ : ℕ → ℝ³ → ℂ}
    {ρ : ℝ³ → ℂ}
    (h₁ : ∀ n, MemLp (ρₙ n) 1 volume) (h₃ : ∀ n, MemLp (ρₙ n) 3 volume)
    (hρ₁ : MemLp ρ 1 volume) (hρ₃ : MemLp ρ 3 volume)
    (ht₁ : Tendsto (fun n => (h₁ n).toLp (ρₙ n)) atTop (𝓝 (hρ₁.toLp ρ)))
    (ht₃ : Tendsto (fun n => (h₃ n).toLp (ρₙ n)) atTop (𝓝 (hρ₃.toLp ρ))) :
    Tendsto (fun n => coulombPotentialLpTop (h₁ n) (h₃ n)) atTop
      (𝓝 (coulombPotentialLpTop hρ₁ hρ₃)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := ((tendsto_iff_norm_sub_tendsto_zero.mp ht₃).const_mul
    ((8 * Real.pi / 3) ^ (2 / 3 : ℝ))).add (tendsto_iff_norm_sub_tendsto_zero.mp ht₁)
  apply squeeze_zero (fun _ => norm_nonneg _)
    (fun n => norm_coulombPotentialLpTop_sub_le (h₁ n) (h₃ n) hρ₁ hρ₃)
  simpa only [mul_zero, zero_add] using ht

def coulombQuadraticPairing (ρ : ℝ³ → ℂ) : ℂ :=
  ∫ x, star (ρ x) * coulombPotential ρ x

private def conjugateL1 : Lp ℂ 1 (volume : Measure ℝ³) →L[ℝ]
    Lp ℂ 1 (volume : Measure ℝ³) :=
  Complex.conjCLE.toContinuousLinearMap.compLpL 1 volume

private lemma coulombQuadraticPairing_eq {ρ : ℝ³ → ℂ}
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume) :
    coulombQuadraticPairing ρ = (ContinuousLinearMap.mul ℂ ℂ).lpPairing volume 1 ∞
      (conjugateL1 (h₁.toLp ρ)) (coulombPotentialLpTop h₁ h₃) := by
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [Complex.conjCLE.toContinuousLinearMap.coeFn_compLpL (h₁.toLp ρ),
    h₁.coeFn_toLp, (coulombPotential_memLp_top h₁ h₃).coeFn_toLp]
    with x hc hρ hp
  change star (ρ x) * coulombPotential ρ x = conjugateL1 (h₁.toLp ρ) x *
    coulombPotentialLpTop h₁ h₃ x
  change conjugateL1 (h₁.toLp ρ) x = Complex.conjCLE (h₁.toLp ρ x) at hc
  change coulombPotentialLpTop h₁ h₃ x = coulombPotential ρ x at hp
  rw [hc, hρ, hp]
  rfl

theorem tendsto_coulombQuadraticPairing {ρₙ : ℕ → ℝ³ → ℂ}
    {ρ : ℝ³ → ℂ}
    (h₁ : ∀ n, MemLp (ρₙ n) 1 volume) (h₃ : ∀ n, MemLp (ρₙ n) 3 volume)
    (hρ₁ : MemLp ρ 1 volume) (hρ₃ : MemLp ρ 3 volume)
    (ht₁ : Tendsto (fun n => (h₁ n).toLp (ρₙ n)) atTop (𝓝 (hρ₁.toLp ρ)))
    (ht₃ : Tendsto (fun n => (h₃ n).toLp (ρₙ n)) atTop (𝓝 (hρ₃.toLp ρ))) :
    Tendsto (fun n => coulombQuadraticPairing (ρₙ n)) atTop (𝓝 (coulombQuadraticPairing ρ)) := by
  have hc := (conjugateL1.continuous.tendsto (hρ₁.toLp ρ)).comp ht₁
  have hp := tendsto_coulombPotentialLpTop h₁ h₃ hρ₁ hρ₃ ht₁ ht₃
  have ht := (((ContinuousLinearMap.mul ℂ ℂ).lpPairing volume 1 ∞).continuous.tendsto
    (conjugateL1 (hρ₁.toLp ρ))).comp hc
  let E := Lp ℂ ∞ (volume : Measure ℝ³)
  have heval : Continuous (fun z : (E →L[ℂ] ℂ) × E => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  have hlim := (heval.tendsto _).comp (ht.prodMk_nhds hp)
  simpa only [Function.comp_def, coulombQuadraticPairing_eq (h₁ _) (h₃ _),
    coulombQuadraticPairing_eq hρ₁ hρ₃] using hlim

end StrongCoupling.Analysis.Riesz

end

section

open MeasureTheory Filter
open scoped ENNReal
namespace StrongCoupling.Analysis.Riesz
local instance pairingThree2 : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem integrable_real_coulombPairing {ρ σ : ℝ³ → ℝ}
    (hρ : MemLp ρ 1 volume) (hσ₁ : MemLp σ 1 volume) (hσ₃ : MemLp σ 3 volume) :
    Integrable (fun q : ℝ³ × ℝ³ =>
      ρ q.1 * (‖q.1 - q.2‖⁻¹ * σ q.2))
      ((volume : Measure ℝ³).prod volume) := by
  have hk : Measurable (fun q : ℝ³ × ℝ³ =>
      ‖q.1 - q.2‖⁻¹) := (measurable_fst.sub measurable_snd).norm.fun_inv
  have hm : AEStronglyMeasurable (fun q : ℝ³ × ℝ³ =>
      ρ q.1 * (‖q.1 - q.2‖⁻¹ * σ q.2))
      ((volume : Measure ℝ³).prod volume) := by
    have h := hρ.aestronglyMeasurable.aemeasurable.comp_fst.mul
      (hk.aemeasurable.mul hσ₁.aestronglyMeasurable.aemeasurable.comp_snd)
    simpa only [Pi.mul_def] using h.aestronglyMeasurable
  apply (integrable_prod_iff hm).mpr
  constructor
  · exact Eventually.of_forall (fun x =>
      (integrable_real_coulombIntegrand hσ₁ hσ₃ x).const_mul (ρ x))
  change Integrable (fun x : ℝ³ =>
    ∫ y : ℝ³, ‖ρ x * (‖x - y‖⁻¹ * σ y)‖) volume
  let τ := fun y : ℝ³ => ‖σ y‖
  have hτ₁ : MemLp (fun y => (τ y : ℂ)) 1 volume := hσ₁.norm.ofReal
  have hτ₃ : MemLp (fun y => (τ y : ℂ)) 3 volume := hσ₃.norm.ofReal
  let T := fun x : ℝ³ => ∫ y, ‖x - y‖⁻¹ * τ y
  have heT (x : ℝ³) :
      T x = (coulombPotential (fun y => (τ y : ℂ)) x).re := by
    rw [coulombPotential_ofReal, Complex.ofReal_re]
  let C := (8 * Real.pi / 3) ^ (2 / 3 : ℝ) * ‖hτ₃.toLp (fun y => (τ y : ℂ))‖ +
    ‖hτ₁.toLp (fun y => (τ y : ℂ))‖
  have hTbound (x : ℝ³) : ‖T x‖ ≤ C := by
    rw [heT, Real.norm_eq_abs]
    apply (Complex.abs_re_le_norm _).trans
    simpa only [mul_one, inv_one, one_mul] using
      norm_coulombPotential_le hτ₁ hτ₃ 1 (by norm_num) x
  have hTm : AEStronglyMeasurable T volume := by
    have h : AEStronglyMeasurable
        (fun x : ℝ³ => (coulombPotential (fun y => (τ y : ℂ)) x).re)
        volume := (Complex.continuous_re.comp
      (coulombPotential_continuous_vanishes hτ₁ hτ₃).1).aestronglyMeasurable
    exact h.congr (Eventually.of_forall (fun x => (heT x).symm))
  have hi : Integrable (fun x => ‖ρ x‖ * T x) volume :=
    (memLp_one_iff_integrable.mp hρ).norm.mul_bdd hTm (Eventually.of_forall hTbound)
  have he : (fun x : ℝ³ =>
      ∫ y, ‖ρ x * (‖x - y‖⁻¹ * σ y)‖) = (fun x => ‖ρ x‖ * T x) := by
    funext x
    calc
      _ = ∫ y, ‖ρ x‖ * (‖x - y‖⁻¹ * ‖σ y‖) := by
        apply integral_congr_ae
        exact Eventually.of_forall (fun y => by
          change ‖ρ x * (‖x - y‖⁻¹ * σ y)‖ = _
          rw [norm_mul, norm_mul, norm_inv, Real.norm_of_nonneg (norm_nonneg _)])
      _ = _ := integral_const_mul _ _
  simpa only [he] using hi

theorem real_coulombPairing_symmetric {ρ σ : ℝ³ → ℝ}
    (hρ₁ : MemLp ρ 1 volume) (_hρ₃ : MemLp ρ 3 volume)
    (hσ₁ : MemLp σ 1 volume) (hσ₃ : MemLp σ 3 volume) :
    (∫ x, ρ x * ∫ y, ‖x - y‖⁻¹ * σ y) =
      ∫ x, σ x * ∫ y, ‖x - y‖⁻¹ * ρ y := by
  have hi := integrable_real_coulombPairing hρ₁ hσ₁ hσ₃
  calc
    _ = ∫ x, ∫ y, ρ x * (‖x - y‖⁻¹ * σ y) := by
      simp only [integral_const_mul]
    _ = ∫ y, ∫ x, ρ x * (‖x - y‖⁻¹ * σ y) := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro y
      calc
        _ = ∫ x, σ y * (‖y - x‖⁻¹ * ρ x) := by
          apply integral_congr_ae
          exact Eventually.of_forall (fun x => by
            change ρ x * (‖x - y‖⁻¹ * σ y) = _
            rw [norm_sub_rev]
            ring)
        _ = _ := integral_const_mul _ _

end StrongCoupling.Analysis.Riesz

end
