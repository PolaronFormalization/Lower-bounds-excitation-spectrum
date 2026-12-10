module

public import StrongCoupling.Analysis.Riesz.Convolution
public import MathPhys.Analysis.Measure.L2

/-!
# Riesz potentials of nonnegative densities

For `ρ ∈ L¹ ∩ L³` on ℝ³ the Coulomb integral is finite. The convolution
square identity then gives an L² potential. This proof keeps the integrals
nonnegative until finiteness is available and uses the normalization
`w(x) = 1/(4π|x|)` for the Coulomb kernel.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Metric Filter
open scoped ENNReal

namespace StrongCoupling.Analysis.Riesz

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

variable {ρ : ℝ³ → ℝ}

private def localInverseSquare : ℝ³ → ℝ :=
  (closedBall 0 1).indicator (fun z => ‖z‖ ^ (-(2 : ℝ)))

private theorem integrable_localInverseSquare : Integrable localInverseSquare volume :=
  (integrable_indicator_iff measurableSet_closedBall).mpr
    (MathPhys.integrableOn_closedBall_norm_rpow (by norm_num) 1)

/-- At distances up to one, Young's inequality separates the singularity
from the density. Beyond one the inverse distance is bounded by one. -/
private theorem inv_norm_mul_le (z : ℝ³) {a : ℝ} (ha : 0 ≤ a) :
    ‖z‖⁻¹ * a ≤ a + a ^ 2 + localInverseSquare z := by
  by_cases hz : ‖z‖ ≤ 1
  · rw [localInverseSquare, Set.indicator_of_mem (mem_closedBall_zero_iff.mpr hz)]
    have he : ‖z‖ ^ (-(2 : ℝ)) = (‖z‖⁻¹) ^ 2 := by norm_num
    rw [he]
    nlinarith [sq_nonneg (a - ‖z‖⁻¹), sq_nonneg a, sq_nonneg ‖z‖⁻¹]
  · rw [localInverseSquare, Set.indicator_of_notMem (mt mem_closedBall_zero_iff.mp hz)]
    have h : ‖z‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_of_not_ge hz)
    nlinarith [mul_le_mul_of_nonneg_right h ha, sq_nonneg a]

/-- Absolute integrability of the unnormalized Coulomb energy. -/
theorem integrable_coulombEnergy (hm : Measurable ρ) (hn : ∀ x, 0 ≤ ρ x)
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume) :
    Integrable (fun q : ℝ³ × ℝ³ => ρ q.1 * (‖q.1 - q.2‖⁻¹ * ρ q.2)) volume := by
  have hi := memLp_one_iff_integrable.mp h₁
  have hpow : Integrable (fun x => ‖ρ x‖ ^ 3) volume :=
    MemLp.integrable_norm_pow (p := 3) (by simpa using h₃) (by norm_num)
  have hs : Integrable (fun x => ρ x ^ 2) volume := by
    apply (hi.add hpow).mono' (hm.pow_const (2 : ℕ)).aestronglyMeasurable
    refine Eventually.of_forall fun x => ?_
    change ‖ρ x ^ 2‖ ≤ ρ x + ‖ρ x‖ ^ 3
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (hn x)]
    nlinarith [mul_nonneg (hn x) (sq_nonneg (ρ x - 1)), sq_nonneg (ρ x)]
  have hfar := hi.mul_prod (hi.add hs)
  have hnear := (measurePreserving_prod_sub volume volume).integrable_comp_of_integrable
    (hi.mul_prod integrable_localInverseSquare)
  have hm' : Measurable (fun q : ℝ³ × ℝ³ => ρ q.1 * (‖q.1 - q.2‖⁻¹ * ρ q.2)) :=
    (hm.comp measurable_fst).mul
      ((measurable_fst.sub measurable_snd).norm.fun_inv.mul (hm.comp measurable_snd))
  apply (hfar.add hnear).mono' hm'.aestronglyMeasurable
  refine Eventually.of_forall fun q => ?_
  change ‖ρ q.1 * (‖q.1 - q.2‖⁻¹ * ρ q.2)‖ ≤
    ρ q.1 * (ρ q.2 + ρ q.2 ^ 2) + ρ q.1 * localInverseSquare (q.2 - q.1)
  rw [Real.norm_of_nonneg (mul_nonneg (hn _) (mul_nonneg (by positivity) (hn _))),
    norm_sub_rev, ← mul_add]
  exact mul_le_mul_of_nonneg_left (inv_norm_mul_le _ (hn _)) (hn _)

/-- Convolution with the order-one Riesz kernel. -/
def potential (ρ : ℝ³ → ℝ) (x : ℝ³) : ℝ :=
  ∫ y, rieszKernel (x - y) * ρ y

private def extendedPotential (ρ : ℝ³ → ℝ) (x : ℝ³) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (rieszKernel (x - y)) * ENNReal.ofReal (ρ y)

private theorem measurable_extendedPotential (hm : Measurable ρ) :
    Measurable (extendedPotential ρ) := by
  have hk : Measurable (fun q : ℝ³ × ℝ³ =>
      ENNReal.ofReal (rieszKernel (q.1 - q.2)) * ENNReal.ofReal (ρ q.2)) :=
    (ENNReal.measurable_ofReal.comp (measurable_rieszKernel.comp
      (measurable_fst.sub measurable_snd))).mul (ENNReal.measurable_ofReal.comp (hm.comp measurable_snd))
  exact hk.lintegral_prod_right'

private theorem potential_eq_toReal (hm : Measurable ρ) (hn : ∀ x, 0 ≤ ρ x) (x : ℝ³) :
    potential ρ x = (extendedPotential ρ x).toReal := by
  have h : Measurable (fun y => rieszKernel (x - y) * ρ y) :=
    (measurable_rieszKernel.comp (measurable_const.sub measurable_id)).mul hm
  unfold potential extendedPotential
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (fun y => mul_nonneg (rieszKernel_nonneg _) (hn y)))
    h.aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_mul (rieszKernel_nonneg _)]

private theorem lintegral_extendedPotential_sq (hm : Measurable ρ) (hn : ∀ x, 0 ≤ ρ x)
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume) :
    (∫⁻ x, (extendedPotential ρ x) ^ (2 : ℕ)) =
      ENNReal.ofReal ((1 / (4 * Real.pi)) * ∫ x, ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y) := by
  have hi := integrable_coulombEnergy hm hn h₁ h₃
  let A := fun q : ℝ³ × ℝ³ => ρ q.1 * (‖q.1 - q.2‖⁻¹ * ρ q.2)
  have he : (∫ q, A q) = ∫ x, ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y := by
    rw [show (volume : Measure (ℝ³ × ℝ³)) = (volume : Measure ℝ³).prod volume from rfl,
      integral_prod A hi]
    simp only [A, integral_const_mul]
  have hA (q : ℝ³ × ℝ³) : 0 ≤ A q :=
    mul_nonneg (hn _) (mul_nonneg (by positivity) (hn _))
  rw [← he, ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
      (Eventually.of_forall fun q => mul_nonneg (by positivity) (hA q))]
  unfold extendedPotential
  have hmeas : Measurable (fun y => ENNReal.ofReal (ρ y)) := ENNReal.measurable_ofReal.comp hm
  rw [lintegral_potential_sq_eq_coulombEnergy hmeas]
  apply lintegral_congr
  intro q
  rw [← ENNReal.ofReal_mul (hn _), ← ENNReal.ofReal_mul (mul_nonneg (hn _) (hn _))]
  congr 1
  simp only [coulombKernel, one_div, mul_inv_rev]
  ring

/-- The spatial convolution defining the potential converges absolutely almost everywhere. -/
theorem integrable_potential_ae (hm : Measurable ρ) (hn : ∀ x, 0 ≤ ρ x)
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume) :
    ∀ᵐ x ∂volume, Integrable (fun y => rieszKernel (x - y) * ρ y) volume := by
  have hf : (∫⁻ x, (extendedPotential ρ x) ^ (2 : ℕ)) ≠ ⊤ := by
    rw [lintegral_extendedPotential_sq hm hn h₁ h₃]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top ((measurable_extendedPotential hm).pow_const (2 : ℕ)) hf] with x hx
  have hfin : extendedPotential ρ x ≠ ⊤ :=
    fun he => hx.ne (ENNReal.pow_eq_top_iff.mpr ⟨he, by decide⟩)
  have h : Measurable (fun y => rieszKernel (x - y) * ρ y) :=
    (measurable_rieszKernel.comp (measurable_const.sub measurable_id)).mul hm
  refine ⟨h.aestronglyMeasurable, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall (fun y => mul_nonneg (rieszKernel_nonneg _) (hn y)))).mpr
  simp_rw [ENNReal.ofReal_mul (rieszKernel_nonneg _)]
  exact lt_top_iff_ne_top.mpr hfin

/-- Square integrability and the exact Coulomb normalization of the potential. -/
theorem potential_energy (hm : Measurable ρ) (hn : ∀ x, 0 ≤ ρ x)
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume) :
    MemLp (potential ρ) 2 volume ∧
    (∫ x, ‖potential ρ x‖ ^ 2) =
      1 / (4 * Real.pi) * ∫ x, ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y := by
  have he := lintegral_extendedPotential_sq hm hn h₁ h₃
  have hf : (∫⁻ x, (extendedPotential ρ x) ^ (2 : ℕ)) ≠ ⊤ := he ▸ ENNReal.ofReal_ne_top
  have hs := (measurable_extendedPotential hm).pow_const (2 : ℕ)
  have hsq (x : ℝ³) : ‖potential ρ x‖ ^ 2 = ((extendedPotential ρ x) ^ (2 : ℕ)).toReal := by
    rw [potential_eq_toReal hm hn, ENNReal.toReal_pow, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  constructor
  · have hm' : Measurable (potential ρ) := by
      rw [funext (potential_eq_toReal hm hn)]
      exact (measurable_extendedPotential hm).ennreal_toReal
    apply (memLp_two_iff_integrable_sq_norm hm'.aestronglyMeasurable).mpr
    simp_rw [hsq]
    exact integrable_toReal_of_lintegral_ne_top hs.aemeasurable hf
  · simp_rw [hsq]
    rw [integral_toReal hs.aemeasurable (ae_lt_top hs hf), he, ENNReal.toReal_ofReal]
    exact mul_nonneg (by positivity) (integral_nonneg fun x => mul_nonneg (hn x)
      (integral_nonneg fun y => mul_nonneg (by positivity) (hn y)))

end StrongCoupling.Analysis.Riesz
