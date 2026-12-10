module

public import StrongCoupling.Analysis.Riesz.Energy
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Coulomb pairing of nonnegative densities

The potential of an L¹ ∩ L³ density is finite at every point. Separating
the unit ball and integrating the inverse square yields an explicit bound.
A nonzero density gives strictly positive interaction energy.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Metric

namespace StrongCoupling.Analysis.Riesz

/-- A strictly positive kernel detects every nonzero nonnegative density class. -/
lemma integral_pos_of_ae_pos_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {k ρ : α → ℝ} (hk : ∀ᵐ y ∂μ, 0 < k y) (hρ : ∀ᵐ y ∂μ, 0 ≤ ρ y)
    (hne : ¬ ρ =ᵐ[μ] 0) (hi : Integrable (fun y => k y * ρ y) μ) :
    0 < ∫ y, k y * ρ y ∂μ := by
  have hn : ∀ᵐ y ∂μ, 0 ≤ k y * ρ y := by
    filter_upwards [hk, hρ] with y hky hρy
    exact mul_nonneg hky.le hρy
  have hprod : ¬ (fun y => k y * ρ y) =ᵐ[μ] 0 := by
    intro hz
    apply hne
    filter_upwards [hk, hz] with y hky hzy
    exact (mul_eq_zero.mp hzy).resolve_left (ne_of_gt hky)
  apply lt_of_le_of_ne (integral_nonneg_of_ae hn)
  intro heq
  exact hprod ((integral_eq_zero_iff_of_nonneg_ae hn hi).mp heq.symm)


local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- The Coulomb pairing before multiplication by the constant `1 / (4π)`. -/
def coulombPairing (ρ σ : ℝ³ → ℝ) : ℝ :=
  ∫ x, ρ x * ∫ y, ‖x - y‖⁻¹ * σ y

private def nearKernel : ℝ³ → ℝ :=
  (closedBall 0 1).indicator (fun z => (‖z‖ ^ 2)⁻¹)

private theorem integrable_nearKernel : Integrable nearKernel volume := by
  apply (integrable_indicator_iff measurableSet_closedBall).mpr
  simpa using (MathPhys.integrableOn_closedBall_norm_rpow
    (μ := (volume : Measure ℝ³)) (s := -(2 : ℝ)) (by norm_num) 1)

private theorem integral_nearKernel : ∫ z, nearKernel z = 4 * Real.pi := by
  rw [nearKernel, integral_indicator measurableSet_closedBall,
    MathPhys.integral_closedBall_inv_norm_sq (by simp), measureReal_def,
    EuclideanSpace.volume_ball_fin_three]
  rw [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]
  norm_num
  ring

private theorem kernel_mul_le (z : ℝ³) {a : ℝ} (ha : 0 ≤ a) :
    ‖z‖⁻¹ * a ≤ 2 * a + a ^ 3 + nearKernel z := by
  by_cases hz : ‖z‖ ≤ 1
  · rw [nearKernel, Set.indicator_of_mem (mem_closedBall_zero_iff.mpr hz), ← inv_pow]
    nlinarith [sq_nonneg (a - ‖z‖⁻¹), sq_nonneg a, sq_nonneg ‖z‖⁻¹,
      mul_nonneg ha (sq_nonneg (a - 1))]
  · rw [nearKernel, Set.indicator_of_notMem (mt mem_closedBall_zero_iff.mp hz)]
    have h : ‖z‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_of_not_ge hz)
    nlinarith [mul_le_mul_of_nonneg_right h ha, pow_nonneg ha 3]

variable {ρ : ℝ³ → ℝ} (hm : Measurable ρ) (hn : ∀ x, 0 ≤ ρ x)
    (h₁ : MemLp ρ 1 volume) (h₃ : MemLp ρ 3 volume)

include hm hn h₁ h₃ in
theorem coulombPotential_bound (x : ℝ³) :
    Integrable (fun y => ‖x - y‖⁻¹ * ρ y) volume ∧
    (∫ y, ‖x - y‖⁻¹ * ρ y) ≤ 2 * (∫ y, ρ y) + (∫ y, ρ y ^ 3) + 4 * Real.pi := by
  have hi := memLp_one_iff_integrable.mp h₁
  have hpow : Integrable (fun y => ρ y ^ 3) volume := by
    have h := MemLp.integrable_norm_pow (f := ρ) (p := 3)
      (μ := volume) (by simpa using h₃) (by norm_num)
    simpa only [Real.norm_of_nonneg (hn _)] using h
  have hnear := (volume.measurePreserving_sub_left x).integrable_comp_of_integrable
    integrable_nearKernel
  have ht := ((hi.const_mul 2).add hpow).add hnear
  have hmem : Integrable (fun y => ‖x - y‖⁻¹ * ρ y) volume := by
    apply ht.mono' (((measurable_const.sub measurable_id).norm.fun_inv.mul hm).aestronglyMeasurable)
    refine Eventually.of_forall fun y => ?_
    change ‖‖x - y‖⁻¹ * ρ y‖ ≤ 2 * ρ y + ρ y ^ 3 + nearKernel (x - y)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hn _))]
    exact kernel_mul_le _ (hn _)
  refine ⟨hmem, (integral_mono hmem ht (fun y => kernel_mul_le _ (hn _))).trans_eq ?_⟩
  rw [integral_add' ((hi.const_mul 2).add hpow) hnear, integral_add' (hi.const_mul 2) hpow,
    integral_const_mul]
  congr 1
  exact ((volume.measurePreserving_sub_left x).integral_comp
    (Homeomorph.subLeft x).measurableEmbedding nearKernel).trans integral_nearKernel

include hm hn h₁ h₃ in
theorem integrable_coulombPairing :
    Integrable (fun x => ρ x * ∫ y, ‖x - y‖⁻¹ * ρ y) volume := by
  have h := (integrable_coulombEnergy hm hn h₁ h₃).integral_prod_left
  simpa only [integral_const_mul] using h

include hm hn h₁ h₃ in
theorem coulombPairing_le :
    coulombPairing ρ ρ ≤ (∫ x, ρ x) *
      (2 * (∫ y, ρ y) + (∫ y, ρ y ^ 3) + 4 * Real.pi) := by
  rw [← integral_mul_const]
  exact integral_mono (integrable_coulombPairing hm hn h₁ h₃)
    ((memLp_one_iff_integrable.mp h₁).mul_const _) fun x =>
      mul_le_mul_of_nonneg_left (coulombPotential_bound hm hn h₁ h₃ x).2 (hn x)

include hm hn h₁ h₃ in
theorem coulombPairing_pos (hne : ¬ ρ =ᵐ[volume] 0) : 0 < coulombPairing ρ ρ := by
  have hp (x : ℝ³) : 0 < ∫ y, ‖x - y‖⁻¹ * ρ y := by
    refine integral_pos_of_ae_pos_mul ?_ (Eventually.of_forall hn) hne
      (coulombPotential_bound hm hn h₁ h₃ x).1
    filter_upwards [show ∀ᵐ y ∂volume, x ≠ y by rw [ae_iff]; simp] with y hy
    exact inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hy))
  have hi : Integrable (fun x => (∫ y, ‖x - y‖⁻¹ * ρ y) * ρ x) volume :=
    (integrable_coulombPairing hm hn h₁ h₃).congr
      (Eventually.of_forall (fun _ => mul_comm _ _))
  calc
    0 < ∫ x, (∫ y, ‖x - y‖⁻¹ * ρ y) * ρ x :=
      integral_pos_of_ae_pos_mul (Eventually.of_forall hp) (Eventually.of_forall hn) hne hi
    _ = coulombPairing ρ ρ := integral_congr_ae (Eventually.of_forall (fun _ => mul_comm _ _))

end StrongCoupling.Analysis.Riesz
