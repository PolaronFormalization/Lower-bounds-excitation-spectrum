module

public import MathPhys.Analysis.Measure.RadialTail
public import MathPhys.Analysis.Measure.L2
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Square-integrable resolvent weights in three dimensions

The scalar weight `(1+|x|²)⁻¹` is square integrable in dimension three.
Translations and reflection preserve its L² norm. This supplies a uniform
convolution estimate by the L² Cauchy–Schwarz inequality.
-/

@[expose] public section

noncomputable section

open Set Metric MeasureTheory
open scoped Topology

namespace MathPhys

variable {E : Type*} [NormedAddCommGroup E]

/-- The scalar resolvent weight at energy minus one. -/
def resolventWeight (x : E) : ℝ := (1 + ‖x‖ ^ 2)⁻¹

theorem resolventWeight_continuous : Continuous (resolventWeight (E := E)) := by
  unfold resolventWeight
  exact (continuous_const.add (continuous_norm.pow 2)).inv₀ (fun x => by
    change (1 : ℝ) + ‖x‖ ^ 2 ≠ 0
    positivity)

theorem resolventWeight_nonneg (x : E) : 0 ≤ resolventWeight x := by
  unfold resolventWeight
  positivity

theorem resolventWeight_le_one (x : E) : resolventWeight x ≤ 1 :=
  inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖x‖])

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E]
  [BorelSpace E] [Nontrivial E] [volume.IsAddHaarMeasure (G := E)]

/-- The squared resolvent weight is globally integrable in dimension three. -/
theorem resolventWeight_sq_integrable (hd : Module.finrank ℝ E = 3) :
    Integrable (fun x : E => resolventWeight x ^ 2) volume := by
  have hlo : IntegrableOn (fun x : E => resolventWeight x ^ 2) (closedBall 0 1) volume :=
    (resolventWeight_continuous.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hhi : IntegrableOn (fun x : E => resolventWeight x ^ 2) (closedBall 0 1)ᶜ volume := by
    apply (integrableOn_compl_closedBall_inv_norm_pow_four hd zero_lt_one).mono'
      (resolventWeight_continuous.pow 2).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with x hx
    have hx' : 1 < ‖x‖ := by simpa only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le] using hx
    have hpos : 0 < ‖x‖ := zero_lt_one.trans hx'
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hb : resolventWeight x ≤ (‖x‖ ^ 2)⁻¹ := by
      apply inv_anti₀ (sq_pos_of_pos hpos)
      linarith
    have h := pow_le_pow_left₀ (resolventWeight_nonneg x) hb 2
    change resolventWeight x ^ 2 ≤ (‖x‖ ^ 4)⁻¹
    simpa only [inv_pow, ← pow_mul, Nat.reduceMul] using h
  simpa only [union_compl_self, integrableOn_univ] using hlo.union hhi

theorem resolventWeight_memLp (hd : Module.finrank ℝ E = 3) :
    MemLp (resolventWeight (E := E)) 2 volume :=
  (memLp_two_iff_integrable_sq resolventWeight_continuous.aestronglyMeasurable).mpr
    (resolventWeight_sq_integrable hd)

/-- Reflection around a fixed center, as a measure-preserving equivalence. -/
def reflection (q : E) : E ≃ᵐ E where
  toFun x := q - x
  invFun x := q - x
  left_inv x := sub_sub_cancel q x
  right_inv x := sub_sub_cancel q x
  measurable_toFun := measurable_const.sub measurable_id
  measurable_invFun := measurable_const.sub measurable_id

omit [Nontrivial E] in
theorem reflection_preserving (q : E) : MeasurePreserving (reflection q) volume volume := by
  exact (volume : Measure E).measurePreserving_sub_left q

theorem resolventWeight_shift_memLp (hd : Module.finrank ℝ E = 3) (q : E) :
    MemLp (fun x => resolventWeight (q - x)) 2 volume :=
  (resolventWeight_memLp hd).comp_measurePreserving (reflection_preserving q)

omit [Nontrivial E] in
theorem resolventWeight_shift_integral (q : E) :
    (∫ x, resolventWeight (q - x) ^ 2) = ∫ x : E, resolventWeight x ^ 2 :=
  (reflection_preserving q).integral_comp' (fun x => resolventWeight x ^ 2)

/-- A fixed finite constant controls all translates of the scalar weight. -/
def resolventWeightNorm : ℝ := Real.sqrt (∫ x : E, resolventWeight x ^ 2)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [Nontrivial E]
    [volume.IsAddHaarMeasure (G := E)] in
theorem resolventWeightNorm_nonneg : 0 ≤ resolventWeightNorm (E := E) := Real.sqrt_nonneg _

/-- Cauchy–Schwarz bounds convolution uniformly in the translate. -/
theorem integral_mul_resolventWeight_le (hd : Module.finrank ℝ E = 3)
    {f : E → ℝ} (hf : MemLp f 2 volume) (h0 : ∀ x, 0 ≤ f x) (q : E) :
    (∫ x, f x * resolventWeight (q - x)) ≤
      Real.sqrt (∫ x, f x ^ 2) * resolventWeightNorm (E := E) := by
  have hf' : MemLp f (ENNReal.ofReal (2 : ℝ)) volume := by simpa using hf
  have hg' : MemLp (fun x => resolventWeight (q - x)) (ENNReal.ofReal (2 : ℝ)) volume := by
    simpa using resolventWeight_shift_memLp hd q
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg
    (show (2 : ℝ).HolderConjugate 2 by rw [Real.holderConjugate_iff]; norm_num)
    (Filter.Eventually.of_forall h0)
    (Filter.Eventually.of_forall fun x => resolventWeight_nonneg (q - x)) hf' hg'
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  rw [resolventWeight_shift_integral] at h
  exact h

end MathPhys
