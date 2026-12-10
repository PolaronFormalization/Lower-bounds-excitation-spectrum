module

public import MathPhys.Analysis.Measure.Multiplier
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Classical.Functional.FieldEnergy
public import StrongCoupling.Classical.Stability.Contraction
public import StrongCoupling.Classical.Stability.Orbit

/-!
# Lipschitz selection of phase and center
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz StrongCoupling.Pekar

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open scoped InnerProductSpace
namespace StrongCoupling.Pekar

private lemma chart_real_inner_eq_re (u v : L²₃) :
    ⟪u, v⟫_ℝ = (⟪u, v⟫_ℂ).re := by
  have hr := norm_add_sq_real u v
  have hc := norm_add_sq (𝕜 := ℂ) u v
  change ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * (⟪u, v⟫_ℂ).re + ‖v‖ ^ 2 at hc
  linarith

lemma modulation_residual_pairing (u : L²₃)
    (p : ℝ × ℝ³) (i : Option (Fin 3)) :
    ⟪u - orbitActionL2 p (centeredMinimizer.val (MultiIndex.zero 1)),
      orbitActionL2 p ((orbitGenerator i).val (MultiIndex.zero 1))⟫_ℝ =
      modulationComponent u i p := by
  rw [chart_real_inner_eq_re, inner_sub_left, Complex.sub_re]
  have ho := modulation_orbit_reference_orthogonality p i
  change (⟪orbitActionL2 p (centeredMinimizer.val (MultiIndex.zero 1)),
    orbitActionL2 p ((orbitGenerator i).val (MultiIndex.zero 1))⟫_ℂ).re = 0 at ho
  rw [ho, sub_zero]
  rfl

theorem modulation_zero_iff_orthogonality (u : L²₃)
    (x : EuclideanSpace ℝ (Fin 4)) :
    modulationEuclideanMap u x = 0 ↔
      ∀ i : Option (Fin 3),
        ⟪u - orbitActionL2 (modulationParameterCLM x)
            (centeredMinimizer.val (MultiIndex.zero 1)),
          orbitActionL2 (modulationParameterCLM x)
            ((orbitGenerator i).val (MultiIndex.zero 1))⟫_ℝ = 0 := by
  constructor
  · intro h i
    rw [modulation_residual_pairing]
    cases i with
    | none =>
      have he := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
      change modulationComponent u none (modulationParameterCLM x) = 0 at he
      exact he
    | some j =>
      have he := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v j.succ) h
      change modulationComponent u (some j) (modulationParameterCLM x) = 0 at he
      exact he
  · intro h
    apply WithLp.ofLp_injective 2
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · change modulationComponent u none (modulationParameterCLM x) = 0
      rw [← modulation_residual_pairing]
      exact h none
    · change modulationComponent u (some j) (modulationParameterCLM x) = 0
      rw [← modulation_residual_pairing]
      exact h (some j)

def modulationChartConstant : ℝ :=
  1 + 2 * modulationInputBound * orbitLipschitzBound / orbitGramLowerBound

private lemma chart_zeroth_norm_le (u v : WeakSpace 1) :
    ‖u.val (MultiIndex.zero 1) - v.val (MultiIndex.zero 1)‖ ≤ ‖u - v‖ := by
  change ‖(u - v).val (MultiIndex.zero 1)‖ ≤ ‖u - v‖
  have h := firstOrder_norm_sq (u - v)
  nlinarith [norm_nonneg (u - v), norm_nonneg ((u - v).val (MultiIndex.zero 1)),
    sq_nonneg (gradientNorm (u - v))]

/-- The exact C_ch estimate on the H¹ chart. -/
theorem modulation_chart_error_bound (u : WeakSpace 1)
    (hu : ‖u.val (MultiIndex.zero 1) - centeredMinimizer.val
      (MultiIndex.zero 1)‖ ≤ modulationInputRadius)
    (x : EuclideanSpace ℝ (Fin 4)) (hx : ‖x‖ ≤ modulationRadius)
    (hF : modulationEuclideanMap (u.val (MultiIndex.zero 1)) x = 0) :
    ‖orbitAction (-modulationParameterCLM x) u - centeredMinimizer‖ ≤
      modulationChartConstant * ‖u - centeredMinimizer‖ := by
  have he : ‖orbitAction (-modulationParameterCLM x) u - centeredMinimizer‖ =
      ‖u - orbitAction (modulationParameterCLM x) centeredMinimizer‖ := by
    calc
      _ = ‖orbitAction (-modulationParameterCLM x)
          (u - orbitAction (modulationParameterCLM x) centeredMinimizer)‖ := by
        rw [orbitAction_sub, orbitAction_neg_left]
      _ = _ := orbitAction_norm _ _
  rw [he]
  have hp := modulation_zero_parameter_bound (u.val (MultiIndex.zero 1)) hu x hx hF
  have hc : 0 ≤ 2 * modulationInputBound / orbitGramLowerBound :=
    div_nonneg (mul_nonneg (by norm_num) modulationInputBound_nonneg) orbitGramLowerBound_pos.le
  have hpH : ‖x‖ ≤ (2 * modulationInputBound / orbitGramLowerBound) * ‖u - centeredMinimizer‖ :=
    hp.trans (mul_le_mul_of_nonneg_left (chart_zeroth_norm_le u centeredMinimizer) hc)
  have hV := orbit_reference_lipschitz (modulationParameterCLM x) (0, 0)
  simp only [orbitAction_zero, sub_zero] at hV
  rw [modulationParameterCLM_euclidean_norm] at hV
  calc
    _ ≤ ‖u - centeredMinimizer‖ +
        ‖centeredMinimizer - orbitAction (modulationParameterCLM x) centeredMinimizer‖ := by
      simpa only [dist_eq_norm] using dist_triangle u centeredMinimizer
        (orbitAction (modulationParameterCLM x) centeredMinimizer)
    _ ≤ ‖u - centeredMinimizer‖ + orbitLipschitzBound * ‖x‖ := by
      have hv' : ‖centeredMinimizer -
          orbitAction (modulationParameterCLM x) centeredMinimizer‖ ≤
          orbitLipschitzBound * ‖x‖ := by
        rw [norm_sub_rev]
        exact hV
      exact add_le_add_right hv' _
    _ ≤ ‖u - centeredMinimizer‖ + orbitLipschitzBound *
        ((2 * modulationInputBound / orbitGramLowerBound) * ‖u - centeredMinimizer‖) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hpH orbitLipschitzBound_nonneg) _
    _ = _ := by unfold modulationChartConstant; ring

end StrongCoupling.Pekar

end

section

open Filter
open scoped Topology NNReal
namespace StrongCoupling.Pekar

local instance instSelectionMeasurableSpace : MeasurableSpace L²₃ := borel _
local instance instSelectionBorelSpace : BorelSpace L²₃ := ⟨rfl⟩

def modulationInputBall : Set L²₃ :=
  Metric.closedBall (centeredMinimizer.val (MultiIndex.zero 1)) modulationInputRadius

lemma modulationInputBall_bound (u : ↥modulationInputBall) :
    ‖u.val - centeredMinimizer.val (MultiIndex.zero 1)‖ ≤ modulationInputRadius := by
  simpa only [modulationInputBall, Metric.mem_closedBall, dist_eq_norm] using u.property

def modulationSelectedParameter (u : ↥modulationInputBall) : EuclideanSpace ℝ (Fin 4) :=
  Classical.choose (exists_modulation_iteration_limit u.val (modulationInputBall_bound u))

lemma modulationSelectedParameter_norm (u : ↥modulationInputBall) :
    ‖modulationSelectedParameter u‖ ≤ modulationRadius :=
  (Classical.choose_spec (exists_modulation_iteration_limit u.val
    (modulationInputBall_bound u))).1

lemma modulationSelectedParameter_zero (u : ↥modulationInputBall) :
    modulationEuclideanMap u.val (modulationSelectedParameter u) = 0 :=
  (Classical.choose_spec (exists_modulation_iteration_limit u.val
    (modulationInputBall_bound u))).2.1

theorem modulationSelectedParameter_tendsto (u : ↥modulationInputBall) :
    Tendsto (modulationIterate u.val) atTop (𝓝 (modulationSelectedParameter u)) :=
  (Classical.choose_spec (exists_modulation_iteration_limit u.val
    (modulationInputBall_bound u))).2.2.1

theorem modulationSelectedParameter_unique (u : ↥modulationInputBall)
    (y : EuclideanSpace ℝ (Fin 4)) (hy : ‖y‖ ≤ modulationRadius)
    (hF : modulationEuclideanMap u.val y = 0) : y = modulationSelectedParameter u :=
  (Classical.choose_spec (exists_modulation_iteration_limit u.val
    (modulationInputBall_bound u))).2.2.2 y hy hF

theorem modulationSelectedParameter_bound (u : ↥modulationInputBall) :
    ‖modulationSelectedParameter u‖ ≤ (2 * modulationInputBound / orbitGramLowerBound) *
      ‖u.val - centeredMinimizer.val (MultiIndex.zero 1)‖ :=
  modulation_zero_parameter_bound u.val (modulationInputBall_bound u)
    (modulationSelectedParameter u) (modulationSelectedParameter_norm u)
    (modulationSelectedParameter_zero u)

def modulationParameterLipschitzConstant : ℝ≥0 :=
  ⟨2 * modulationInputBound / orbitGramLowerBound,
    div_nonneg (mul_nonneg (by norm_num) modulationInputBound_nonneg) orbitGramLowerBound_pos.le⟩

theorem modulationSelectedParameter_lipschitz :
    LipschitzWith modulationParameterLipschitzConstant modulationSelectedParameter := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  change dist (modulationSelectedParameter u) (modulationSelectedParameter v) ≤
    (2 * modulationInputBound / orbitGramLowerBound) * dist u.val v.val
  rw [dist_eq_norm, dist_eq_norm]
  exact modulation_zero_lipschitz u.val v.val
    (modulationInputBall_bound u) (modulationInputBall_bound v)
    (modulationSelectedParameter u) (modulationSelectedParameter v)
    (modulationSelectedParameter_norm u) (modulationSelectedParameter_norm v)
    (modulationSelectedParameter_zero u) (modulationSelectedParameter_zero v)

theorem continuous_modulationSelectedParameter : Continuous modulationSelectedParameter :=
  modulationSelectedParameter_lipschitz.continuous

theorem measurable_modulationSelectedParameter : Measurable modulationSelectedParameter :=
  continuous_modulationSelectedParameter.measurable

theorem continuous_modulationSelectedPhaseTranslation :
    Continuous (fun u : ↥modulationInputBall =>
      modulationParameterCLM (modulationSelectedParameter u)) :=
  modulationParameterCLM.continuous.comp continuous_modulationSelectedParameter

theorem measurable_modulationSelectedPhaseTranslation :
    Measurable (fun u : ↥modulationInputBall =>
      modulationParameterCLM (modulationSelectedParameter u)) :=
  continuous_modulationSelectedPhaseTranslation.measurable

end StrongCoupling.Pekar

end
