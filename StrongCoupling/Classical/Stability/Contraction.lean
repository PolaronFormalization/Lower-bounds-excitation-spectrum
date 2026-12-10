module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting
public import StrongCoupling.Analysis.Riesz.Coulomb
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Motions
public import StrongCoupling.Classical.Functional.FieldEnergy
public import StrongCoupling.Classical.Stability.Radii

/-!
# Solving the modulation equations by iteration
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2
open StrongCoupling.Analysis.Sobolev StrongCoupling.Analysis.Riesz StrongCoupling.Pekar

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open Set
open scoped NNReal Matrix
namespace StrongCoupling.Pekar

lemma modulationGramInverse_left (h : EuclideanSpace ℝ (Fin 4)) :
    orbitGramInverseCLM (modulationGramCLM h) = h := by
  change WithLp.toLp 2 (orbitGramMatrix⁻¹ *ᵥ orbitGramMatrix *ᵥ h.ofLp) = h
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp orbitGramMatrix_isUnit), Matrix.one_mulVec]

def modulationContractionStep (u : L²₃)
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  x + orbitGramInverseCLM (modulationEuclideanMap u x)

def modulationContractionDerivative (u : L²₃)
    (x : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  ContinuousLinearMap.id ℝ _ + orbitGramInverseCLM.comp (modulationEuclideanDerivative u x)

theorem modulationContractionStep_hasFDerivAt (u : L²₃)
    (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (modulationContractionStep u) (modulationContractionDerivative u x) x := by
  have h := (hasFDerivAt_id x).add (orbitGramInverseCLM.hasFDerivAt.comp x
    (modulationEuclideanMap_hasFDerivAt u x))
  exact h

lemma modulationContractionDerivative_apply (u : L²₃)
    (x h : EuclideanSpace ℝ (Fin 4)) :
    modulationContractionDerivative u x h = orbitGramInverseCLM
      ((modulationEuclideanDerivative u x + modulationGramCLM) h) := by
  change h + orbitGramInverseCLM (modulationEuclideanDerivative u x h) =
    orbitGramInverseCLM (modulationEuclideanDerivative u x h + modulationGramCLM h)
  rw [map_add, modulationGramInverse_left]
  abel

theorem modulationContractionDerivative_bound (u : L²₃)
    (hu : ‖u - centeredMinimizer.val (MultiIndex.zero 1)‖ ≤ modulationInputRadius)
    (x : EuclideanSpace ℝ (Fin 4)) (hx : ‖x‖ ≤ modulationRadius) :
    ‖modulationContractionDerivative u x‖ ≤ (1 / 2 : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound (modulationContractionDerivative u x)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) ?_
  intro h
  rw [modulationContractionDerivative_apply]
  have hd : ‖(modulationEuclideanDerivative u x + modulationGramCLM) h‖ ≤
      (orbitGramLowerBound / 2) * ‖h‖ :=
    ((modulationEuclideanDerivative u x + modulationGramCLM).le_opNorm h).trans
      (mul_le_mul_of_nonneg_right (modulation_derivative_deviation_bound u hu x hx) (norm_nonneg _))
  calc
    _ ≤ ‖orbitGramInverseCLM‖ *
        ‖(modulationEuclideanDerivative u x + modulationGramCLM) h‖ :=
      orbitGramInverseCLM.le_opNorm _
    _ = orbitGramLowerBound⁻¹ *
        ‖(modulationEuclideanDerivative u x + modulationGramCLM) h‖ := by
      rw [orbitGramInverseCLM_norm]
    _ ≤ orbitGramLowerBound⁻¹ * ((orbitGramLowerBound / 2) * ‖h‖) :=
      mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr orbitGramLowerBound_pos.le)
    _ = _ := by field_simp [orbitGramLowerBound_pos.ne']

theorem modulationContractionStep_lipschitzOn (u : L²₃)
    (hu : ‖u - centeredMinimizer.val (MultiIndex.zero 1)‖ ≤ modulationInputRadius) :
    LipschitzOnWith (1 / 2 : ℝ≥0) (modulationContractionStep u)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) modulationRadius) := by
  refine Convex.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
    (fun x _ => (modulationContractionStep_hasFDerivAt u x).hasFDerivWithinAt)
    (fun x hx => ?_) (convex_closedBall _ _)
  have hn : ‖x‖ ≤ modulationRadius := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  apply NNReal.coe_le_coe.mp
  change ‖modulationContractionDerivative u x‖ ≤ (1 / 2 : ℝ)
  exact modulationContractionDerivative_bound u hu x hn

lemma modulationContractionStep_zero (u : L²₃) :
    modulationContractionStep u 0 = modulationFirstStep u := by
  change (0 : EuclideanSpace ℝ (Fin 4)) + orbitGramInverseCLM
    (modulationMap u (0, 0)) = _
  rw [zero_add]
  rfl

theorem modulationContractionStep_mapsTo (u : L²₃)
    (hu : ‖u - centeredMinimizer.val (MultiIndex.zero 1)‖ ≤ modulationInputRadius) :
    MapsTo (modulationContractionStep u)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) modulationRadius)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) modulationRadius) := by
  intro x hx
  have hzero : (0 : EuclideanSpace ℝ (Fin 4)) ∈ Metric.closedBall 0 modulationRadius := by
    simpa only [Metric.mem_closedBall, dist_self] using modulationRadius_pos.le
  have hl : ‖modulationContractionStep u x - modulationContractionStep u 0‖ ≤
      (1 / 2 : ℝ) * ‖x - 0‖ := (lipschitzOnWith_iff_norm_sub_le.mp
    (modulationContractionStep_lipschitzOn u hu)) hx hzero
  have hs := modulation_first_step_bound u hu
  rw [← modulationContractionStep_zero] at hs
  have ht := dist_triangle (modulationContractionStep u x)
    (modulationContractionStep u 0) 0
  simp only [dist_eq_norm, sub_zero] at ht
  have hn : ‖x‖ ≤ modulationRadius := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  simp only [sub_zero] at hl
  rw [Metric.mem_closedBall, dist_zero_right]
  linarith

end StrongCoupling.Pekar

end

section

open Set Filter Function
open scoped Topology NNReal Matrix
namespace StrongCoupling.Pekar

lemma modulationGramInverse_right (h : EuclideanSpace ℝ (Fin 4)) :
    modulationGramCLM (orbitGramInverseCLM h) = h := by
  change WithLp.toLp 2 (orbitGramMatrix *ᵥ orbitGramMatrix⁻¹ *ᵥ h.ofLp) = h
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det _).mp orbitGramMatrix_isUnit), Matrix.one_mulVec]

theorem modulationContractionStep_fixed_iff (u : L²₃)
    (x : EuclideanSpace ℝ (Fin 4)) :
    modulationContractionStep u x = x ↔ modulationEuclideanMap u x = 0 := by
  constructor
  · intro hx
    change x + orbitGramInverseCLM (modulationEuclideanMap u x) = x at hx
    have hi : orbitGramInverseCLM (modulationEuclideanMap u x) = 0 := by
      apply add_left_cancel (a := x)
      simpa only [add_zero] using hx
    have h := congrArg modulationGramCLM hi
    rw [modulationGramInverse_right, map_zero] at h
    exact h
  · intro hx
    change x + orbitGramInverseCLM (modulationEuclideanMap u x) = x
    rw [hx, map_zero, add_zero]

def modulationIterate (u : L²₃) (n : ℕ) : EuclideanSpace ℝ (Fin 4) :=
  (modulationContractionStep u)^[n] 0

@[simp] lemma modulationIterate_zero (u : L²₃) : modulationIterate u 0 = 0 := rfl

lemma modulationIterate_succ (u : L²₃) (n : ℕ) :
    modulationIterate u (n + 1) = modulationIterate u n +
      orbitGramInverseCLM (modulationEuclideanMap u (modulationIterate u n)) := by
  unfold modulationIterate
  rw [Function.iterate_succ_apply']
  rfl

theorem modulationIterate_mem_ball (u : L²₃)
    (hu : ‖u - centeredMinimizer.val (MultiIndex.zero 1)‖ ≤ modulationInputRadius)
    (n : ℕ) : modulationIterate u n ∈ Metric.closedBall 0 modulationRadius := by
  induction n with
  | zero => simpa only [modulationIterate_zero, Metric.mem_closedBall, dist_self]
      using modulationRadius_pos.le
  | succ n hn =>
    rw [modulationIterate_succ]
    change modulationContractionStep u (modulationIterate u n) ∈
      Metric.closedBall 0 modulationRadius
    exact modulationContractionStep_mapsTo u hu hn

/-- The iteration converges to the unique zero of the modulation map in the ball. -/
theorem exists_modulation_iteration_limit (u : L²₃)
    (hu : ‖u - centeredMinimizer.val (MultiIndex.zero 1)‖ ≤ modulationInputRadius) :
    ∃ y : EuclideanSpace ℝ (Fin 4), ‖y‖ ≤ modulationRadius ∧
      modulationEuclideanMap u y = 0 ∧
      Tendsto (modulationIterate u) atTop (𝓝 y) ∧
      ∀ z : EuclideanSpace ℝ (Fin 4), ‖z‖ ≤ modulationRadius →
        modulationEuclideanMap u z = 0 → z = y := by
  let s : Set (EuclideanSpace ℝ (Fin 4)) := Metric.closedBall 0 modulationRadius
  have hs : IsComplete s := Metric.isClosed_closedBall.isComplete
  have hmap : MapsTo (modulationContractionStep u) s s :=
    modulationContractionStep_mapsTo u hu
  have hc : ContractingWith (1 / 2 : ℝ≥0)
      (hmap.restrict (modulationContractionStep u) s s) := by
    refine ⟨by norm_num, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro x z
    change dist (modulationContractionStep u x.val) (modulationContractionStep u z.val) ≤
      ((1 / 2 : ℝ≥0) : ℝ) * dist x.val z.val
    have h : ‖modulationContractionStep u x.val - modulationContractionStep u z.val‖ ≤
        (1 / 2 : ℝ) * ‖x.val - z.val‖ := (lipschitzOnWith_iff_norm_sub_le.mp
      (modulationContractionStep_lipschitzOn u hu)) x.property z.property
    simpa [dist_eq_norm, NNReal.coe_div] using h
  have hzero : (0 : EuclideanSpace ℝ (Fin 4)) ∈ s := by
    simpa only [s, Metric.mem_closedBall, dist_self] using modulationRadius_pos.le
  obtain ⟨y, hy, hfix, ht, _⟩ := ContractingWith.exists_fixedPoint'
    hs hmap hc hzero (edist_ne_top _ _)
  change modulationContractionStep u y = y at hfix
  have hyn : ‖y‖ ≤ modulationRadius := by
    simpa only [s, Metric.mem_closedBall, dist_zero_right] using hy
  refine ⟨y, hyn, (modulationContractionStep_fixed_iff u y).mp hfix, ht, ?_⟩
  intro z hz hF
  have hzn : z ∈ Metric.closedBall 0 modulationRadius := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  have hdist : ‖modulationContractionStep u z - modulationContractionStep u y‖ ≤
      (1 / 2 : ℝ) * ‖z - y‖ := (lipschitzOnWith_iff_norm_sub_le.mp
    (modulationContractionStep_lipschitzOn u hu)) hzn hy
  rw [(modulationContractionStep_fixed_iff u z).mpr hF, hfix] at hdist
  have hn : ‖z - y‖ = 0 := by
    have hnonneg := norm_nonneg (z - y)
    norm_num at hdist
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

end StrongCoupling.Pekar

end

section

open Set
namespace StrongCoupling.Pekar

lemma modulationContractionStep_input_bound (u v : L²₃)
    (x : EuclideanSpace ℝ (Fin 4)) :
    ‖modulationContractionStep u x - modulationContractionStep v x‖ ≤
      (modulationInputBound / orbitGramLowerBound) * ‖u - v‖ := by
  have he : modulationContractionStep u x - modulationContractionStep v x =
      orbitGramInverseCLM (modulationEuclideanMap u x - modulationEuclideanMap v x) := by
    rw [map_sub]
    unfold modulationContractionStep
    abel
  rw [he]
  calc
    _ ≤ ‖orbitGramInverseCLM‖ *
        ‖modulationEuclideanMap u x - modulationEuclideanMap v x‖ :=
      orbitGramInverseCLM.le_opNorm _
    _ = orbitGramLowerBound⁻¹ *
        ‖modulationEuclideanMap u x - modulationEuclideanMap v x‖ := by
      rw [orbitGramInverseCLM_norm]
    _ ≤ orbitGramLowerBound⁻¹ * (modulationInputBound * ‖u - v‖) :=
      mul_le_mul_of_nonneg_left
        (modulationMap_input_bound u v (modulationParameterCLM x))
        (inv_nonneg.mpr orbitGramLowerBound_pos.le)
    _ = _ := by rw [div_eq_mul_inv]; ring

theorem modulation_zero_lipschitz (u v : L²₃)
    (hu : ‖u - centeredMinimizer.val (MultiIndex.zero 1)‖ ≤ modulationInputRadius)
    (_hv : ‖v - centeredMinimizer.val (MultiIndex.zero 1)‖ ≤ modulationInputRadius)
    (y z : EuclideanSpace ℝ (Fin 4)) (hy : ‖y‖ ≤ modulationRadius)
    (hz : ‖z‖ ≤ modulationRadius)
    (hFy : modulationEuclideanMap u y = 0)
    (hFz : modulationEuclideanMap v z = 0) :
    ‖y - z‖ ≤ (2 * modulationInputBound / orbitGramLowerBound) * ‖u - v‖ := by
  have hfixy := (modulationContractionStep_fixed_iff u y).mpr hFy
  have hfixz := (modulationContractionStep_fixed_iff v z).mpr hFz
  have hym : y ∈ Metric.closedBall 0 modulationRadius := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hy
  have hzm : z ∈ Metric.closedBall 0 modulationRadius := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  have hl : ‖modulationContractionStep u y - modulationContractionStep u z‖ ≤
      (1 / 2 : ℝ) * ‖y - z‖ := (lipschitzOnWith_iff_norm_sub_le.mp
    (modulationContractionStep_lipschitzOn u hu)) hym hzm
  have hb := modulationContractionStep_input_bound u v z
  have ht := dist_triangle (modulationContractionStep u y)
    (modulationContractionStep u z) (modulationContractionStep v z)
  simp only [dist_eq_norm] at ht
  rw [hfixy, hfixz] at ht
  rw [hfixy] at hl
  rw [hfixz] at hb
  norm_num at hl
  have hcore : ‖y - z‖ ≤
      2 * ((modulationInputBound / orbitGramLowerBound) * ‖u - v‖) := by
    linarith only [ht, hl, hb]
  calc
    _ ≤ _ := hcore
    _ = _ := by ring

theorem modulation_zero_parameter_bound (u : L²₃)
    (hu : ‖u - centeredMinimizer.val (MultiIndex.zero 1)‖ ≤ modulationInputRadius)
    (y : EuclideanSpace ℝ (Fin 4)) (hy : ‖y‖ ≤ modulationRadius)
    (hFy : modulationEuclideanMap u y = 0) :
    ‖y‖ ≤ (2 * modulationInputBound / orbitGramLowerBound) *
      ‖u - centeredMinimizer.val (MultiIndex.zero 1)‖ := by
  have hψ : ‖centeredMinimizer.val (MultiIndex.zero 1) -
      centeredMinimizer.val (MultiIndex.zero 1)‖ ≤ modulationInputRadius := by
    simpa only [sub_self, norm_zero] using modulationInputRadius_pos.le
  have hz : ‖(0 : EuclideanSpace ℝ (Fin 4))‖ ≤ modulationRadius := by
    simpa only [norm_zero] using modulationRadius_pos.le
  have hFψ : modulationEuclideanMap
      (centeredMinimizer.val (MultiIndex.zero 1)) 0 = 0 := by
    change modulationMap (centeredMinimizer.val (MultiIndex.zero 1)) (0, 0) = 0
    exact modulationMap_reference_zero
  simpa only [sub_zero] using modulation_zero_lipschitz u
    (centeredMinimizer.val (MultiIndex.zero 1)) hu hψ y 0 hy hz hFy hFψ

end StrongCoupling.Pekar

end
