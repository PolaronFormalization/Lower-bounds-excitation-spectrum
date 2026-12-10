module

public import StrongCoupling.Analysis.Compactness.Approximation
public import StrongCoupling.Analysis.Sobolev.FirstOrder
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# L² restriction to cubes and bounded sets

Restriction transfers the finite-dimensional approximation and its error bound to the
enclosing cube. Monotonicity of the restricted norm then gives convergence on every
bounded subset.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

open StrongCoupling.Analysis.Sobolev

open MeasureTheory Set Filter
namespace StrongCoupling.Analysis.Compactness

/-- The outer region partitioned by the half-open cubical cells. -/
def outerCube (a b : ℝ) : Set ℝ³ :=
  {x | ∀ j : Fin 3, x j ∈ Ico a b}

/-- Standard restriction on canonical L² classes, without changing the carrier. -/
def cubeRestriction (a b : ℝ) : L²₃ →L[ℂ]
    Lp ℂ 2 ((volume : Measure ℝ³).restrict (outerCube a b)) :=
  LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 (outerCube a b)

lemma cubeRestriction_ae (a b : ℝ) (u : L²₃) :
    cubeRestriction a b u =ᵐ[(volume : Measure ℝ³).restrict
      (outerCube a b)] u :=
  LpToLpRestrictCLM_coeFn ℂ _ _

lemma cubeRestriction_norm_le (a b : ℝ) (u : L²₃) :
    ‖cubeRestriction a b u‖ ≤ ‖u‖ :=
  norm_Lp_toLp_restrict_le _ _

/-- Actual first-coordinate energy on the outer cube is bounded by the H¹ graph norm. -/
lemma outerCube_gradient_energy_le (a b : ℝ) (g : WeakSpace 1) :
    (∫ x in outerCube a b, ∑ j : Fin 3, ‖g.val (firstIndex j) x‖^2) ≤ ‖g‖^2 := by
  have hi (j : Fin 3) : Integrable (fun x => ‖g.val (firstIndex j) x‖^2)
      (volume : Measure ℝ³) := by
    have hm : MemLp (g.val (firstIndex j)) 2 volume := Lp.memLp _
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm
  have hsum := integrable_finsetSum Finset.univ (fun j _ => hi j)
  have hn := firstOrder_norm_sq g
  calc
    _ ≤ ∫ x : ℝ³, ∑ j : Fin 3, ‖g.val (firstIndex j) x‖^2 :=
      setIntegral_le_integral hsum (Eventually.of_forall (fun x =>
        Finset.sum_nonneg (fun j _ => sq_nonneg ‖g.val (firstIndex j) x‖)))
    _ = ∑ j : Fin 3, ‖g.val (firstIndex j)‖^2 := by
      rw [integral_finsetSum Finset.univ (fun j _ => hi j)]
      exact Finset.sum_congr rfl (fun j _ => (MathPhys.L2.norm_sq (𝕜 := ℂ) _).symm)
    _ = gradientNorm g ^ 2 := by
      unfold gradientNorm
      rw [Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg _))]
    _ ≤ ‖g‖^2 := by linarith [sq_nonneg ‖g.val (MultiIndex.zero 1)‖]

/-- The localized finite-rank approximation has squared error of order mesh². -/
theorem cubeRestriction_approximation_sq (g : WeakSpace 1)
    (a b : ℝ) (N : ℕ) (hab : a < b) (hN : 0 < N) :
    ‖cubeRestriction a b (g.val (MultiIndex.zero 1) -
      cellAverages a b N hab hN (g.val (MultiIndex.zero 1)))‖^2 ≤
      (3 / 2 : ℝ) * mesh a b N ^ 2 * ‖g‖^2 := by
  let u := g.val (MultiIndex.zero 1)
  let v := cellAverages a b N hab hN u
  have he : ‖cubeRestriction a b (u - v)‖^2 =
      ∫ x in outerCube a b, ‖u x - v x‖^2 := by
    rw [MathPhys.L2.norm_sq (𝕜 := ℂ)]
    apply integral_congr_ae
    have hs := ae_restrict_of_ae (s := outerCube a b) (Lp.coeFn_sub u v)
    filter_upwards [cubeRestriction_ae a b (u - v), hs] with x hr hx
    simp only [Pi.sub_apply] at hx
    rw [hr, hx]
  change ‖cubeRestriction a b (u - v)‖^2 ≤ _
  rw [he]
  exact (cellAverages_approximation_sq g a b N hab hN).trans
    (mul_le_mul_of_nonneg_left (outerCube_gradient_energy_le a b g)
      (mul_nonneg (by norm_num) (sq_nonneg _)))

/-- The image subspace under canonical restriction. -/
def restrictedAverageSpan (a b : ℝ) (N : ℕ) (hab : a < b) (hN : 0 < N) :
    Submodule ℂ (Lp ℂ 2 ((volume : Measure ℝ³).restrict (outerCube a b))) :=
  (averageSpan a b N hab hN).map (cubeRestriction a b).toLinearMap

theorem finiteDimensional_restrictedAverageSpan (a b : ℝ)
    (N : ℕ) (hab : a < b) (hN : 0 < N) :
    FiniteDimensional ℂ (restrictedAverageSpan a b N hab hN) := by
  let := finiteDimensional_averageSpan a b N hab hN
  exact inferInstanceAs (FiniteDimensional ℂ
    ((averageSpan a b N hab hN).map (cubeRestriction a b).toLinearMap))

theorem cubeRestriction_averages_mem_span (a b : ℝ)
    (N : ℕ) (hab : a < b) (hN : 0 < N) (u : L²₃) :
    cubeRestriction a b (cellAverages a b N hab hN u) ∈
      restrictedAverageSpan a b N hab hN := by
  exact ⟨cellAverages a b N hab hN u, cellAverages_mem_span a b N hab hN u, rfl⟩

end StrongCoupling.Analysis.Compactness

open MeasureTheory Set Filter
open scoped Topology
namespace StrongCoupling.Analysis.Compactness

theorem exists_outerCube_of_isBounded {s : Set ℝ³}
    (hs : Bornology.IsBounded s) :
    ∃ a b : ℝ, a < b ∧ s ⊆ outerCube a b := by
  obtain ⟨R, hR, hsR⟩ := hs.subset_ball_lt 0 0
  refine ⟨-R, R, by linarith, ?_⟩
  intro x hx j
  have hxR : ‖x‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hsR hx
  have hcoord : |x j| ≤ ‖x‖ := by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le x j)
  have hj : |x j| < R := hcoord.trans_lt hxR
  exact ⟨(abs_lt.mp hj).1.le, (abs_lt.mp hj).2⟩

theorem norm_restriction_mono (s t : Set ℝ³)
    (hst : s ⊆ t) (u : L²₃) :
    ‖LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 s u‖ ≤
      ‖LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 t u‖ := by
  rw [Lp.norm_def, Lp.norm_def,
    eLpNorm_congr_ae (LpToLpRestrictCLM_coeFn ℂ s u),
    eLpNorm_congr_ae (LpToLpRestrictCLM_coeFn ℂ t u)]
  exact ENNReal.toReal_mono ((Lp.memLp u).restrict t).eLpNorm_ne_top
    (eLpNorm_mono_measure u (Measure.restrict_mono hst le_rfl))

theorem tendsto_restriction_of_tendsto_cubeRestriction
    {u : ℕ → L²₃} {v : L²₃}
    (h : ∀ a b : ℝ, a < b → Tendsto
      (fun n => cubeRestriction a b (u n)) atTop (𝓝 (cubeRestriction a b v)))
    {s : Set ℝ³} (hs : Bornology.IsBounded s) :
    Tendsto (fun n => LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 s (u n))
      atTop (𝓝 (LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 s v)) := by
  obtain ⟨a, b, hab, hsub⟩ := exists_outerCube_of_isBounded hs
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hc := (tendsto_iff_norm_sub_tendsto_zero.mp (h a b hab))
  apply squeeze_zero (fun n => norm_nonneg _) _ hc
  intro n
  simpa only [← map_sub, cubeRestriction] using
    norm_restriction_mono s (outerCube a b) hsub (u n - v)

end StrongCoupling.Analysis.Compactness
