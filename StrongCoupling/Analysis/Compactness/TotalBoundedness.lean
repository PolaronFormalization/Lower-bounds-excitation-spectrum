module

public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import StrongCoupling.Analysis.Compactness.Restriction
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Local total boundedness of the Sobolev ball

The image of a Sobolev ball under restriction to a cube admits arbitrarily accurate
approximations by bounded subsets of finite-dimensional spaces. A finite covering
argument gives total boundedness.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

open StrongCoupling.Analysis.Sobolev

open Set
namespace Metric

theorem totallyBounded_of_uniform_approximation {X : Type*} [PseudoMetricSpace X]
    (s : Set X)
    (h : ∀ ε > (0 : ℝ), ∃ t : Set X, TotallyBounded t ∧
      ∀ x ∈ s, ∃ y ∈ t, dist x y < ε) : TotallyBounded s := by
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨t, ht, happrox⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨centers, hfinite, hcover⟩ :=
    Metric.totallyBounded_iff.mp ht (ε / 2) (half_pos hε)
  refine ⟨centers, hfinite, ?_⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := happrox x hx
  obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hcover hy)
  obtain ⟨hzcenter, hyz⟩ := Set.mem_iUnion.mp hz
  apply Set.mem_iUnion.mpr
  refine ⟨z, Set.mem_iUnion.mpr ⟨hzcenter, ?_⟩⟩
  apply Metric.mem_ball.mpr
  calc
    dist x z ≤ dist x y + dist y z := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hxy (Metric.mem_ball.mp hyz)
    _ = ε := add_halves ε

end Metric

open MeasureTheory Set Metric
namespace StrongCoupling.Analysis.Compactness

/-- Local restriction of a bounded H¹ ball is totally bounded. -/
theorem totallyBounded_cubeRestriction_sobolevBall (a b B : ℝ)
    (hab : a < b) (hB : 0 ≤ B) :
    TotallyBounded ((fun g : WeakSpace 1 =>
      cubeRestriction a b (g.val (MultiIndex.zero 1))) ''
        Metric.closedBall (0 : WeakSpace 1) B) := by
  classical
  apply Metric.totallyBounded_of_uniform_approximation
  intro ε hε
  obtain ⟨N, hlarge⟩ := exists_nat_gt (2 * (b - a) * B / ε)
  have hNR : 0 < (N : ℝ) := lt_of_le_of_lt
    (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_pos.mpr hab).le) hB) hε.le) hlarge
  have hN : 0 < N := Nat.cast_pos.mp hNR
  have hmesh := mesh_pos a b N hab hN
  have hfine : 2 * mesh a b N * B < ε := by
    have hn := (div_lt_iff₀ hε).mp hlarge
    calc
      _ = (2 * (b - a) * B) / (N : ℝ) := by unfold mesh; ring
      _ < ε := (div_lt_iff₀ hNR).mpr (by nlinarith [hn])
  let S := restrictedAverageSpan a b N hab hN
  let : FiniteDimensional ℂ S := finiteDimensional_restrictedAverageSpan a b N hab hN
  let : ProperSpace S := FiniteDimensional.proper ℂ S
  let K := (fun z : S => (z : Lp ℂ 2
    ((volume : Measure ℝ³).restrict (outerCube a b)))) ''
      Metric.closedBall (0 : S) B
  have hK : IsCompact K := (isCompact_closedBall (0 : S) B).image continuous_subtype_val
  refine ⟨K, hK.totallyBounded, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  have hgn : ‖g‖ ≤ B := by simpa only [Metric.mem_closedBall, dist_zero_right] using hg
  let u := g.val (MultiIndex.zero 1)
  let v := cellAverages a b N hab hN u
  have hu : ‖u‖ ≤ ‖g‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have hn := firstOrder_norm_sq g
    change ‖g.val (MultiIndex.zero 1)‖^2 ≤ ‖g‖^2
    linarith [sq_nonneg (gradientNorm g)]
  have hv : ‖cubeRestriction a b v‖ ≤ B :=
    (cubeRestriction_norm_le a b v).trans
      ((cellAverages_norm_le a b N hab hN u).trans (hu.trans hgn))
  have hmem : cubeRestriction a b v ∈ S :=
    cubeRestriction_averages_mem_span a b N hab hN u
  refine ⟨cubeRestriction a b v, ?_, ?_⟩
  · refine ⟨⟨cubeRestriction a b v, hmem⟩, ?_, rfl⟩
    change dist (⟨cubeRestriction a b v, hmem⟩ : S) 0 ≤ B
    rw [dist_zero_right]
    change ‖cubeRestriction a b v‖ ≤ B
    exact hv
  · have herr : ‖cubeRestriction a b (u - v)‖ ≤
        2 * mesh a b N * ‖g‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg
        (mul_nonneg (by norm_num) hmesh.le) (norm_nonneg _))).mp
      have hs := cubeRestriction_approximation_sq g a b N hab hN
      change ‖cubeRestriction a b (u - v)‖^2 ≤ _ at hs
      nlinarith [sq_nonneg (mesh a b N * ‖g‖)]
    rw [dist_eq_norm, ← map_sub]
    exact (herr.trans (mul_le_mul_of_nonneg_left hgn
      (mul_nonneg (by norm_num) hmesh.le))).trans_lt hfine

end StrongCoupling.Analysis.Compactness
