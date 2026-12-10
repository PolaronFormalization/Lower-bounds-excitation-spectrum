module

public import StrongCoupling.Analysis.Sobolev.Cutoff
public import StrongCoupling.Analysis.Sobolev.Mollification
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Density of compact tests in Hᵐ(ℝ³)

First cut off the function, then choose a mollification radius at each step. The
resulting sequence converges in the full graph norm.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

open MeasureTheory Filter Set
open scoped Topology
namespace StrongCoupling.Analysis.Sobolev

/-- The chosen compact representative at the fixed radius `n + 1`. -/
def coreCutoff (m n : ℕ) (g : WeakSpace m) :
    ℝ³ → ℂ :=
  cutoffRepresentative ((n : ℝ) + 1) (g.val (MultiIndex.zero m))

lemma coreCutoff_integrable (m n : ℕ) (g : WeakSpace m) :
    Integrable (coreCutoff m n g) volume :=
  cutoffRepresentative_integrable 2 (by norm_num) (by positivity) _

lemma coreCutoff_hasCompactSupport (m n : ℕ) (g : WeakSpace m) :
    HasCompactSupport (coreCutoff m n g) :=
  cutoffRepresentative_hasCompactSupport (show 0 < (n : ℝ) + 1 by positivity) _

lemma coreCutoff_ae (m n : ℕ) (g : WeakSpace m) :
    (cutoff m ((n : ℝ) + 1) (by positivity) g).val (MultiIndex.zero m)
      =ᵐ[volume] coreCutoff m n g := by
  rw [cutoff_zeroth]
  exact cutoffLp_ae 2 ((n : ℝ) + 1) _

/-- The compact test used at radius `n + 1` and positive mollifier scale `ε`. -/
def coreTest (m n : ℕ) (ε : ℝ) (hε : 0 < ε) (g : WeakSpace m) :
    Test :=
  compactMollification ε hε (coreCutoff m n g)
    (coreCutoff_integrable m n g)
    (coreCutoff_hasCompactSupport m n g)

@[simp] lemma coreTest_apply (m n : ℕ) (ε : ℝ) (hε : 0 < ε)
    (g : WeakSpace m) (x : ℝ³) :
    (coreTest m n ε hε g).val x =
      smoothConvolution (spatialMollifier ε)
        (cutoffRepresentative ((n : ℝ) + 1) (g.val (MultiIndex.zero m))) x := rfl

lemma coreTest_support (m n : ℕ) (ε : ℝ) (hε : 0 < ε)
    (g : WeakSpace m) :
    tsupport (coreTest m n ε hε g).val ⊆
      Metric.closedBall 0 (2 * ((n : ℝ) + 1) + ε) := by
  change tsupport (smoothConvolution (spatialMollifier ε)
    (coreCutoff m n g)) ⊆ _
  simpa only [add_comm] using compactMollification_support_closedBall ε hε
    (coreCutoff m n g)
    (coreCutoff_hasCompactSupport m n g)
    (2 * ((n : ℝ) + 1))
    (cutoffRepresentative_support (show 0 < (n : ℝ) + 1 by positivity) _)

/-- Choose the mollifier radius and the graph error relative to the cutoff below
`1 / (n + 1)`. The resulting compact tests converge in the full graph norm. -/
theorem exists_test_approximation (m : ℕ) (g : WeakSpace m) :
    ∃ ε : ℕ → ℝ, ∃ hε : ∀ n, 0 < ε n, ∃ f : ℕ → Test,
      (∀ n, f n = coreTest m n (ε n) (hε n) g) ∧
      (∀ n, ε n < 1 / ((n : ℝ) + 1)) ∧
      (∀ n, ‖ofTest m (f n) -
        cutoff m ((n : ℝ) + 1) (by positivity) g‖ < 1 / ((n : ℝ) + 1)) ∧
      Tendsto (fun n => ofTest m (f n)) atTop (𝓝 g) := by
  classical
  have hex (n : ℕ) : ∃ ε : ℝ, ∃ hε : 0 < ε,
      ε < 1 / ((n : ℝ) + 1) ∧
      ‖ofTest m (coreTest m n ε hε g) -
        cutoff m ((n : ℝ) + 1) (by positivity) g‖ ≤ (1 / ((n : ℝ) + 1)) / 2 := by
    have hr : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact exists_compactMollification_sobolev_approximation m
      (cutoff m ((n : ℝ) + 1) (by positivity) g)
      (coreCutoff m n g)
      (coreCutoff_integrable m n g)
      (coreCutoff_hasCompactSupport m n g)
      (coreCutoff_ae m n g)
      ((1 / ((n : ℝ) + 1)) / 2) (1 / ((n : ℝ) + 1)) (half_pos hr) hr
  choose ε hε hscale herror using hex
  let f (n : ℕ) := coreTest m n (ε n) (hε n) g
  have herr (n : ℕ) : ‖ofTest m (f n) -
      cutoff m ((n : ℝ) + 1) (by positivity) g‖ < 1 / ((n : ℝ) + 1) :=
    (herror n).trans_lt (half_lt_self (by positivity))
  refine ⟨ε, hε, f, fun _ => rfl, hscale, herr, ?_⟩
  have hb (n : ℕ) : ‖ofTest m (f n) - g‖ ≤
      1 / ((n : ℝ) + 1) + ‖cutoff m ((n : ℝ) + 1) (by positivity) g - g‖ := by
    let G := cutoff m ((n : ℝ) + 1) (by positivity) g
    calc
      ‖ofTest m (f n) - g‖ =
          ‖(ofTest m (f n) - G) + (G - g)‖ := by congr 1; abel
      _ ≤ ‖ofTest m (f n) - G‖ + ‖G - g‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (herr n).le le_rfl
  have hbound : Tendsto (fun n : ℕ =>
      1 / ((n : ℝ) + 1) + ‖cutoff m ((n : ℝ) + 1) (by positivity) g - g‖)
      atTop (𝓝 0) := by
    simpa only [zero_add] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add (norm_cutoff_sub_tendsto m g)
  have hnorm := squeeze_zero (fun n => norm_nonneg (ofTest m (f n) - g)) hb hbound
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [dist_eq_norm] using hnorm

/-- The inclusion of canonical compact tests has dense range in the complex Sobolev graph. -/
theorem denseRange_ofTest (m : ℕ) : DenseRange (ofTest m) := by
  intro g
  obtain ⟨_, _, f, _, _, _, ht⟩ := exists_test_approximation m g
  exact mem_closure_of_tendsto ht (Eventually.of_forall (fun n => Set.mem_range_self (f n)))

end StrongCoupling.Analysis.Sobolev
