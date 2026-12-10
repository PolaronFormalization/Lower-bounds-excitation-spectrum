module

public import StrongCoupling.Analysis.Sobolev.TestEmbedding
public import StrongCoupling.Analysis.Sobolev.Core
public import StrongCoupling.Analysis.Sobolev.Limits
public import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# The L⁶ estimate on H¹(ℝ³)

Approximation in the graph norm gives a subsequence of tests converging almost
everywhere. Fatou’s lemma transfers the bound to the zeroth L² coordinate.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

open MeasureTheory Filter
open scoped Topology ENNReal
namespace StrongCoupling.Analysis.Sobolev

/-- The first derivative coordinate in the order-one graph. -/
def firstIndex (j : Fin 3) : MultiIndex 1 :=
  (MultiIndex.zero 1).increment j (by simp [MultiIndex.degree,
    MultiIndex.zero])

lemma testDerivative_firstIndex (j : Fin 3) (φ : Test) :
    testDerivative (firstIndex j) φ =
      Test.coordinateDerivative j φ := by
  unfold firstIndex
  rw [testDerivative_increment, testDerivative_zero]

/-- The Euclidean norm of the three weak first derivatives. -/
def gradientNorm (g : WeakSpace 1) : ℝ :=
  Real.sqrt (∑ j : Fin 3, ‖g.val (firstIndex j)‖ ^ 2)

lemma continuous_gradientNorm : Continuous gradientNorm := by
  unfold gradientNorm
  exact Real.continuous_sqrt.comp (continuous_finsetSum _ (fun j _ =>
    ((coordinate 1 (firstIndex j)).continuous.norm.pow 2)))


lemma ofTest_first_coordinate (φ : Test) (j : Fin 3) :
    (ofTest 1 φ).val (firstIndex j) =
      Test.toLp 2 (Test.coordinateDerivative j φ) := by
  change Test.toLp 2 (testDerivative (firstIndex j) φ) = _
  rw [testDerivative_firstIndex]

lemma ofTest_gradientNorm (φ : Test) :
    gradientNorm (ofTest 1 φ) =
      Real.sqrt (∑ j : Fin 3,
        ‖Test.toLp 2 (Test.coordinateDerivative j φ)‖ ^ 2) := by
  exact congrArg Real.sqrt (Finset.sum_congr rfl (fun j _ =>
    congrArg (fun u : L²₃ => ‖u‖ ^ 2)
      (ofTest_first_coordinate φ j)))

/-- Sobolev bound for the representative of the zeroth H¹ coordinate. -/
theorem eLpNorm_six_le (g : WeakSpace 1) :
    eLpNorm (g.val (MultiIndex.zero 1)) 6 volume ≤
      ENNReal.ofReal ((4 / Real.sqrt 3) * gradientNorm g) := by
  obtain ⟨_, _, f, _, _, _, ht⟩ := exists_test_approximation 1 g
  have ht0 : Tendsto (fun n => Test.toLp 2 (f n)) atTop
      (𝓝 (g.val (MultiIndex.zero 1))) := by
    have he := ((coordinate 1 (MultiIndex.zero 1)).continuous.tendsto g).comp ht
    change Tendsto (fun n => (ofTest 1 (f n)).val
      (MultiIndex.zero 1)) atTop (𝓝 (g.val (MultiIndex.zero 1))) at he
    simpa only [ofTest_zeroth] using he
  obtain ⟨σ, hσ, hae⟩ := exists_strictMono_tendsto_ae_representatives ht0
    (fun n => (Test.toLp_ae 2 (f n)).symm)
    (Filter.Eventually.of_forall (fun _ => rfl))
  have hfatou := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := (6 : ℝ≥0∞))
    (fun n => (f (σ n)).val.continuous.aestronglyMeasurable)
    (g.val (MultiIndex.zero 1))
    (Lp.aestronglyMeasurable _) hae
  have hb (n : ℕ) : eLpNorm ((f (σ n)).val) 6 volume ≤
      ENNReal.ofReal ((4 / Real.sqrt 3) *
        gradientNorm (ofTest 1 (f (σ n)))) := by
    have he : eLpNorm ((f (σ n)).val) 6 volume =
        ENNReal.ofReal ‖Test.toLp 6 (f (σ n))‖ := by
      rw [ofReal_norm, Lp.eNorm_def]
      exact eLpNorm_congr_ae (Test.toLp_ae 6 (f (σ n))).symm
    rw [he, ofTest_gradientNorm]
    exact ENNReal.ofReal_le_ofReal (test_six_estimate _)
  have hlim : Tendsto (fun n => ENNReal.ofReal ((4 / Real.sqrt 3) *
      gradientNorm (ofTest 1 (f (σ n))))) atTop
      (𝓝 (ENNReal.ofReal ((4 / Real.sqrt 3) * gradientNorm g))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul
        ((continuous_gradientNorm.tendsto g).comp (ht.comp hσ.tendsto_atTop)))
  exact hfatou.trans ((liminf_le_liminf (Eventually.of_forall hb)).trans_eq hlim.liminf_eq)

/-- Membership in L⁶ is proved for the L² representative, without a new carrier. -/
theorem memLp_six (g : WeakSpace 1) :
    MemLp (g.val (MultiIndex.zero 1)) 6 volume :=
  (eLpNorm_six_le g).trans_lt ENNReal.ofReal_lt_top

/-- The L⁶ class of the zeroth weak-graph coordinate. -/
def toLpSix (g : WeakSpace 1) :
    Lp ℂ 6 (volume : Measure ℝ³) :=
  (memLp_six g).toLp (g.val (MultiIndex.zero 1))

lemma toLpSix_ae (g : WeakSpace 1) :
    toLpSix g =ᵐ[volume] g.val (MultiIndex.zero 1) :=
  (memLp_six g).coeFn_toLp

/-- The same constant is retained after extension from compact tests to H¹. -/
theorem toLpSix_norm_le (g : WeakSpace 1) :
    ‖toLpSix g‖ ≤ (4 / Real.sqrt 3) * gradientNorm g := by
  rw [toLpSix, Lp.norm_toLp]
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNorm_six_le g)
  simpa only [ENNReal.toReal_ofReal (show 0 ≤ (4 / Real.sqrt 3) * gradientNorm g by
    unfold gradientNorm
    positivity)] using h

end StrongCoupling.Analysis.Sobolev
