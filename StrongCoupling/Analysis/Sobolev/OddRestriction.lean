module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import StrongCoupling.Analysis.Sobolev.BoundaryError
public import StrongCoupling.Analysis.Sobolev.FirstOrder
public import StrongCoupling.Analysis.Sobolev.Mollification
public import StrongCoupling.Analysis.Sobolev.OddCore
public import StrongCoupling.Analysis.Sobolev.RealIsometries
public import StrongCoupling.Analysis.Sobolev.Reflection
public import StrongCoupling.Analysis.Sobolev.WeakGraph

/-!
# Restriction of odd Sobolev functions to a half-space

An odd H¹ function restricted to one half-space and extended by zero belongs to
H¹. Compact tests inside the half-space give the zero boundary condition.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Set
namespace StrongCoupling.Analysis.Sobolev

/-- The open half-space through the origin, with its restricted measure. -/
abbrev positiveNormalHalfSpace (n : ℝ³) : Set ℝ³ :=
  affinePositiveHalfSpace n 0

abbrev HalfSpaceSobolevAmbient (n : ℝ³) :=
  PiLp 2 (fun _ : MultiIndex 1 =>
    Lp ℂ 2 ((volume : Measure ℝ³).restrict (positiveNormalHalfSpace n)))

/-- Restrict the value and three weak derivatives to the half-space. -/
def halfSpaceSobolevRestriction (n : ℝ³) :
    WeakSpace 1 →L[ℂ] HalfSpaceSobolevAmbient n :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun β =>
      (LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2
        (positiveNormalHalfSpace n)).comp (coordinate 1 β)))

@[simp] lemma halfSpaceSobolevRestriction_apply (n : ℝ³)
    (g : WeakSpace 1) (β : MultiIndex 1) :
    halfSpaceSobolevRestriction n g β =
      LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2
        (positiveNormalHalfSpace n) (g.val β) := rfl

/-- Smooth tests with compact support strictly inside the half-space. -/
abbrev HalfSpaceCompactTest (n : ℝ³) :=
  {φ : Test // tsupport φ.val ⊆ positiveNormalHalfSpace n}

/-- The represented compact core in the norm consisting of the value and three first weak
derivatives, all integrated on the half-space. -/
def halfSpaceCompactCore (n : ℝ³) : Submodule ℂ (HalfSpaceSobolevAmbient n) :=
  Submodule.span ℂ (Set.range (fun φ : HalfSpaceCompactTest n =>
    halfSpaceSobolevRestriction n (ofTest 1 φ.val)))

/-- H¹₀(H), as the closure of its represented compact smooth core. -/
def halfSpaceZeroBoundaryGraph (n : ℝ³) :
    Submodule ℂ (HalfSpaceSobolevAmbient n) :=
  (halfSpaceCompactCore n).topologicalClosure

abbrev HalfSpaceZeroBoundarySpace (n : ℝ³) :=
  ↥(halfSpaceZeroBoundaryGraph n)

instance (n : ℝ³) : CompleteSpace (HalfSpaceZeroBoundarySpace n) :=
  (halfSpaceCompactCore n).isClosed_topologicalClosure.completeSpace_coe

lemma halfSpaceCompactTest_mem_zeroBoundaryGraph (n : ℝ³)
    (φ : HalfSpaceCompactTest n) :
    halfSpaceSobolevRestriction n (ofTest 1 φ.val) ∈
      halfSpaceZeroBoundaryGraph n :=
  (halfSpaceCompactCore n).le_topologicalClosure
    (Submodule.subset_span ⟨φ, rfl⟩)

lemma halfSpaceSobolevAmbient_norm_sq (n : ℝ³)
    (v : HalfSpaceSobolevAmbient n) :
    ‖v‖ ^ 2 = ‖v (MultiIndex.zero 1)‖ ^ 2 +
      ∑ j : Fin 3, ‖v (firstIndex j)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, sum_firstOrderIndex]

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter Set
open scoped Topology
namespace StrongCoupling.Analysis.Sobolev

theorem exists_compactOdd_positivePart
    (n : ℝ³) (hn : ‖n‖ = 1) (φ : Test)
    (hodd : ∀ x, φ.val (normalReflection n x) = -φ.val x)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (ht : Tendsto ε atTop (𝓝 0)) :
    ∃ g : WeakSpace 1,
      (∀ β, g.val β = positiveHalfSpaceLp n ((ofTest 1 φ).val β)) ∧
      Tendsto (fun k => ofTest 1 (compactHalfSpaceCutoff n (ε k) φ))
        atTop (𝓝 g) := by
  apply exists_weakSpace_coordinate_limit
  intro β
  obtain ⟨o, rfl⟩ := firstOrderIndexEquiv.surjective β
  cases o with
  | none =>
    change Tendsto (fun k => Test.toLp 2
      (testDerivative (MultiIndex.zero 1) (compactHalfSpaceCutoff n (ε k) φ)))
      atTop (𝓝 (positiveHalfSpaceLp n (Test.toLp 2
        (testDerivative (MultiIndex.zero 1) φ))))
    simp only [testDerivative_zero, toLp_compactHalfSpaceCutoff]
    exact halfSpaceBoundaryCutoffLp_tendsto n (Test.toLp 2 φ) ε hε ht
  | some j =>
    change Tendsto (fun k => Test.toLp 2
      (testDerivative (firstIndex j) (compactHalfSpaceCutoff n (ε k) φ)))
      atTop (𝓝 (positiveHalfSpaceLp n (Test.toLp 2
        (testDerivative (firstIndex j) φ))))
    simp only [testDerivative_firstIndex, toLp_coordinateDerivative_compactHalfSpaceCutoff]
    simpa only [add_zero] using
      (halfSpaceBoundaryCutoffLp_tendsto n
        (Test.toLp 2 (Test.coordinateDerivative j φ)) ε hε ht).add
        (tendsto_oddBoundaryCutoffErrorClass_zero n hn φ hodd ε hε ht j)

lemma restrict_positiveHalfSpaceLp (n : ℝ³) (u : L²₃) :
    LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 (positiveNormalHalfSpace n)
      (positiveHalfSpaceLp n u) =
    LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 (positiveNormalHalfSpace n) u := by
  apply Lp.ext
  have hs : MeasurableSet (positiveNormalHalfSpace n) :=
    (isOpen_lt continuous_const (innerSL ℝ n).continuous).measurableSet
  filter_upwards [LpToLpRestrictCLM_coeFn ℂ (positiveNormalHalfSpace n) (positiveHalfSpaceLp n u),
    LpToLpRestrictCLM_coeFn ℂ (positiveNormalHalfSpace n) u,
    ae_restrict_of_ae (positiveHalfSpaceLp_ae n u), ae_restrict_mem hs] with x hl hr hp hx
  exact hl.trans (hp.trans ((Set.indicator_of_mem hx u).trans hr.symm))

theorem compactOdd_restriction_mem_zeroBoundaryGraph
    (n : ℝ³) (hn : ‖n‖ = 1) (φ : Test)
    (hodd : ∀ x, φ.val (normalReflection n x) = -φ.val x)
    (ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (ht : Tendsto ε atTop (𝓝 0)) :
    halfSpaceSobolevRestriction n (ofTest 1 φ) ∈ halfSpaceZeroBoundaryGraph n := by
  obtain ⟨g, hg, hlim⟩ := exists_compactOdd_positivePart n hn φ hodd ε hε ht
  have he : halfSpaceSobolevRestriction n g =
      halfSpaceSobolevRestriction n (ofTest 1 φ) := by
    apply WithLp.ofLp_injective 2
    funext β
    change LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 (positiveNormalHalfSpace n)
      (g.val β) = _
    rw [hg β, restrict_positiveHalfSpaceLp]
    rfl
  rw [← he]
  apply (halfSpaceCompactCore n).isClosed_topologicalClosure.mem_of_tendsto
    ((halfSpaceSobolevRestriction n).continuous.tendsto g |>.comp hlim)
  exact Eventually.of_forall (fun k => halfSpaceCompactTest_mem_zeroBoundaryGraph n
    ⟨compactHalfSpaceCutoff n (ε k) φ,
      tsupport_compactHalfSpaceCutoff_subset_positive n (hε k) φ⟩)

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
namespace StrongCoupling.Analysis.Sobolev

def positiveHalfSpaceSymbol (n : ℝ³) :
    ℝ³ → ℂ :=
  (affinePositiveHalfSpace n 0).indicator (fun _ => 1)

lemma positiveHalfSpaceSymbol_measurable (n : ℝ³) :
    Measurable (positiveHalfSpaceSymbol n) :=
  measurable_const.indicator (isOpen_affinePositiveHalfSpace n 0).measurableSet

lemma positiveHalfSpaceSymbol_bound (n : ℝ³) :
    ∀ᵐ x : ℝ³ ∂volume, ‖positiveHalfSpaceSymbol n x‖ ≤ (1 : ℝ) := by
  apply Eventually.of_forall
  intro x
  by_cases hx : x ∈ affinePositiveHalfSpace n 0
  · simp only [positiveHalfSpaceSymbol, Set.indicator_of_mem hx, norm_one, le_refl]
  · simp only [positiveHalfSpaceSymbol, Set.indicator_of_notMem hx, norm_zero, zero_le_one]

/-- Multiplication by the half-space indicator as a complex-linear operator on L². -/
def positiveHalfSpaceMap (n : ℝ³) : L²₃ →L[ℂ] L²₃ :=
  boundedMultiplier (E := ℂ) (positiveHalfSpaceSymbol n) (positiveHalfSpaceSymbol_measurable n)
    (positiveHalfSpaceSymbol_bound n)

lemma positiveHalfSpaceMap_apply (n : ℝ³) (u : L²₃) :
    positiveHalfSpaceMap n u = positiveHalfSpaceLp n u := by
  apply Lp.ext
  filter_upwards [boundedMultiplier_ae (E := ℂ) (positiveHalfSpaceSymbol n)
    (positiveHalfSpaceSymbol_measurable n) (positiveHalfSpaceSymbol_bound n) u,
    positiveHalfSpaceLp_ae n u] with x hm hp
  change positiveHalfSpaceSymbol n x • u x = positiveHalfSpaceMap n u x at hm
  change positiveHalfSpaceLp n u x = (affinePositiveHalfSpace n 0).indicator u x at hp
  rw [← hm, hp]
  by_cases hx : x ∈ affinePositiveHalfSpace n 0
  · simp only [positiveHalfSpaceSymbol, Set.indicator_of_mem hx, one_smul]
  · simp only [positiveHalfSpaceSymbol, Set.indicator_of_notMem hx, zero_smul]

lemma positiveHalfSpaceMap_opNorm_le (n : ℝ³) :
    ‖positiveHalfSpaceMap n‖ ≤ 1 :=
  boundedMultiplier_opNorm_le _ _ zero_le_one (positiveHalfSpaceSymbol_bound n)

lemma positiveHalfSpaceLp_norm_le (n : ℝ³) (u : L²₃) :
    ‖positiveHalfSpaceLp n u‖ ≤ ‖u‖ := by
  rw [← positiveHalfSpaceMap_apply]
  exact ((positiveHalfSpaceMap n).le_opNorm u).trans
    ((mul_le_mul_of_nonneg_right (positiveHalfSpaceMap_opNorm_le n) (norm_nonneg u)).trans_eq (one_mul _))

lemma continuous_positiveHalfSpaceLp (n : ℝ³) : Continuous (positiveHalfSpaceLp n) := by
  have he : positiveHalfSpaceLp n = positiveHalfSpaceMap n :=
    funext (fun u => (positiveHalfSpaceMap_apply n u).symm)
  rw [he]
  exact (positiveHalfSpaceMap n).continuous

/-- Restricting an odd H¹ function to the half-space and extending by zero restricts each
weak derivative in the same way. -/
theorem exists_oddSobolev_positiveHalfSpace
    (n : ℝ³) (hn : ‖n‖ = 1) (g : WeakSpace 1)
    (hodd : orthogonalIsometry (normalReflection n) g = -g) :
    ∃ h : WeakSpace 1, ∀ β : MultiIndex 1,
      h.val β = positiveHalfSpaceLp n (g.val β) := by
  obtain ⟨φ, hφ, ht⟩ := exists_odd_test_approximation n g hodd
  have hex (k : ℕ) := exists_compactOdd_positivePart n hn (φ k) (hφ k)
    (fun m : ℕ => 1 / ((m : ℝ) + 1)) (fun m => by positivity)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  choose h hh hcutoff using hex
  have hc (β : MultiIndex 1) :
      Tendsto (fun k => (h k).val β) atTop (𝓝 (positiveHalfSpaceLp n (g.val β))) := by
    have hcoord := ((coordinate 1 β).continuous.tendsto g).comp ht
    have hm := ((continuous_positiveHalfSpaceLp n).tendsto (g.val β)).comp hcoord
    change Tendsto (fun k => positiveHalfSpaceLp n ((ofTest 1 (φ k)).val β))
      atTop (𝓝 (positiveHalfSpaceLp n (g.val β))) at hm
    simpa only [hh] using hm
  obtain ⟨f, hf, _⟩ := exists_weakSpace_coordinate_limit h
    (fun β => positiveHalfSpaceLp n (g.val β)) hc
  exact ⟨f, hf⟩

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Set Filter
namespace StrongCoupling.Analysis.Sobolev

theorem exists_realOddSobolev_positiveHalfSpace
    (n : ℝ³) (hn : ‖n‖ = 1) (d : RealWeakSpace 1)
    (hodd : realOrthogonalIsometry (normalReflection n) d = -d) :
    ∃ p : RealWeakSpace 1, ∀ β : MultiIndex 1,
      p.val β = positiveHalfSpaceLp n (d.val β) := by
  have hc : orthogonalIsometry (normalReflection n)
      (RealWeakSpace.toComplex d) = -(RealWeakSpace.toComplex d) := by
    apply Subtype.ext
    change (realOrthogonalIsometry (normalReflection n) d).val = (-d).val
    exact congrArg (fun v : RealWeakSpace 1 => v.val) hodd
  obtain ⟨p, hp⟩ := exists_oddSobolev_positiveHalfSpace n hn
    (RealWeakSpace.toComplex d) hc
  have hmem : p.val ∈ realWeakGraph 1 := by
    apply (mem_realWeakGraph_iff p.val).mpr
    refine ⟨p.property, ?_⟩
    intro β
    rw [hp β]
    change l2Conjugation (positiveHalfSpaceLp n (d.val β)) =
      positiveHalfSpaceLp n (d.val β)
    apply Lp.ext
    have hd := l2Conjugation_ae (d.val β)
    have hfix := ((mem_realWeakGraph_iff d.val).mp d.property).2 β
    rw [hfix] at hd
    filter_upwards [l2Conjugation_ae (positiveHalfSpaceLp n (d.val β)),
      positiveHalfSpaceLp_ae n (d.val β), hd] with x hc hm hd
    rw [hc, hm]
    by_cases hx : x ∈ {y : ℝ³ | 0 < inner ℝ n y}
    · simp only [Set.indicator_of_mem hx]
      exact hd.symm
    · simp only [Set.indicator_of_notMem hx, star_zero]
  exact ⟨⟨p.val, hmem⟩, hp⟩

end StrongCoupling.Analysis.Sobolev

end
