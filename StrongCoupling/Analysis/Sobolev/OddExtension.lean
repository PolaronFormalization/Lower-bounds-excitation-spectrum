module

public import StrongCoupling.Analysis.Sobolev.OddCore
public import StrongCoupling.Analysis.Sobolev.OddGraph
public import StrongCoupling.Analysis.Sobolev.OddRestriction

/-!
# Odd extension from the zero-boundary Sobolev space

Odd extension of compactly supported tests gives a dense range for the restriction
isometry. Completeness gives surjectivity and the inverse extension operator.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace
namespace StrongCoupling.Analysis.Sobolev

def compactHalfSpaceOddExtension (n : ℝ³)
    (φ : HalfSpaceCompactTest n) : Test :=
  Test.add φ.val (Test.smul (-1)
    (Test.compOrthogonal φ.val (normalReflection n)))

lemma compactHalfSpaceOddExtension_odd (n : ℝ³)
    (φ : HalfSpaceCompactTest n) (x : ℝ³) :
    (compactHalfSpaceOddExtension n φ).val (normalReflection n x) =
      -(compactHalfSpaceOddExtension n φ).val x := by
  have hs : normalReflection n (normalReflection n x) = x :=
    Submodule.reflection_reflection _ x
  change φ.val.val (normalReflection n x) + (-1 : ℂ) *
      φ.val.val (normalReflection n (normalReflection n x)) =
    -(φ.val.val x + (-1 : ℂ) * φ.val.val (normalReflection n x))
  rw [hs]
  ring

private lemma reflected_halfSpaceTest_notMem_tsupport
    (n : ℝ³) (hn : ‖n‖ = 1) (φ : HalfSpaceCompactTest n)
    (x : ℝ³) (hx : x ∈ positiveNormalHalfSpace n) :
    x ∉ tsupport (Test.compOrthogonal φ.val (normalReflection n)).val := by
  intro hs
  have he : tsupport (Test.compOrthogonal φ.val (normalReflection n)).val =
      (normalReflection n) ⁻¹' tsupport φ.val.val := by
    change tsupport (φ.val.val ∘ normalReflection n) = _
    exact tsupport_comp_eq_preimage φ.val.val (normalReflection n).toHomeomorph
  rw [he] at hs
  have hp := φ.property hs
  have hc := halfSpaceReflection_normalCoordinate n hn 0 x
  simp only [halfSpaceReflection_apply, zero_smul, sub_zero, add_zero, mul_zero, zero_sub] at hc
  change 0 < ⟪n, x⟫_ℝ at hx
  change 0 < ⟪n, normalReflection n x⟫_ℝ at hp
  rw [hc] at hp
  linarith

/-- All weak derivatives of the reflected compact test vanish on the positive side of
the plane. -/
lemma halfSpaceSobolevRestriction_reflected_compactTest_eq_zero
    (n : ℝ³) (hn : ‖n‖ = 1) (φ : HalfSpaceCompactTest n) :
    halfSpaceSobolevRestriction n (ofTest 1
      (Test.compOrthogonal φ.val (normalReflection n))) = 0 := by
  let ψ := Test.compOrthogonal φ.val (normalReflection n)
  ext β : 1
  change LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2
      (positiveNormalHalfSpace n) ((ofTest 1 ψ).val β) = 0
  apply Lp.ext
  have hrep : Test.toLp 2 (testDerivative β ψ)
      =ᵐ[(volume : Measure ℝ³).restrict (positiveNormalHalfSpace n)]
        (testDerivative β ψ).val :=
    ae_restrict_of_ae (Test.toLp_ae 2 (testDerivative β ψ))
  filter_upwards [LpToLpRestrictCLM_coeFn ℂ (positiveNormalHalfSpace n)
      ((ofTest 1 ψ).val β), hrep,
    ae_restrict_mem (isOpen_affinePositiveHalfSpace n 0).measurableSet,
    Lp.coeFn_zero ℂ 2 ((volume : Measure ℝ³).restrict
      (positiveNormalHalfSpace n))] with x hr hd hx hz
  change (ofTest 1 ψ).val β x = (testDerivative β ψ).val x at hd
  rw [hr, hd, hz]
  apply image_eq_zero_of_notMem_tsupport
  intro hder
  have hs : x ∈ tsupport ψ.val :=
    Test.tsupport_iteratedCoordinateDerivative_subset β.word.get ψ hder
  exact reflected_halfSpaceTest_notMem_tsupport n hn φ x hx hs

/-- The odd extension agrees on the half-space with the interior test and all its first
derivatives. -/
theorem halfSpaceSobolevRestriction_compactHalfSpaceOddExtension
    (n : ℝ³) (hn : ‖n‖ = 1) (φ : HalfSpaceCompactTest n) :
    halfSpaceSobolevRestriction n (ofTest 1 (compactHalfSpaceOddExtension n φ)) =
      halfSpaceSobolevRestriction n (ofTest 1 φ.val) := by
  unfold compactHalfSpaceOddExtension
  rw [ofTest_add, ofTest_smul, map_add, map_smul,
    halfSpaceSobolevRestriction_reflected_compactTest_eq_zero n hn φ, smul_zero, add_zero]

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Set
namespace StrongCoupling.Analysis.Sobolev

private lemma compactHalfSpaceOddExtension_mem_odd (n : ℝ³)
    (φ : HalfSpaceCompactTest n) :
    ofTest 1 (compactHalfSpaceOddExtension n φ) ∈ oddSobolevGraph n := by
  rw [mem_oddSobolevGraph_iff, orthogonalIsometry_test]
  apply weakSpace_zeroth_injective 1
  change Test.toLp 2 (testDerivative (MultiIndex.zero 1)
    (Test.compOrthogonal (compactHalfSpaceOddExtension n φ) (normalReflection n))) =
    -Test.toLp 2 (testDerivative (MultiIndex.zero 1)
      (compactHalfSpaceOddExtension n φ))
  rw [testDerivative_zero, testDerivative_zero]
  apply Lp.ext
  filter_upwards [Test.toLp_ae 2
    (Test.compOrthogonal (compactHalfSpaceOddExtension n φ) (normalReflection n)),
    Test.toLp_ae 2 (compactHalfSpaceOddExtension n φ),
    Lp.coeFn_neg (Test.toLp 2 (compactHalfSpaceOddExtension n φ))] with x hc hp hm
  exact hc.trans ((compactHalfSpaceOddExtension_odd n φ x).trans
    ((congrArg Neg.neg hp).symm.trans hm.symm))

/-- The range of scaled restriction is the closure of the compact test space. -/
theorem range_scaledOddSobolevRestriction_eq (n : ℝ³) (hn : ‖n‖ = 1) :
    (scaledOddSobolevRestriction n hn).toLinearMap.range = halfSpaceZeroBoundaryGraph n := by
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    exact scaledOddSobolevRestriction_mem_zeroBoundaryGraph n hn g
  · have hc : halfSpaceCompactCore n ≤ (scaledOddSobolevRestriction n hn).toLinearMap.range := by
      apply Submodule.span_le.mpr
      rintro _ ⟨φ, rfl⟩
      let g : ↥(oddSobolevGraph n) :=
        ⟨ofTest 1 (compactHalfSpaceOddExtension n φ),
          compactHalfSpaceOddExtension_mem_odd n φ⟩
      have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
      refine ⟨(Real.sqrt 2)⁻¹ • g, ?_⟩
      change (Real.sqrt 2 : ℝ) • halfSpaceSobolevRestriction n
        ((Real.sqrt 2)⁻¹ • g.val) = _
      rw [(halfSpaceSobolevRestriction n).map_smul_of_tower, smul_smul, mul_inv_cancel₀ hs, one_smul]
      exact halfSpaceSobolevRestriction_compactHalfSpaceOddExtension n hn φ
    exact (halfSpaceCompactCore n).topologicalClosure_minimal hc
      (scaledOddSobolevRestriction n hn).isometry.isClosedEmbedding.isClosed_range

/-- Every zero-boundary function admits an odd H¹ extension. -/
theorem oddSobolevRestriction_surjective (n : ℝ³) (hn : ‖n‖ = 1) :
    Function.Surjective (oddSobolevRestriction n hn) := by
  intro v
  have hv : v.val ∈ (scaledOddSobolevRestriction n hn).toLinearMap.range := by
    rw [range_scaledOddSobolevRestriction_eq n hn]
    exact v.property
  obtain ⟨g, hg⟩ := hv
  refine ⟨(Real.sqrt 2 : ℝ) • g, ?_⟩
  apply Subtype.ext
  change halfSpaceSobolevRestriction n ((Real.sqrt 2 : ℝ) • g.val) = v.val
  rw [(halfSpaceSobolevRestriction n).map_smul_of_tower]
  exact hg

/-- The inverse of restriction is the unique odd extension. -/
def oddHalfSpaceLinearEquiv (n : ℝ³) (hn : ‖n‖ = 1) :
    ↥(oddSobolevGraph n) ≃ₗ[ℂ] HalfSpaceZeroBoundarySpace n :=
  LinearEquiv.ofBijective (oddSobolevRestriction n hn).toLinearMap
    ⟨oddSobolevRestriction_injective n hn, oddSobolevRestriction_surjective n hn⟩

end StrongCoupling.Analysis.Sobolev

end

section

namespace StrongCoupling.Analysis.Sobolev

lemma oddHalfSpaceLinearEquiv_norm_sq (n : ℝ³) (hn : ‖n‖ = 1)
    (g : ↥(oddSobolevGraph n)) :
    ‖g‖^2 = 2 * ‖oddHalfSpaceLinearEquiv n hn g‖^2 :=
  oddSobolev_norm_sq n hn g.val ((mem_oddSobolevGraph_iff n g.val).mp g.property)

lemma oddHalfSpaceLinearEquiv_symm_norm_sq (n : ℝ³) (hn : ‖n‖ = 1)
    (v : HalfSpaceZeroBoundarySpace n) :
    ‖(oddHalfSpaceLinearEquiv n hn).symm v‖^2 = 2 * ‖v‖^2 := by
  simpa only [LinearEquiv.apply_symm_apply] using
    oddHalfSpaceLinearEquiv_norm_sq n hn ((oddHalfSpaceLinearEquiv n hn).symm v)

/-- Restriction and odd extension define mutually inverse bounded linear maps. -/
def oddHalfSpaceEquiv (n : ℝ³) (hn : ‖n‖ = 1) :
    ↥(oddSobolevGraph n) ≃L[ℂ] HalfSpaceZeroBoundarySpace n :=
  (oddHalfSpaceLinearEquiv n hn).toContinuousLinearEquivOfBounds 1 2
    (fun g => by
      have h := oddHalfSpaceLinearEquiv_norm_sq n hn g
      simp only [one_mul]
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      calc
        ‖oddHalfSpaceLinearEquiv n hn g‖^2 ≤ 2 * ‖oddHalfSpaceLinearEquiv n hn g‖^2 :=
          le_mul_of_one_le_left (sq_nonneg _) (by norm_num)
        _ = ‖g‖^2 := h.symm)
    (fun v => by
      have h := oddHalfSpaceLinearEquiv_symm_norm_sq n hn v
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg v))).mp
      calc
        ‖(oddHalfSpaceLinearEquiv n hn).symm v‖^2 = 2 * ‖v‖^2 := h
        _ ≤ 4 * ‖v‖^2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
        _ = (2 * ‖v‖)^2 := by ring)

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Set Filter
namespace StrongCoupling.Analysis.Sobolev

/-- Extension by zero preserves all four weak coordinates and is a right inverse to
restriction. -/
theorem exists_halfSpaceZeroExtension
    (n : ℝ³) (hn : ‖n‖ = 1) (v : HalfSpaceZeroBoundarySpace n) :
    ∃ u : WeakSpace 1,
      (∀ β : MultiIndex 1, u.val β =ᵐ[volume]
        (positiveNormalHalfSpace n).indicator (v.val β)) ∧
      halfSpaceSobolevRestriction n u = v.val := by
  let a := (oddHalfSpaceLinearEquiv n hn).symm v
  let g := a.val
  have hodd : orthogonalIsometry (normalReflection n) g = -g :=
    (mem_oddSobolevGraph_iff n g).mp a.property
  have he : halfSpaceSobolevRestriction n g = v.val := by
    have h := congrArg (fun z : HalfSpaceZeroBoundarySpace n => z.val)
      ((oddHalfSpaceLinearEquiv n hn).apply_symm_apply v)
    exact h
  have heβ (β : MultiIndex 1) :
      LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 (positiveNormalHalfSpace n)
        (g.val β) = v.val β :=
    congrArg (fun z : HalfSpaceSobolevAmbient n => z β) he
  have hrep (β : MultiIndex 1) :
      ∀ᵐ x : ℝ³ ∂volume, x ∈ positiveNormalHalfSpace n →
        g.val β x = v.val β x := by
    have hr := LpToLpRestrictCLM_coeFn ℂ (positiveNormalHalfSpace n) (g.val β)
    rw [heβ] at hr
    exact (ae_restrict_iff' (isOpen_affinePositiveHalfSpace n 0).measurableSet).mp hr.symm
  obtain ⟨u, hu⟩ := exists_oddSobolev_positiveHalfSpace n hn g hodd
  refine ⟨u, ?_, ?_⟩
  · intro β
    rw [hu β]
    filter_upwards [positiveHalfSpaceLp_ae n (g.val β), hrep β] with x hm hx
    change positiveHalfSpaceLp n (g.val β) x =
      (positiveNormalHalfSpace n).indicator (v.val β) x
    change positiveHalfSpaceLp n (g.val β) x =
      (positiveNormalHalfSpace n).indicator (g.val β) x at hm
    rw [hm]
    by_cases hmem : x ∈ positiveNormalHalfSpace n
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
      exact hx hmem
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
  · apply WithLp.ofLp_injective 2
    funext β
    change LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 (positiveNormalHalfSpace n)
      (u.val β) = v.val β
    rw [hu β, restrict_positiveHalfSpaceLp]
    exact heβ β

end StrongCoupling.Analysis.Sobolev

end
