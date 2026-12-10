module

public import MathPhys.Analysis.Measure.Multiplier
public import Mathlib.Topology.Sequences
public import StrongCoupling.Analysis.Sobolev.OddCore
public import StrongCoupling.Analysis.Sobolev.OddRestriction
public import StrongCoupling.Analysis.Sobolev.Orthogonal
public import StrongCoupling.Analysis.Sobolev.Reflection
public import StrongCoupling.Analysis.Sobolev.Rotation

/-!
# The half-space norm of an odd Sobolev function

Splitting the integral along the plane gives the norm of the restricted odd
function. Multiplication by the square root of two yields an isometry.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Set Filter
open scoped InnerProductSpace
namespace StrongCoupling.Analysis.Sobolev

/-- Restriction of square-integrable functions to the positive half-space. -/
def halfSpaceL2Restriction (n : ℝ³) : L²₃ →L[ℂ]
    Lp ℂ 2 ((volume : Measure ℝ³).restrict (affinePositiveHalfSpace n 0)) :=
  LpToLpRestrictCLM ℝ³ ℂ ℂ volume 2 (affinePositiveHalfSpace n 0)

lemma halfSpaceL2Restriction_norm_sq (n : ℝ³) (u : L²₃) :
    ‖halfSpaceL2Restriction n u‖^2 = ∫ x in affinePositiveHalfSpace n 0, ‖u x‖^2 := by
  rw [MathPhys.L2.norm_sq (𝕜 := ℂ)]
  apply integral_congr_ae
  filter_upwards [LpToLpRestrictCLM_coeFn ℂ (affinePositiveHalfSpace n 0) u] with x hx
  change ‖halfSpaceL2Restriction n u x‖^2 = _
  change halfSpaceL2Restriction n u x = u x at hx
  rw [hx]

lemma positiveHalfSpace_compl_ae_eq_negative (n : ℝ³) (hn : ‖n‖ = 1) :
    (affinePositiveHalfSpace n 0)ᶜ =ᵐ[(volume : Measure ℝ³)]
      affineNegativeHalfSpace n 0 := by
  have hplane : ∀ᵐ x : ℝ³ ∂volume, ⟪n, x⟫_ℝ ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    change (volume : Measure ℝ³) (affineReflectionPlane n 0) = 0
    exact volume_affineReflectionPlane n hn 0
  filter_upwards [hplane] with x hx
  change (¬ (0 : ℝ) < ⟪n, x⟫_ℝ) ↔ ⟪n, x⟫_ℝ < 0
  constructor <;> intro h <;> rcases lt_or_gt_of_ne hx with hn | hp <;> linarith

lemma halfSpaceL2Restriction_reflection_norm_sq
    (n : ℝ³) (hn : ‖n‖ = 1) (u : L²₃) :
    ‖halfSpaceL2Restriction n (orthogonalPullback (normalReflection n) u)‖^2 =
      ∫ x in affineNegativeHalfSpace n 0, ‖u x‖^2 := by
  let U := normalReflection n
  have hR (x : ℝ³) : halfSpaceReflection n 0 x = U x := by
    rw [halfSpaceReflection_apply]
    simp only [zero_smul, sub_zero, add_zero]
    rfl
  have hpre : U ⁻¹' affineNegativeHalfSpace n 0 = affinePositiveHalfSpace n 0 := by
    ext x
    change U x ∈ affineNegativeHalfSpace n 0 ↔ x ∈ affinePositiveHalfSpace n 0
    rw [← hR]
    exact halfSpaceReflection_mem_negative_iff n hn 0 x
  have hchange := (U.measurePreserving).setIntegral_preimage_emb
    U.toHomeomorph.measurableEmbedding (fun x => ‖u x‖^2) (affineNegativeHalfSpace n 0)
  rw [hpre] at hchange
  rw [halfSpaceL2Restriction_norm_sq]
  calc
    (∫ x in affinePositiveHalfSpace n 0, ‖orthogonalPullback U u x‖^2) =
        ∫ x in affinePositiveHalfSpace n 0, ‖u (U x)‖^2 := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae (s := affinePositiveHalfSpace n 0)
        (orthogonalPullback_ae U u)] with x hx
      rw [hx]
    _ = _ := hchange

/-- Full-space L² energy is the sum of the two reflected restrictions. -/
theorem halfSpaceL2_norm_sq_split (n : ℝ³) (hn : ‖n‖ = 1)
    (u : L²₃) :
    ‖u‖^2 = ‖halfSpaceL2Restriction n u‖^2 +
      ‖halfSpaceL2Restriction n (orthogonalPullback (normalReflection n) u)‖^2 := by
  have hu : Integrable (fun x => ‖u x‖^2) (volume : Measure ℝ³) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hs := integral_add_compl (isOpen_affinePositiveHalfSpace n 0).measurableSet hu
  rw [setIntegral_congr_set (positiveHalfSpace_compl_ae_eq_negative n hn)] at hs
  rw [MathPhys.L2.norm_sq (𝕜 := ℂ) u, halfSpaceL2Restriction_norm_sq,
    halfSpaceL2Restriction_reflection_norm_sq n hn]
  exact hs.symm

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Set
open scoped ContDiff
namespace StrongCoupling.Analysis.Sobolev

lemma mem_halfSpaceCompactCore_iff (n : ℝ³)
    (v : HalfSpaceSobolevAmbient n) :
    v ∈ halfSpaceCompactCore n ↔ ∃ φ : HalfSpaceCompactTest n,
      halfSpaceSobolevRestriction n (ofTest 1 φ.val) = v := by
  constructor
  · intro hv
    refine Submodule.span_induction (p := fun v _ => ∃ φ : HalfSpaceCompactTest n,
      halfSpaceSobolevRestriction n (ofTest 1 φ.val) = v)
      (fun _ hx => hx) ?_ ?_ ?_ hv
    · let φ : Test := Test.ofFunction (fun _ => 0)
        contDiff_const (by simp [HasCompactSupport])
      have hs : tsupport φ.val ⊆ positiveNormalHalfSpace n := by
        change tsupport (fun _ : ℝ³ => (0 : ℂ)) ⊆ _
        simp
      refine ⟨⟨φ, hs⟩, ?_⟩
      have hz : ofTest 1 φ = 0 := by
        apply weakSpace_zeroth_injective 1
        change Test.toLp 2 (testDerivative (MultiIndex.zero 1) φ) = 0
        rw [testDerivative_zero]
        apply Lp.ext
        filter_upwards [Test.toLp_ae 2 φ,
          (Lp.coeFn_zero ℂ 2 volume)]
          with x hx hzero
        exact hx.trans hzero.symm
      rw [hz, map_zero]
    · intro x y _ _ hx hy
      obtain ⟨φ, rfl⟩ := hx
      obtain ⟨ψ, rfl⟩ := hy
      have hs : tsupport (Test.add φ.val ψ.val).val ⊆ positiveNormalHalfSpace n := by
        intro x hx
        rcases Test.tsupport_add_subset φ.val ψ.val hx with h | h
        · exact φ.property h
        · exact ψ.property h
      refine ⟨⟨Test.add φ.val ψ.val, hs⟩, ?_⟩
      rw [ofTest_add, map_add]
    · intro c x _ hx
      obtain ⟨φ, rfl⟩ := hx
      have hs : tsupport (Test.smul c φ.val).val ⊆ positiveNormalHalfSpace n :=
        (Test.tsupport_smul_subset c φ.val).trans φ.property
      refine ⟨⟨Test.smul c φ.val, hs⟩, ?_⟩
      rw [ofTest_smul, map_smul]
  · rintro ⟨φ, rfl⟩
    exact Submodule.subset_span ⟨φ, rfl⟩

lemma halfSpaceZeroBoundaryGraph_eq_closure_compactCore (n : ℝ³) :
    (halfSpaceZeroBoundaryGraph n : Set (HalfSpaceSobolevAmbient n)) =
      closure (Set.range (fun φ : HalfSpaceCompactTest n =>
        halfSpaceSobolevRestriction n (ofTest 1 φ.val))) := by
  change closure (halfSpaceCompactCore n : Set (HalfSpaceSobolevAmbient n)) = _
  congr 1
  ext v
  exact mem_halfSpaceCompactCore_iff n v

end StrongCoupling.Analysis.Sobolev

end

section

open Filter Set
open scoped Topology
namespace StrongCoupling.Analysis.Sobolev

def halfSpaceCompactTestToZeroBoundary (n : ℝ³)
    (φ : HalfSpaceCompactTest n) : HalfSpaceZeroBoundarySpace n :=
  ⟨halfSpaceSobolevRestriction n (ofTest 1 φ.val),
    halfSpaceCompactTest_mem_zeroBoundaryGraph n φ⟩

/-- Every zero-boundary graph element is the strong limit of a single sequence of
interior compact tests. -/
theorem exists_halfSpaceCore_approximation (n : ℝ³)
    (v : HalfSpaceZeroBoundarySpace n) :
    ∃ φ : ℕ → HalfSpaceCompactTest n,
      Tendsto (fun k => halfSpaceSobolevRestriction n
        (ofTest 1 (φ k).val)) atTop (𝓝 v.val) := by
  have hv := v.property
  change v.val ∈ (halfSpaceZeroBoundaryGraph n : Set (HalfSpaceSobolevAmbient n)) at hv
  rw [halfSpaceZeroBoundaryGraph_eq_closure_compactCore] at hv
  obtain ⟨w, hw, ht⟩ := mem_closure_iff_seq_limit.mp hv
  choose φ hφ using hw
  refine ⟨φ, ?_⟩
  simpa only [hφ] using ht

theorem exists_halfSpaceCore_approximation_subtype (n : ℝ³)
    (v : HalfSpaceZeroBoundarySpace n) :
    ∃ φ : ℕ → HalfSpaceCompactTest n,
      Tendsto (fun k => halfSpaceCompactTestToZeroBoundary n (φ k)) atTop (𝓝 v) := by
  obtain ⟨φ, ht⟩ := exists_halfSpaceCore_approximation n v
  exact ⟨φ, tendsto_subtype_rng.mpr ht⟩

theorem denseRange_halfSpaceCompactTestToZeroBoundary (n : ℝ³) :
    DenseRange (halfSpaceCompactTestToZeroBoundary n) := by
  intro v
  obtain ⟨φ, ht⟩ := exists_halfSpaceCore_approximation_subtype n v
  exact mem_closure_of_tendsto ht (Eventually.of_forall (fun k => Set.mem_range_self (φ k)))

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Filter Set
open scoped Topology
namespace StrongCoupling.Analysis.Sobolev

theorem odd_sobolev_restriction_mem_zeroBoundaryGraph
    (n : ℝ³) (hn : ‖n‖ = 1) (g : WeakSpace 1)
    (hodd : orthogonalIsometry (normalReflection n) g = -g) :
    halfSpaceSobolevRestriction n g ∈ halfSpaceZeroBoundaryGraph n := by
  obtain ⟨φ, hφ, ht⟩ := exists_odd_test_approximation n g hodd
  apply (halfSpaceCompactCore n).isClosed_topologicalClosure.mem_of_tendsto
    ((halfSpaceSobolevRestriction n).continuous.tendsto g |>.comp ht)
  apply Eventually.of_forall
  intro k
  exact compactOdd_restriction_mem_zeroBoundaryGraph n hn (φ k) (hφ k)
    (fun j => 1 / ((j : ℝ) + 1)) (fun j => by positivity)
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- The closed subspace of H¹ functions odd under reflection in a fixed plane. -/
def oddSobolevGraph (n : ℝ³) : Submodule ℂ (WeakSpace 1) :=
  ((orthogonalIsometry (normalReflection n)).toLinearIsometry.toContinuousLinearMap + ContinuousLinearMap.id ℂ (WeakSpace 1)).ker

lemma mem_oddSobolevGraph_iff (n : ℝ³) (g : WeakSpace 1) :
    g ∈ oddSobolevGraph n ↔ orthogonalIsometry (normalReflection n) g = -g := by
  change orthogonalIsometry (normalReflection n) g + g = 0 ↔ _
  exact eq_neg_iff_add_eq_zero.symm

instance (n : ℝ³) : CompleteSpace ↥(oddSobolevGraph n) :=
  (((orthogonalIsometry (normalReflection n)).toLinearIsometry.toContinuousLinearMap + ContinuousLinearMap.id ℂ (WeakSpace 1)).isClosed_ker).completeSpace_coe

/-- Restriction of odd H¹ functions into the zero-boundary Sobolev space. -/
def oddSobolevRestriction (n : ℝ³) (hn : ‖n‖ = 1) :
    ↥(oddSobolevGraph n) →L[ℂ] HalfSpaceZeroBoundarySpace n :=
  ((halfSpaceSobolevRestriction n).comp (oddSobolevGraph n).subtypeL).codRestrict
    (halfSpaceZeroBoundaryGraph n) (fun g =>
      odd_sobolev_restriction_mem_zeroBoundaryGraph n hn g.val
        ((mem_oddSobolevGraph_iff n g.val).mp g.property))

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory
namespace StrongCoupling.Analysis.Sobolev

/-- Restriction commutes with the finite gradient mixing, and that mixing preserves its
total energy in the real Hilbert structure of restricted L². -/
lemma halfSpaceRestriction_orthogonal_gradient_energy
    (n : ℝ³)
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (g : WeakSpace 1) :
    (∑ j : Fin 3, ‖halfSpaceL2Restriction n
      ((orthogonalIsometry U g).val (firstIndex j))‖^2) =
    ∑ k : Fin 3, ‖halfSpaceL2Restriction n (orthogonalPullback U (g.val (firstIndex k)))‖^2 := by
  have he (j : Fin 3) :
      halfSpaceL2Restriction n ((orthogonalIsometry U g).val (firstIndex j)) =
        ∑ k : Fin 3, (U (axis j)) k •
          halfSpaceL2Restriction n (orthogonalPullback U (g.val (firstIndex k))) := by
    rw [orthogonalIsometry_first, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    exact (halfSpaceL2Restriction n).map_smul_of_tower _ _
  simp_rw [he]
  exact sum_norm_sq_orthogonal_gradient_mix U _

/-- An odd function has twice as much H¹ energy on the whole space as on the positive
half-space. -/
theorem oddSobolev_norm_sq (n : ℝ³) (hn : ‖n‖ = 1)
    (g : WeakSpace 1)
    (hodd : orthogonalIsometry (normalReflection n) g = -g) :
    ‖g‖^2 = 2 * ‖halfSpaceSobolevRestriction n g‖^2 := by
  let U := normalReflection n
  have hzero : orthogonalPullback U (g.val (MultiIndex.zero 1)) =
      -g.val (MultiIndex.zero 1) := by
    calc
      _ = (orthogonalIsometry U g).val (MultiIndex.zero 1) :=
        (orthogonalIsometry_zero U g).symm
      _ = (-g).val (MultiIndex.zero 1) :=
        congrArg (fun h : WeakSpace 1 => h.val (MultiIndex.zero 1)) hodd
      _ = _ := rfl
  have hfirst (j : Fin 3) : (orthogonalIsometry U g).val (firstIndex j) =
      -g.val (firstIndex j) :=
    congrArg (fun h : WeakSpace 1 => h.val (firstIndex j)) hodd
  have hgrad :
      (∑ j : Fin 3, ‖halfSpaceL2Restriction n (orthogonalPullback U (g.val (firstIndex j)))‖^2) =
        ∑ j : Fin 3, ‖halfSpaceL2Restriction n (g.val (firstIndex j))‖^2 := by
    rw [← halfSpaceRestriction_orthogonal_gradient_energy n U g]
    apply Finset.sum_congr rfl
    intro j _
    rw [hfirst, map_neg, norm_neg]
  have hzeroSplit : ‖g.val (MultiIndex.zero 1)‖^2 =
      2 * ‖halfSpaceL2Restriction n (g.val (MultiIndex.zero 1))‖^2 := by
    have hs := halfSpaceL2_norm_sq_split n hn (g.val (MultiIndex.zero 1))
    change ‖g.val (MultiIndex.zero 1)‖^2 =
      ‖halfSpaceL2Restriction n (g.val (MultiIndex.zero 1))‖^2 +
        ‖halfSpaceL2Restriction n (orthogonalPullback U (g.val (MultiIndex.zero 1)))‖^2 at hs
    rw [hzero, map_neg, norm_neg] at hs
    linarith
  have hgradSplit : (∑ j : Fin 3, ‖g.val (firstIndex j)‖^2) =
      2 * ∑ j : Fin 3, ‖halfSpaceL2Restriction n (g.val (firstIndex j))‖^2 := by
    calc
      _ = ∑ j : Fin 3, (‖halfSpaceL2Restriction n (g.val (firstIndex j))‖^2 +
          ‖halfSpaceL2Restriction n (orthogonalPullback U (g.val (firstIndex j)))‖^2) :=
        Finset.sum_congr rfl (fun j _ => halfSpaceL2_norm_sq_split n hn (g.val (firstIndex j)))
      _ = _ := by rw [Finset.sum_add_distrib, hgrad]; ring
  rw [weakSpace_norm_sq, sum_firstOrderIndex, halfSpaceSobolevAmbient_norm_sq]
  change ‖g.val (MultiIndex.zero 1)‖^2 + (∑ j : Fin 3, ‖g.val (firstIndex j)‖^2) =
    2 * (‖halfSpaceL2Restriction n (g.val (MultiIndex.zero 1))‖^2 +
      ∑ j : Fin 3, ‖halfSpaceL2Restriction n (g.val (firstIndex j))‖^2)
  rw [hzeroSplit, hgradSplit]
  ring

end StrongCoupling.Analysis.Sobolev

end

section

namespace StrongCoupling.Analysis.Sobolev

/-- Scaled restriction on the closed odd H¹ subspace. -/
def scaledOddSobolevRestriction (n : ℝ³) (hn : ‖n‖ = 1) :
    ↥(oddSobolevGraph n) →ₗᵢ[ℂ] HalfSpaceSobolevAmbient n where
  toLinearMap := ((Real.sqrt 2 : ℝ) •
    ((halfSpaceSobolevRestriction n).comp (oddSobolevGraph n).subtypeL)).toLinearMap
  norm_map' g := by
    change ‖(Real.sqrt 2 : ℝ) • halfSpaceSobolevRestriction n g.val‖ = ‖g‖
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    have hs := oddSobolev_norm_sq n hn g.val ((mem_oddSobolevGraph_iff n g.val).mp g.property)
    have hsqrt : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg g)).mp
    rw [mul_pow, hsqrt]
    exact hs.symm

@[simp] lemma scaledOddSobolevRestriction_apply (n : ℝ³) (hn : ‖n‖ = 1)
    (g : ↥(oddSobolevGraph n)) :
    scaledOddSobolevRestriction n hn g = (Real.sqrt 2 : ℝ) • halfSpaceSobolevRestriction n g.val := rfl

/-- Ordinary restriction is already injective on the odd subspace. -/
theorem halfSpaceSobolevRestriction_injective_on_odd (n : ℝ³) (hn : ‖n‖ = 1) :
    Function.Injective (fun g : ↥(oddSobolevGraph n) => halfSpaceSobolevRestriction n g.val) := by
  intro g h he
  apply (scaledOddSobolevRestriction n hn).injective
  change (Real.sqrt 2 : ℝ) • halfSpaceSobolevRestriction n g.val =
    (Real.sqrt 2 : ℝ) • halfSpaceSobolevRestriction n h.val
  change halfSpaceSobolevRestriction n g.val = halfSpaceSobolevRestriction n h.val at he
  rw [he]

/-- The closure-valued restriction is injective as well. -/
theorem oddSobolevRestriction_injective (n : ℝ³) (hn : ‖n‖ = 1) :
    Function.Injective (oddSobolevRestriction n hn) := by
  intro g h he
  apply halfSpaceSobolevRestriction_injective_on_odd n hn
  exact congrArg (fun z : HalfSpaceZeroBoundarySpace n => z.val) he

lemma scaledOddSobolevRestriction_mem_zeroBoundaryGraph (n : ℝ³) (hn : ‖n‖ = 1)
    (g : ↥(oddSobolevGraph n)) :
    scaledOddSobolevRestriction n hn g ∈ halfSpaceZeroBoundaryGraph n := by
  rw [scaledOddSobolevRestriction_apply]
  exact ((halfSpaceZeroBoundaryGraph n).restrictScalars ℝ).smul_mem _
    (odd_sobolev_restriction_mem_zeroBoundaryGraph n hn g.val
      ((mem_oddSobolevGraph_iff n g.val).mp g.property))

/-- Scaled restriction takes values in the zero-boundary subspace. -/
theorem range_scaledOddSobolevRestriction_subset (n : ℝ³) (hn : ‖n‖ = 1) :
    Set.range (scaledOddSobolevRestriction n hn) ⊆ halfSpaceZeroBoundaryGraph n := by
  rintro _ ⟨g, rfl⟩
  exact scaledOddSobolevRestriction_mem_zeroBoundaryGraph n hn g

end StrongCoupling.Analysis.Sobolev

end
