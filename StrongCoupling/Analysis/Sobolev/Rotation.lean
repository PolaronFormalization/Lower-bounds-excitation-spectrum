module

public import MathPhys.Analysis.Fourier.Physical
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.Orthogonal

/-!
# The orthogonal group acts isometrically on H¹
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory
namespace StrongCoupling.Analysis.Sobolev

lemma continuous_orthogonalCoordinates
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³) :
    Continuous (orthogonalCoordinates U) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro β
  obtain ⟨o, rfl⟩ := firstOrderIndexEquiv.surjective β
  cases o with
  | none =>
    simp only [Equiv.symm_apply_apply]
    change Continuous (fun g : Ambient 1 =>
      orthogonalPullback U (g (MultiIndex.zero 1)))
    exact (orthogonalPullback U).continuous.comp
      (PiLp.continuous_apply 2 (fun _ : MultiIndex 1 => L²₃) _)
  | some j =>
    simp only [Equiv.symm_apply_apply]
    change Continuous (fun g : Ambient 1 =>
      ∑ k : Fin 3, (U (axis j)) k • orthogonalPullback U (g (firstIndex k)))
    apply continuous_finsetSum
    intro k _
    exact ((orthogonalPullback U).continuous.comp
      (PiLp.continuous_apply 2 (fun _ : MultiIndex 1 => L²₃)
        (firstIndex k))).const_smul ((U (axis j)) k)

lemma orthogonalCoordinates_test
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (φ : Test) :
    orthogonalCoordinates U (ofTest 1 φ).val =
      (ofTest 1 (Test.compOrthogonal φ U)).val := by
  apply WithLp.ofLp_injective 2
  funext β
  obtain ⟨o, rfl⟩ := firstOrderIndexEquiv.surjective β
  cases o with
  | none =>
    change firstOrderCoordinates _ _ (MultiIndex.zero 1) =
      Test.toLp 2 (testDerivative (MultiIndex.zero 1) _)
    rw [firstOrderCoordinates_zero, testDerivative_zero]
    change orthogonalPullback U (Test.toLp 2
      (testDerivative (MultiIndex.zero 1) φ)) = _
    rw [testDerivative_zero, orthogonalPullback_test]
  | some j =>
    change firstOrderCoordinates _ _ (firstIndex j) =
      Test.toLp 2 (testDerivative (firstIndex j) _)
    rw [firstOrderCoordinates_first, testDerivative_firstIndex]
    change (∑ k : Fin 3, (U (axis j)) k • orthogonalPullback U
      (Test.toLp 2 (testDerivative (firstIndex k) φ))) = _
    simp only [testDerivative_firstIndex]
    exact (orthogonalPullback_test_derivative U φ j).symm

lemma orthogonalCoordinates_mem
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (g : WeakSpace 1) : orthogonalCoordinates U g.val ∈ weakGraph 1 := by
  refine (denseRange_ofTest 1).induction_on
    (p := fun h : WeakSpace 1 =>
      orthogonalCoordinates U h.val ∈ weakGraph 1) g ?_ ?_
  · exact (isClosed_weakGraph 1).preimage
      ((continuous_orthogonalCoordinates U).comp continuous_subtype_val)
  · intro φ
    rw [orthogonalCoordinates_test]
    exact (ofTest 1 _).property

/-- Pullback by a genuine orthogonal map, in the order-one weak graph. -/
def orthogonalPullbackH1
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (g : WeakSpace 1) : WeakSpace 1 :=
  ⟨orthogonalCoordinates U g.val, orthogonalCoordinates_mem U g⟩

lemma orthogonalPullbackH1_norm
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (g : WeakSpace 1) : ‖orthogonalPullbackH1 U g‖ = ‖g‖ :=
  orthogonalCoordinates_norm U g.val

@[simp] lemma orthogonalPullbackH1_zero
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (g : WeakSpace 1) :
    (orthogonalPullbackH1 U g).val (MultiIndex.zero 1) =
      orthogonalPullback U (g.val (MultiIndex.zero 1)) :=
  firstOrderCoordinates_zero _ _

lemma orthogonalPullbackH1_symm_apply
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (g : WeakSpace 1) :
    orthogonalPullbackH1 U (orthogonalPullbackH1 U.symm g) = g := by
  apply weakSpace_zeroth_injective 1
  simp only [orthogonalPullbackH1_zero, orthogonalPullback_symm_apply]

end StrongCoupling.Analysis.Sobolev

end

section

namespace StrongCoupling.Analysis.Sobolev

/-- This assertion is deliberately restricted to order one: the unweighted
multi-index norms at higher orders need not be rotation invariant. -/
def orthogonalIsometry
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³) :
    WeakSpace 1 ≃ₗᵢ[ℂ] WeakSpace 1 where
  toFun := orthogonalPullbackH1 U
  invFun := orthogonalPullbackH1 U.symm
  left_inv g := by
    simpa only [LinearIsometryEquiv.symm_symm] using
      orthogonalPullbackH1_symm_apply U.symm g
  right_inv := orthogonalPullbackH1_symm_apply U
  map_add' g h := by
    apply weakSpace_zeroth_injective 1
    change (orthogonalPullbackH1 U (g + h)).val (MultiIndex.zero 1) =
      (orthogonalPullbackH1 U g).val (MultiIndex.zero 1) +
        (orthogonalPullbackH1 U h).val (MultiIndex.zero 1)
    simp only [orthogonalPullbackH1_zero]
    exact (orthogonalPullback U).map_add _ _
  map_smul' c g := by
    apply weakSpace_zeroth_injective 1
    change (orthogonalPullbackH1 U (c • g)).val (MultiIndex.zero 1) =
      c • (orthogonalPullbackH1 U g).val (MultiIndex.zero 1)
    simp only [orthogonalPullbackH1_zero]
    exact (orthogonalPullback U).map_smul c _
  norm_map' := orthogonalPullbackH1_norm U

@[simp] lemma orthogonalIsometry_zero
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (g : WeakSpace 1) :
    (orthogonalIsometry U g).val (MultiIndex.zero 1) =
      orthogonalPullback U (g.val (MultiIndex.zero 1)) :=
  orthogonalPullbackH1_zero U g

@[simp] lemma orthogonalIsometry_first
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (g : WeakSpace 1) (j : Fin 3) :
    (orthogonalIsometry U g).val (firstIndex j) =
      ∑ k : Fin 3, (U (axis j)) k • orthogonalPullback U (g.val (firstIndex k)) :=
  firstOrderCoordinates_first _ _ j

lemma orthogonalIsometry_test
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (φ : Test) :
    orthogonalIsometry U (ofTest 1 φ) =
      ofTest 1 (Test.compOrthogonal φ U) := by
  apply Subtype.ext
  exact orthogonalCoordinates_test U φ

end StrongCoupling.Analysis.Sobolev

end
