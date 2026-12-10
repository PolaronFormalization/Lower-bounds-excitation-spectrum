module

public import MathPhys.Analysis.Fourier.Physical
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import StrongCoupling.Analysis.Sobolev

/-!
# Orthogonal changes of variables and gradient energy
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open MeasureTheory Set
open scoped ContDiff
namespace StrongCoupling.Analysis.Sobolev
namespace Test

def compOrthogonal (φ : Test)
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³) : Test :=
  ofFunction (fun x => φ.val (U x))
    ((φ.val.smooth (⊤ : ℕ∞)).comp U.toLinearIsometry.toContinuousLinearMap.contDiff)
    (φ.property.comp_homeomorph U.toHomeomorph)

@[simp] lemma compOrthogonal_apply (φ : Test)
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (x : ℝ³) : (compOrthogonal φ U).val x = φ.val (U x) := rfl

lemma fderiv_compOrthogonal_apply (φ : Test)
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (x v : ℝ³) :
    fderiv ℝ (compOrthogonal φ U).val x v = fderiv ℝ φ.val (U x) (U v) := by
  have hc : HasFDerivAt (fun y : ℝ³ => φ.val (U y))
      ((fderiv ℝ φ.val (U x)).comp U.toLinearIsometry.toContinuousLinearMap) x :=
    φ.val.differentiableAt.hasFDerivAt.comp x U.toLinearIsometry.toContinuousLinearMap.hasFDerivAt
  change fderiv ℝ (fun y : ℝ³ => φ.val (U y)) x v = _
  exact congrArg (fun L : ℝ³ →L[ℝ] ℂ => L v) hc.fderiv

/-- The exact three-coordinate chain rule on the compact core. -/
lemma coordinateDerivative_compOrthogonal_apply (φ : Test)
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (j : Fin 3) (x : ℝ³) :
    (coordinateDerivative j (compOrthogonal φ U)).val x =
      ∑ k : Fin 3, (U (axis j)) k • (coordinateDerivative k φ).val (U x) := by
  rw [coordinateDerivative_apply, fderiv_compOrthogonal_apply]
  have hv : U (axis j) =
      ∑ k : Fin 3, (U (axis j)) k • axis k := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, axis]
      using ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (U (axis j))).symm
  calc
    _ = (fderiv ℝ φ.val (U x))
        (∑ k : Fin 3, (U (axis j)) k • axis k) :=
      congrArg (fun v => fderiv ℝ φ.val (U x) v) hv
    _ = ∑ k : Fin 3, (U (axis j)) k •
        fderiv ℝ φ.val (U x) (axis k) := by rw [map_sum]; simp only [map_smul]
    _ = _ := by simp only [coordinateDerivative_apply]

end Test

/-- Pullback by an orthogonal map on L²(ℝ³). -/
def orthogonalPullback
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³) :
    L²₃ →ₗᵢ[ℂ] L²₃ :=
  Lp.compMeasurePreservingₗᵢ ℂ U (U.measurePreserving)

lemma orthogonalPullback_ae
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (u : L²₃) :
    orthogonalPullback U u =ᵐ[volume] (fun x => u (U x)) :=
  Lp.coeFn_compMeasurePreserving u (U.measurePreserving)

lemma orthogonalPullback_symm_apply
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (u : L²₃) :
    orthogonalPullback U (orthogonalPullback U.symm u) = u := by
  apply Lp.ext
  have hp := (U.measurePreserving).quasiMeasurePreserving.ae
    (orthogonalPullback_ae U.symm u)
  filter_upwards [orthogonalPullback_ae U (orthogonalPullback U.symm u), hp] with x hx hi
  calc
    _ = orthogonalPullback U.symm u (U x) := hx
    _ = u (U.symm (U x)) := hi
    _ = _ := congrArg u (U.symm_apply_apply x)

lemma orthogonalPullback_test
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (φ : Test) :
    orthogonalPullback U (Test.toLp 2 φ) =
      Test.toLp 2 (Test.compOrthogonal φ U) := by
  apply Lp.ext
  have hp := (U.measurePreserving).quasiMeasurePreserving.ae
    (Test.toLp_ae 2 φ)
  filter_upwards [orthogonalPullback_ae U (Test.toLp 2 φ), hp,
    Test.toLp_ae 2 (Test.compOrthogonal φ U)] with x hx hi hc
  calc
    _ = Test.toLp 2 φ (U x) := hx
    _ = φ.val (U x) := hi
    _ = (Test.compOrthogonal φ U).val x := rfl
    _ = _ := hc.symm

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory
open scoped InnerProductSpace
namespace StrongCoupling.Analysis.Sobolev

private lemma orthogonal_gradient_coefficients
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (k l : Fin 3) :
    (∑ j : Fin 3, (U (axis j)) k * (U (axis j)) l) =
      if k = l then 1 else 0 := by
  have h := ((EuclideanSpace.basisFun (Fin 3) ℝ).map U).sum_inner_mul_inner
    (axis k) (axis l)
  simpa [OrthonormalBasis.map_apply, EuclideanSpace.basisFun_apply, axis,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right,
    EuclideanSpace.single, PiLp.single_apply, eq_comm] using h

/-- A genuine real orthogonal change of the three coordinates preserves
their total energy, for any real Hilbert-valued coordinates. -/
theorem sum_norm_sq_orthogonal_gradient_mix
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (z : Fin 3 → F) :
    (∑ j : Fin 3, ‖∑ k : Fin 3, (U (axis j)) k • z k‖ ^ 2) =
      ∑ k : Fin 3, ‖z k‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right]
  calc
    (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        (U (axis j)) k * ((U (axis j)) l * ⟪z k, z l⟫_ℝ)) =
        ∑ k : Fin 3, ∑ l : Fin 3,
          (∑ j : Fin 3, (U (axis j)) k * (U (axis j)) l) *
            ⟪z k, z l⟫_ℝ := by
      simp_rw [← mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = ∑ k : Fin 3, ⟪z k, z k⟫_ℝ := by
      simp only [orthogonal_gradient_coefficients]
      simp

/-- The pointwise complex gradient energy uses real coefficients and the
existing coordinate axes, with no auxiliary matrix carrier. -/
theorem complex_sum_norm_sq_orthogonal_gradient_mix
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³) (z : Fin 3 → ℂ) :
    (∑ j : Fin 3, ‖∑ k : Fin 3, (U (axis j)) k • z k‖ ^ 2) =
      ∑ k : Fin 3, ‖z k‖ ^ 2 :=
  sum_norm_sq_orthogonal_gradient_mix U z

/-- The same finite real-Hilbert identity applies directly to L²
classes; no pointwise representatives or unproved integral interchange occur. -/
theorem l2_sum_norm_sq_orthogonal_gradient_mix
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (u : Fin 3 → L²₃) :
    (∑ j : Fin 3, ‖∑ k : Fin 3, (U (axis j)) k • u k‖ ^ 2) =
      ∑ k : Fin 3, ‖u k‖ ^ 2 :=
  sum_norm_sq_orthogonal_gradient_mix U u

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory
namespace StrongCoupling.Analysis.Sobolev

lemma orthogonalPullback_test_derivative
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (φ : Test) (j : Fin 3) :
    Test.toLp 2 (Test.coordinateDerivative j
      (Test.compOrthogonal φ U)) =
      ∑ k : Fin 3, (U (axis j)) k • orthogonalPullback U
        (Test.toLp 2 (Test.coordinateDerivative k φ)) := by
  apply Lp.ext
  have hterms : ∀ k : Fin 3,
      ((U (axis j)) k • orthogonalPullback U
        (Test.toLp 2 (Test.coordinateDerivative k φ)) :
        L²₃) =ᵐ[volume]
      (fun x => (U (axis j)) k •
        (Test.coordinateDerivative k φ).val (U x)) := by
    intro k
    have hp := (U.measurePreserving).quasiMeasurePreserving.ae
      (Test.toLp_ae 2 (Test.coordinateDerivative k φ))
    filter_upwards [Lp.coeFn_smul ((U (axis j)) k)
      (orthogonalPullback U (Test.toLp 2
        (Test.coordinateDerivative k φ))),
      orthogonalPullback_ae U (Test.toLp 2
        (Test.coordinateDerivative k φ)), hp] with x hs ht hv
    exact hs.trans (congrArg (fun z : ℂ => (U (axis j)) k • z) (ht.trans hv))
  have hsum := (Lp.coeFn_finsetSum Finset.univ (fun k : Fin 3 =>
    (U (axis j)) k • orthogonalPullback U
      (Test.toLp 2 (Test.coordinateDerivative k φ)))).trans
    (eventuallyEq_sum (fun k _ => hterms k))
  filter_upwards [Test.toLp_ae 2
    (Test.coordinateDerivative j (Test.compOrthogonal φ U)),
    hsum] with x hl hr
  exact hl.trans ((Test.coordinateDerivative_compOrthogonal_apply φ U j x).trans hr.symm)

def orthogonalCoordinates
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (g : Ambient 1) : Ambient 1 :=
  firstOrderCoordinates (orthogonalPullback U (g (MultiIndex.zero 1)))
    (fun j => ∑ k : Fin 3, (U (axis j)) k •
      orthogonalPullback U (g (firstIndex k)))

lemma orthogonalCoordinates_norm
    (U : ℝ³ ≃ₗᵢ[ℝ] ℝ³)
    (g : Ambient 1) : ‖orthogonalCoordinates U g‖ = ‖g‖ := by
  have hs : ‖orthogonalCoordinates U g‖ ^ 2 = ‖g‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      sum_firstOrderIndex, sum_firstOrderIndex]
    simp only [orthogonalCoordinates, firstOrderCoordinates_zero,
      firstOrderCoordinates_first, LinearIsometry.norm_map]
    rw [l2_sum_norm_sq_orthogonal_gradient_mix]
    simp only [LinearIsometry.norm_map]
  nlinarith [norm_nonneg (orthogonalCoordinates U g), norm_nonneg g]

end StrongCoupling.Analysis.Sobolev

end
