module

public import MathPhys.Analysis.Operators.Schur
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Tactic.Ring

/-!
# Schur completion of the square

The quadratic form of a Hermitian block operator splits into the Schur
complement form and a translated lower-block form. Positivity of those
two forms therefore implies positivity on the Hilbert direct sum. The
explicit change from the ordinary product norm preserves inverse algebra.
-/

@[expose] public section

noncomputable section

namespace MathPhys.Block

open scoped InnerProductSpace
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- The component sum is the inner product on the Hilbert direct sum.
The bounded inverse algebra above is invariant under its equivalent product norm. -/
def quadratic (A : V →L[ℂ] V) (B : V →L[ℂ] W) (D : W →L[ℂ] W)
    (u : V × W) : ℝ :=
  (⟪u.1, A u.1⟫_ℂ + ⟪u.1, B.adjoint u.2⟫_ℂ +
    ⟪u.2, B u.1⟫_ℂ + ⟪u.2, D u.2⟫_ℂ).re

theorem completion_square (A : V →L[ℂ] V) (B : V →L[ℂ] W)
    (D Di : W →L[ℂ] W) (hD : D.adjoint = D)
    (hDDi : ∀ y, D (Di y) = y) (x : V) (y : W) :
    ⟪x, A x⟫_ℂ + ⟪x, B.adjoint y⟫_ℂ + ⟪y, B x⟫_ℂ + ⟪y, D y⟫_ℂ =
      ⟪x, schurComplement A B.adjoint B Di x⟫_ℂ +
        ⟪y + Di (B x), D (y + Di (B x))⟫_ℂ := by
  have hadj (v w : W) : ⟪v, D w⟫_ℂ = ⟪D v, w⟫_ℂ := by
    rw [← D.adjoint_inner_left, hD]
  have hc : ⟪Di (B x), D y⟫_ℂ = ⟪B x, y⟫_ℂ := by rw [hadj, hDDi]
  have hd : ⟪Di (B x), B x⟫_ℂ = ⟪B x, Di (B x)⟫_ℂ := by
    simpa only [hDDi] using hadj (Di (B x)) (Di (B x))
  simp only [schurComplement_apply, map_add, inner_sub_right,
    inner_add_left, inner_add_right, B.adjoint_inner_right, hDDi]
  rw [hc, hd]
  ring

theorem quadratic_nonnegative (A : V →L[ℂ] V) (B : V →L[ℂ] W)
    (D Di : W →L[ℂ] W) (hD : D.adjoint = D)
    (hDDi : ∀ y, D (Di y) = y)
    (hpD : ∀ y, 0 ≤ (⟪y, D y⟫_ℂ).re)
    (hpS : ∀ x, 0 ≤ (⟪x, schurComplement A B.adjoint B Di x⟫_ℂ).re)
    (u : V × W) : 0 ≤ quadratic A B D u := by
  unfold quadratic
  rw [completion_square A B D Di hD hDDi, Complex.add_re]
  exact add_nonneg (hpS u.1) (hpD (u.2 + Di (B u.1)))
/-- Explicit bounded change from the product norm to the Hilbert direct sum. -/
def hilbertOperator (T : (V × W) →L[ℂ] (V × W)) :
    WithLp 2 (V × W) →L[ℂ] WithLp 2 (V × W) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ V W).symm.toContinuousLinearMap.comp
    (T.comp (WithLp.prodContinuousLinearEquiv 2 ℂ V W).toContinuousLinearMap)

omit [CompleteSpace V] [CompleteSpace W] in
theorem hilbertOperator_comp (T S : (V × W) →L[ℂ] (V × W)) :
    hilbertOperator (T.comp S) =
      (hilbertOperator T).comp (hilbertOperator S) := by
  apply ContinuousLinearMap.ext
  intro u
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ V W
  change e.symm (T (S (e u))) = e.symm (T (e (e.symm (S (e u)))))
  rw [e.apply_symm_apply]

omit [CompleteSpace V] [CompleteSpace W] in
theorem hilbertOperator_id :
    hilbertOperator (.id ℂ (V × W)) = .id ℂ (WithLp 2 (V × W)) := by
  apply ContinuousLinearMap.ext
  intro u
  exact (WithLp.prodContinuousLinearEquiv 2 ℂ V W).symm_apply_apply u

theorem hilbertOperator_inner (A : V →L[ℂ] V) (B : V →L[ℂ] W)
    (D : W →L[ℂ] W) (u : WithLp 2 (V × W)) :
    (⟪u, hilbertOperator (operator A B.adjoint B D) u⟫_ℂ).re =
      quadratic A B D (WithLp.ofLp u) := by
  rw [WithLp.prod_inner_apply]
  change (⟪(WithLp.ofLp u).1, A (WithLp.ofLp u).1 + B.adjoint (WithLp.ofLp u).2⟫_ℂ +
    ⟪(WithLp.ofLp u).2, B (WithLp.ofLp u).1 + D (WithLp.ofLp u).2⟫_ℂ).re = _
  simp only [inner_add_right, quadratic]
  congr 1
  ring

theorem hilbertOperator_nonnegative (A : V →L[ℂ] V) (B : V →L[ℂ] W)
    (D Di : W →L[ℂ] W) (hD : D.adjoint = D)
    (hDDi : ∀ y, D (Di y) = y)
    (hpD : ∀ y, 0 ≤ (⟪y, D y⟫_ℂ).re)
    (hpS : ∀ x, 0 ≤ (⟪x, schurComplement A B.adjoint B Di x⟫_ℂ).re)
    (u : WithLp 2 (V × W)) :
    0 ≤ (⟪u, hilbertOperator (operator A B.adjoint B D) u⟫_ℂ).re := by
  rw [hilbertOperator_inner]
  exact quadratic_nonnegative A B D Di hD hDDi hpD hpS (WithLp.ofLp u)


end MathPhys.Block
