module

public import MathPhys.Analysis.Operators.NonrealRange
public import MathPhys.Analysis.Operators.Resolvent

/-!
# Nonreal resolvents of self-adjoint operators

Bijectivity of a nonreal shift constructs its algebraic inverse on the
exact operator domain. The imaginary-part estimate makes the ambient
inverse bounded, with norm at most `1 / |Im z|`. Both inverse identities
and actual domain membership are retained in the resolvent theorem.
-/

@[expose] public section

noncomputable section

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The bijective nonreal shift, retaining the actual domain as its source. -/
def nonrealEquiv (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0) :
    A.domain ≃ₗ[ℂ] H :=
  LinearEquiv.ofBijective (A.shift z).toFun (A.shift_bijective_of_nonreal hA z hz)

@[simp] theorem nonrealEquiv_apply (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (z : ℂ) (hz : z.im ≠ 0) (u : A.domain) :
    A.nonrealEquiv hA z hz u = A.shift z u := rfl

theorem nonrealEquiv_inverse_bound (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (z : ℂ) (hz : z.im ≠ 0) (f : H) :
    ‖((A.nonrealEquiv hA z hz).symm f : H)‖ ≤ |z.im|⁻¹ * ‖f‖ := by
  have hs : A.IsFormalAdjoint A := by
    simpa only [isSelfAdjoint_def.mp hA] using LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
  have h := A.shift_inverse_bound hs z hz ((A.nonrealEquiv hA z hz).symm f)
  rw [← A.nonrealEquiv_apply hA z hz, LinearEquiv.apply_symm_apply] at h
  exact h

/-- The bounded everywhere-defined inverse of a nonreal self-adjoint shift. -/
def nonrealResolvent (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0) :
    H →L[ℂ] H :=
  (A.domain.subtype.comp (A.nonrealEquiv hA z hz).symm.toLinearMap).mkContinuous
    |z.im|⁻¹ (A.nonrealEquiv_inverse_bound hA z hz)

@[simp] theorem nonrealResolvent_apply (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (z : ℂ) (hz : z.im ≠ 0) (f : H) :
    A.nonrealResolvent hA z hz f = ((A.nonrealEquiv hA z hz).symm f : H) := rfl

theorem nonrealResolvent_norm_le (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (z : ℂ) (hz : z.im ≠ 0) : ‖A.nonrealResolvent hA z hz‖ ≤ |z.im|⁻¹ :=
  (A.nonrealResolvent hA z hz).opNorm_le_bound (inv_nonneg.mpr (abs_nonneg _))
    (A.nonrealEquiv_inverse_bound hA z hz)

/-- The constructed bounded operator is a two-sided resolvent on the entire domain. -/
theorem nonreal_isResolvent (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (z : ℂ) (hz : z.im ≠ 0) : A.IsResolvent z (A.nonrealResolvent hA z hz) where
  mem_domain f := ((A.nonrealEquiv hA z hz).symm f).property
  left_inv f := by
    change A.nonrealEquiv hA z hz ((A.nonrealEquiv hA z hz).symm f) = f
    exact (A.nonrealEquiv hA z hz).apply_symm_apply f
  right_inv u := by
    change (((A.nonrealEquiv hA z hz).symm (A.nonrealEquiv hA z hz u)) : H) = (u : H)
    rw [LinearEquiv.symm_apply_apply]

theorem exists_nonrealResolvent (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (z : ℂ) (hz : z.im ≠ 0) :
    ∃ R : H →L[ℂ] H, A.IsResolvent z R ∧ ‖R‖ ≤ |z.im|⁻¹ :=
  ⟨A.nonrealResolvent hA z hz, A.nonreal_isResolvent hA z hz,
    A.nonrealResolvent_norm_le hA z hz⟩

end LinearPMap
