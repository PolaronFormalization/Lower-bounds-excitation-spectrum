module

public import StrongCoupling.Fock.Occupation.PartialNumber
public import StrongCoupling.Fock.Occupation.Complement
public import MathPhys.QFT.Fock.CCR
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Number and field bounds in an orthonormal basis

Nonnegative summation over modes recovers the full number form. The
canonical commutation relation then controls the field in each mode.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped InnerProductSpace
namespace Fock
variable {L : Type*}

private theorem occupation_count_hasSum (m : L →₀ ℕ) :
    HasSum (fun j : L => (m j : ℝ)) (((m.sum (fun _ n => n) : ℕ) : ℝ)) := by
  classical
  have h : HasSum (fun j : L => (m j : ℝ)) (∑ j ∈ m.support, (m j : ℝ)) :=
    hasSum_sum_of_ne_finset_zero (fun j hj => by
      have hz : m j = 0 := by simpa only [Finsupp.mem_support_iff, not_not] using hj
      rw [hz, Nat.cast_zero])
  simpa only [Finsupp.sum, Nat.cast_sum] using h

/-- The sum of the squared annihilation norms is the number form. -/
theorem occupation_annihilation_sum_hasSum (b : HilbertBasis L ℂ OneParticleSpace)
    (u : NumberRoot) :
    HasSum (fun j : L => ‖annihilationOnRoot (b j) u‖ ^ 2)
      (‖numberPower (1 / 2) u‖ ^ 2) := by
  classical
  let f : (L →₀ ℕ) × L → ℝ := fun p => (p.1 p.2 : ℝ) *
    ‖(occupationFockHilbertBasis b).repr u.val p.1‖ ^ 2
  have hrow (m : L →₀ ℕ) : HasSum (fun j : L => f (m,j))
      ((((m.sum (fun _ n => n) : ℕ) : ℝ)) * ‖(occupationFockHilbertBasis b).repr u.val m‖ ^ 2) :=
    (occupation_count_hasSum m).mul_right _
  have hN := occupationNumberHalf_hasSum b u
  have hs : Summable (fun m : L →₀ ℕ => ∑' j : L, f (m,j)) := by
    have he : (fun m : L →₀ ℕ => ∑' j : L, f (m,j)) =
        (fun m : L →₀ ℕ => (((m.sum (fun _ n => n) : ℕ) : ℝ)) *
          ‖(occupationFockHilbertBasis b).repr u.val m‖ ^ 2) :=
      funext (fun m => (hrow m).tsum_eq)
    rw [he]
    exact hN.summable
  have hf : Summable f :=
    (summable_prod_of_nonneg (fun p => by dsimp [f]; positivity)).mpr
      ⟨fun m => (hrow m).summable, hs⟩
  have he : (∑' p, f p) = ‖numberPower (1 / 2) u‖ ^ 2 :=
    (hf.hasSum.prod_fiberwise hrow).unique hN
  have hprod : HasSum f (‖numberPower (1 / 2) u‖ ^ 2) := by
    rw [← he]
    exact hf.hasSum
  have hswap : HasSum (fun p : L × (L →₀ ℕ) => f p.swap) (‖numberPower (1 / 2) u‖ ^ 2) :=
    (Equiv.prodComm L (L →₀ ℕ)).hasSum_iff.mpr hprod
  exact hswap.prod_fiberwise (fun j => occupation_annihilation_number_hasSum b j u)

/-- The field bound in a normalized mode follows from the creation norm identity. -/
theorem occupation_field_norm_sq_le (b : HilbertBasis L ℂ OneParticleSpace)
    (j : L) (u : NumberRoot) :
    ‖field (b j) u‖ ^ 2 ≤
      4 * ‖annihilationOnRoot (b j) u‖ ^ 2 +
        2 * ‖u.val‖ ^ 2 := by
  let A := annihilationOnRoot (b j) u
  let C := creationOnRoot (b j) u
  have hC := creation_norm_sq (b j) u
  change ‖C‖ ^ 2 = ‖A‖ ^ 2 + ‖b j‖ ^ 2 * ‖u.val‖ ^ 2 at hC
  rw [b.orthonormal.norm_eq_one j, one_pow, one_mul] at hC
  have hfield : field (b j) u = A + C := (field_apply (b j) u).trans (add_comm _ _)
  rw [hfield]
  change ‖A+C‖ ^ 2 ≤ 4 * ‖A‖ ^ 2 + 2 * ‖u.val‖ ^ 2
  have hs := (sq_le_sq₀ (norm_nonneg (A+C))
    (add_nonneg (norm_nonneg A) (norm_nonneg C))).mpr (norm_add_le A C)
  nlinarith [sq_nonneg (‖A‖ - ‖C‖)]

end Fock

end
