module

public import StrongCoupling.Fock.Occupation.Coefficients

/-!
# Partial number forms in occupation coordinates

Both the norm and mixed pairing of annihilation in one mode are given
by a weighted occupation sum on the entire number-root domain.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open scoped ENNReal InnerProductSpace Classical

namespace Fock

variable {L : Type*}

private theorem sqrt_mul_norm_sq (k : ℕ) (z : ℂ) :
    ‖((Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ) * z‖ ^ 2 = (k + 1 : ℝ) * ‖z‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (by positivity)]

/-- Parseval for one annihilation operator, with the zero-occupation terms restored. -/
theorem occupation_annihilation_number_hasSum (b : HilbertBasis L ℂ OneParticleSpace)
    (j : L) (u : NumberRoot) :
    HasSum (fun m : L →₀ ℕ => (m j : ℝ) * ‖(occupationFockHilbertBasis b).repr u.val m‖ ^ 2)
      (‖annihilationOnRoot (b j) u‖ ^ 2) := by
  have hs := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    ((occupationFockHilbertBasis b).repr
      (annihilationOnRoot (b j) u))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, (occupationFockHilbertBasis b).repr.norm_map,
    occupation_annihilation_number_coefficient, sqrt_mul_norm_sq] at hs
  have hinj : Function.Injective (fun m : L →₀ ℕ => m + Finsupp.single j 1) := by
    intro m n h
    exact add_right_cancel h
  have hoff (m : L →₀ ℕ) (hm : m ∉ Set.range (fun n : L →₀ ℕ => n + Finsupp.single j 1)) :
      (m j : ℝ) * ‖(occupationFockHilbertBasis b).repr u.val m‖ ^ 2 = 0 := by
    have hz : m j = 0 := by
      by_contra hj
      exact hm ⟨m - Finsupp.single j 1, Finsupp.sub_add_single_one_cancel hj⟩
    simp only [hz, Nat.cast_zero, zero_mul]
  apply (hinj.hasSum_iff (f := fun m : L →₀ ℕ => (m j : ℝ) *
      ‖(occupationFockHilbertBasis b).repr u.val m‖ ^ 2)
    (a := ‖annihilationOnRoot (b j) u‖ ^ 2) hoff).mp
  simpa only [Function.comp_def, Finsupp.add_apply, Finsupp.single_eq_same,
    Nat.cast_add, Nat.cast_one] using hs

/-- The squared annihilation norm equals the partial number form. -/
theorem occupation_annihilation_norm_sq (b : HilbertBasis L ℂ OneParticleSpace)
    (j : L) (u : NumberRoot) :
    ‖annihilationOnRoot (b j) u‖ ^ 2 =
      ∑' m : L →₀ ℕ, (m j : ℝ) * ‖(occupationFockHilbertBasis b).repr u.val m‖ ^ 2 :=
  (occupation_annihilation_number_hasSum b j u).tsum_eq.symm

private theorem sqrt_real_inner (x : ℝ) (hx : 0 ≤ x) (z w : ℂ) :
    inner ℂ (((Real.sqrt x : ℝ) : ℂ) * z) (((Real.sqrt x : ℝ) : ℂ) * w) =
      (x : ℂ) * inner ℂ z w := by
  have hs : (((Real.sqrt x : ℝ) : ℂ)) * (((Real.sqrt x : ℝ) : ℂ)) = (x : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hx
  simp only [RCLike.inner_apply', map_mul, Complex.conj_ofReal]
  calc
    _ = ((((Real.sqrt x : ℝ) : ℂ)) * (((Real.sqrt x : ℝ) : ℂ))) *
        ((starRingEnd ℂ) z * w) := by ring
    _ = _ := by rw [hs]

private theorem sqrt_nat_inner (k : ℕ) (z w : ℂ) :
    inner ℂ (((Real.sqrt (k : ℝ) : ℝ) : ℂ) * z) (((Real.sqrt (k : ℝ) : ℝ) : ℂ) * w) =
      (k : ℂ) * inner ℂ z w := by
  simpa using sqrt_real_inner (k : ℝ) (Nat.cast_nonneg k) z w

private theorem sqrt_succ_inner (k : ℕ) (z w : ℂ) :
    inner ℂ (((Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ) * z) (((Real.sqrt (k + 1 : ℝ) : ℝ) : ℂ) * w) =
      ((k + 1 : ℕ) : ℂ) * inner ℂ z w := by
  simpa using sqrt_real_inner (k + 1 : ℝ) (by positivity) z w

private theorem occupation_inner_hasSum (b : HilbertBasis L ℂ OneParticleSpace) (u v : Space) :
    HasSum (fun m : L →₀ ℕ => inner ℂ ((occupationFockHilbertBasis b).repr u m)
      ((occupationFockHilbertBasis b).repr v m)) (inner ℂ u v) := by
  rw [← (occupationFockHilbertBasis b).repr.inner_map_map u v, lp.inner_eq_tsum]
  exact (lp.summable_inner (𝕜 := ℂ) ((occupationFockHilbertBasis b).repr u)
    ((occupationFockHilbertBasis b).repr v)).hasSum

/-- The square-root number pairing in occupation coordinates. -/
theorem occupation_numberRoot_pairing_hasSum (b : HilbertBasis L ℂ OneParticleSpace)
    (u v : NumberRoot) :
    HasSum (fun m : L →₀ ℕ => ((m.sum (fun _ n => n) : ℕ) : ℂ) *
      inner ℂ ((occupationFockHilbertBasis b).repr u.val m) ((occupationFockHilbertBasis b).repr v.val m))
      (inner ℂ (numberPower (1 / 2) u) (numberPower (1 / 2) v)) := by
  have h := occupation_inner_hasSum b (numberPower (1 / 2) u) (numberPower (1 / 2) v)
  simpa only [numberRoot_occupation_coordinate, ← Real.sqrt_eq_rpow, sqrt_nat_inner] using h

/-- Annihilation pairing in one mode, reindexed over positive occupations. -/
theorem occupation_annihilation_pairing_hasSum (b : HilbertBasis L ℂ OneParticleSpace)
    (j : L) (u v : NumberRoot) :
    HasSum (fun m : L →₀ ℕ => (m j : ℂ) *
      inner ℂ ((occupationFockHilbertBasis b).repr u.val m) ((occupationFockHilbertBasis b).repr v.val m))
      (inner ℂ (annihilationOnRoot (b j) u)
        (annihilationOnRoot (b j) v)) := by
  have h := occupation_inner_hasSum b
    (annihilationOnRoot (b j) u)
    (annihilationOnRoot (b j) v)
  simp only [occupation_annihilation_number_coefficient, sqrt_succ_inner] at h
  have hinj : Function.Injective (fun m : L →₀ ℕ => m + Finsupp.single j 1) := by
    intro m n h
    exact add_right_cancel h
  have hoff (m : L →₀ ℕ) (hm : m ∉ Set.range (fun n : L →₀ ℕ => n + Finsupp.single j 1)) :
      (m j : ℂ) * inner ℂ ((occupationFockHilbertBasis b).repr u.val m)
        ((occupationFockHilbertBasis b).repr v.val m) = 0 := by
    have hz : m j = 0 := by
      by_contra hj
      exact hm ⟨m - Finsupp.single j 1, Finsupp.sub_add_single_one_cancel hj⟩
    simp only [hz, Nat.cast_zero, zero_mul]
  apply (hinj.hasSum_iff (f := fun m : L →₀ ℕ => (m j : ℂ) *
      inner ℂ ((occupationFockHilbertBasis b).repr u.val m) ((occupationFockHilbertBasis b).repr v.val m))
    (a := inner ℂ (annihilationOnRoot (b j) u)
      (annihilationOnRoot (b j) v)) hoff).mp
  simpa only [Function.comp_def, Finsupp.add_apply, Finsupp.single_eq_same] using h

end Fock

end
