module

public import MathPhys.QFT.Fock.NumberGraph

/-!
# Fields from the number domain to the number-root domain

Creation and annihilation send the maximal number domain into the
shifted square-root number domain. Their graph bounds follow directly
from sector estimates: creation costs at most `2‖f‖` and annihilation at
most `‖f‖` times the shifted number norm. No formal composition of
unbounded operators is used to assert the output domains.
-/

@[expose] public section

noncomputable section

namespace Fock

theorem creation_number_weight_bound (f : OneParticleSpace) (u : number.domain) (n : ℕ) :
    (((n : ℝ) + 1) + 1) * ‖creationOnRoot f (numberRootInput u) (n + 1)‖ ^ 2 ≤
      (2 * ‖f‖ ^ 2) * ‖numberGraphCoordinates u n‖ ^ 2 := by
  rw [creationOnRoot_succ, numberRootInput_coe, numberGraphCoordinates_norm_sq]
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (creationSector_bound f n ((u : Space) n)) 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hp := mul_le_mul_of_nonneg_left h (show 0 ≤ (n : ℝ) + 1 + 1 by positivity)
  push_cast at hp
  have hq : ((n : ℝ) + 1 + 1) * ((n : ℝ) + 1) ≤ 2 * ((n : ℝ) + 1) ^ 2 := by nlinarith
  have hr := mul_le_mul_of_nonneg_right hq
    (mul_nonneg (sq_nonneg ‖f‖) (sq_nonneg ‖(u : Space) n‖))
  nlinarith [hp, hr]

theorem annihilation_number_weight_bound (f : OneParticleSpace) (u : number.domain) (n : ℕ) :
    ((n : ℝ) + 1) * ‖annihilationOnRoot f (numberRootInput u) n‖ ^ 2 ≤
      ‖f‖ ^ 2 * ‖numberGraphCoordinates u (n + 1)‖ ^ 2 := by
  rw [annihilationOnRoot_apply, numberRootInput_coe, numberGraphCoordinates_norm_sq]
  have h₀ : ‖annihilationSector f n ((u : Space) (n + 1))‖ ≤
      (Real.sqrt (n + 1 : ℕ) * ‖f‖) * ‖(u : Space) (n + 1)‖ :=
    ((annihilationSector f n).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (annihilationSector_norm_le f n) (norm_nonneg _))
  have h := pow_le_pow_left₀ (norm_nonneg _) h₀ 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h
  have hp := mul_le_mul_of_nonneg_left h (show 0 ≤ (n : ℝ) + 1 by positivity)
  push_cast at hp ⊢
  have hq : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1 + 1) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hr := mul_le_mul_of_nonneg_right hq
    (mul_nonneg (sq_nonneg ‖f‖) (sq_nonneg ‖(u : Space) (n + 1)‖))
  nlinarith [hp, hr]

theorem creation_number_mem_shiftedRoot (f : OneParticleSpace) (u : number.domain) :
    creationOnRoot f (numberRootInput u) ∈ (shiftedNumberPower (1 / 2)).domain := by
  rw [shiftedRoot_domain_iff]
  apply (summable_nat_add_iff 1).mp
  have hs := ((lp.memℓp_two_iff_sq _).mp (numberGraphCoordinates u).property).mul_left (2 * ‖f‖ ^ 2)
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (sq_nonneg _)) _ hs
  intro n
  simpa only [Nat.cast_add, Nat.cast_one] using creation_number_weight_bound f u n

theorem annihilation_number_mem_shiftedRoot (f : OneParticleSpace) (u : number.domain) :
    annihilationOnRoot f (numberRootInput u) ∈ (shiftedNumberPower (1 / 2)).domain := by
  rw [shiftedRoot_domain_iff]
  have hs := (summable_nat_add_iff 1).mpr
    ((lp.memℓp_two_iff_sq _).mp (numberGraphCoordinates u).property)
  exact Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (sq_nonneg _))
    (annihilation_number_weight_bound f u) (hs.mul_left (‖f‖ ^ 2))

def creationNumberRoot (f : OneParticleSpace) (u : number.domain) : NumberRoot :=
  ⟨creationOnRoot f (numberRootInput u), numberRoot_domain_eq.ge
    (creation_number_mem_shiftedRoot f u)⟩

def annihilationNumberRoot (f : OneParticleSpace) (u : number.domain) : NumberRoot :=
  ⟨annihilationOnRoot f (numberRootInput u), numberRoot_domain_eq.ge
    (annihilation_number_mem_shiftedRoot f u)⟩

@[simp] theorem creationNumberRoot_coe (f : OneParticleSpace) (u : number.domain) :
    (creationNumberRoot f u : Space) = creationOnRoot f (numberRootInput u) := rfl

@[simp] theorem annihilationNumberRoot_coe (f : OneParticleSpace) (u : number.domain) :
    (annihilationNumberRoot f u : Space) = annihilationOnRoot f (numberRootInput u) := rfl

theorem creationNumberRoot_bound (f : OneParticleSpace) (u : number.domain) :
    ‖shiftedNumberPower (1 / 2) (shiftedRootInput (creationNumberRoot f u))‖ ≤
      2 * ‖f‖ * ‖numberGraphCoordinates u‖ := by
  have hs := ((lp.memℓp_two_iff_sq _).mp (numberGraphCoordinates u).property)
  have hc := (shiftedRoot_domain_iff _).mp (creation_number_mem_shiftedRoot f u)
  have hc' := (summable_nat_add_iff 1).mpr hc
  have hb := hc'.tsum_le_tsum (fun n => by
    simpa only [Nat.cast_add, Nat.cast_one] using creation_number_weight_bound f u n)
    (hs.mul_left (2 * ‖f‖ ^ 2))
  have he : ‖shiftedNumberPower (1 / 2) (shiftedRootInput (creationNumberRoot f u))‖ ^ 2 =
      ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) *
        ‖creationOnRoot f (numberRootInput u) (n + 1)‖ ^ 2 := by
    rw [shiftedRoot_norm_sq]
    change (∑' n : ℕ, ((n : ℝ) + 1) * ‖creationOnRoot f (numberRootInput u) n‖ ^ 2) = _
    rw [hc.tsum_eq_zero_add]
    simp only [creationOnRoot_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]
  rw [tsum_mul_left, ← norm_sq_eq_tsum] at hb
  rw [← he] at hb
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  nlinarith [sq_nonneg (‖f‖ * ‖numberGraphCoordinates u‖)]

theorem annihilationNumberRoot_bound (f : OneParticleSpace) (u : number.domain) :
    ‖shiftedNumberPower (1 / 2) (shiftedRootInput (annihilationNumberRoot f u))‖ ≤
      ‖f‖ * ‖numberGraphCoordinates u‖ := by
  have hs := (lp.memℓp_two_iff_sq _).mp (numberGraphCoordinates u).property
  have hc := (shiftedRoot_domain_iff _).mp (annihilation_number_mem_shiftedRoot f u)
  have hb := hc.tsum_le_tsum (annihilation_number_weight_bound f u)
    (((summable_nat_add_iff 1).mpr hs).mul_left (‖f‖ ^ 2))
  rw [tsum_mul_left] at hb
  have ht : (∑' n : ℕ, ‖numberGraphCoordinates u (n + 1)‖ ^ 2) ≤ ‖numberGraphCoordinates u‖ ^ 2 := by
    rw [norm_sq_eq_tsum, hs.tsum_eq_zero_add]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have h := hb.trans (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [shiftedRoot_norm_sq, mul_pow]
  exact h

end Fock
