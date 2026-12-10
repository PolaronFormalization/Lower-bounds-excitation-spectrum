module

public import MathPhys.Analysis.Fourier.Physical
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Data.Finset.Max
public import Mathlib.MeasureTheory.Function.L2Space
public import StrongCoupling.Analysis.Sobolev
public import StrongCoupling.Analysis.Sobolev.FourierCoordinates

/-!
# Polynomial Fourier weights and the Hᵐ graph

The finite sum of coordinate weights and the radial weight (1 + |k|²)ᵐ control
one another. This gives a single integrability criterion for Hᵐ membership.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MathPhys.L2

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "L²₃" => MathPhys.L2 (EuclideanSpace ℝ (Fin 3)) ℂ MeasureTheory.volume

section

open Finset
namespace StrongCoupling.Analysis.Sobolev

/-- The finite sum of the squared coordinate monomials. -/
def fourierWeight (m : ℕ) (k : ℝ³) : ℝ :=
  ∑ β : MultiIndex m, ‖(coordinateMonomial β k : ℂ)‖ ^ 2

lemma fourierWeight_nonneg (m : ℕ) (k : ℝ³) :
    0 ≤ fourierWeight m k :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma coordinateMonomial_norm_sq {m : ℕ} (β : MultiIndex m)
    (k : ℝ³) :
    ‖(coordinateMonomial β k : ℂ)‖ ^ 2 =
      ∏ j : Fin 3, ((k j) ^ 2) ^ β.val j := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  unfold coordinateMonomial
  rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl (fun j _ => pow_right_comm (k j) (β.val j) 2)

lemma coordinateMonomial_norm_sq_le {m : ℕ} (β : MultiIndex m)
    (k : ℝ³) :
    ‖(coordinateMonomial β k : ℂ)‖ ^ 2 ≤ (1 + ‖k‖ ^ 2) ^ m := by
  have hB : 1 ≤ 1 + ‖k‖ ^ 2 := by nlinarith [sq_nonneg ‖k‖]
  have hj (j : Fin 3) : (k j) ^ 2 ≤ 1 + ‖k‖ ^ 2 := by
    have hn : |k j| ≤ ‖k‖ := by
      simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le k j)
    nlinarith [norm_nonneg k, abs_nonneg (k j), sq_abs (k j)]
  rw [coordinateMonomial_norm_sq]
  calc
    (∏ j : Fin 3, ((k j) ^ 2) ^ β.val j) ≤
        ∏ j : Fin 3, (1 + ‖k‖ ^ 2) ^ β.val j :=
      Finset.prod_le_prod₀ (fun j _ => pow_nonneg (sq_nonneg _) _)
        (fun j _ => pow_le_pow_left₀ (sq_nonneg _) (hj j) _)
    _ = (1 + ‖k‖ ^ 2) ^ β.degree := by rw [Finset.prod_pow_eq_pow_sum]; rfl
    _ ≤ (1 + ‖k‖ ^ 2) ^ m := pow_le_pow_right₀ hB β.property

/-- A dimension-free finite-count upper constant, using exactly the indices. -/
theorem fourierWeight_le (m : ℕ) (k : ℝ³) :
    fourierWeight m k ≤
      (Fintype.card (MultiIndex m) : ℝ) * (1 + ‖k‖ ^ 2) ^ m := by
  unfold fourierWeight
  calc
    _ ≤ ∑ _β : MultiIndex m, (1 + ‖k‖ ^ 2) ^ m :=
      Finset.sum_le_sum (fun β _ => coordinateMonomial_norm_sq_le β k)
    _ = _ := by simp

/-- The pure degree-`m` index on one axis is an element of the carrier. -/
def MultiIndex.pureAxis (m : ℕ) (j : Fin 3) : MultiIndex m :=
  ⟨fun i => if i = j then m else 0, by simp⟩

lemma coordinateMonomial_pureAxis (m : ℕ) (j : Fin 3)
    (k : ℝ³) :
    coordinateMonomial (MultiIndex.pureAxis m j) k = (k j) ^ m := by
  classical
  change (∏ i : Fin 3, (k i) ^ (if i = j then m else 0)) = (k j) ^ m
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · simp

lemma one_le_fourierWeight (m : ℕ) (k : ℝ³) :
    1 ≤ fourierWeight m k := by
  have h := Finset.single_le_sum
    (fun β (_ : β ∈ (Finset.univ : Finset (MultiIndex m))) =>
      sq_nonneg ‖(coordinateMonomial β k : ℂ)‖)
    (Finset.mem_univ (MultiIndex.zero m))
  simpa only [coordinateMonomial, MultiIndex.zero, pow_zero,
    Finset.prod_const_one, Complex.ofReal_one, norm_one, one_pow, fourierWeight] using h

lemma pureAxis_pow_le_fourierWeight (m : ℕ) (j : Fin 3)
    (k : ℝ³) :
    ((k j) ^ 2) ^ m ≤ fourierWeight m k := by
  have h := Finset.single_le_sum
    (fun β (_ : β ∈ (Finset.univ : Finset (MultiIndex m))) =>
      sq_nonneg ‖(coordinateMonomial β k : ℂ)‖)
    (Finset.mem_univ (MultiIndex.pureAxis m j))
  rw [coordinateMonomial_pureAxis, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    pow_right_comm] at h
  exact h

/-- The reverse comparison uses the largest of `1,k₀²,k₁²,k₂²`. Each of its
`m`th powers is one of the pure moments (also when `m = 0`). -/
theorem polynomialWeight_le_fourierWeight (m : ℕ) (k : ℝ³) :
    (1 + ‖k‖ ^ 2) ^ m ≤ (4 : ℝ) ^ m * fourierWeight m k := by
  classical
  let q : Fin 4 → ℝ := ![1, (k 0) ^ 2, (k 1) ^ 2, (k 2) ^ 2]
  obtain ⟨i, _hi, hmax⟩ := Finset.exists_max_image Finset.univ q
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin 4)).Nonempty)
  have hsum : (∑ j : Fin 4, q j) = 1 + ‖k‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [q, Fin.sum_univ_succ]
    ring
  have hB : 1 + ‖k‖ ^ 2 ≤ 4 * q i := by
    rw [← hsum]
    calc
      _ ≤ ∑ _j : Fin 4, q i := Finset.sum_le_sum (fun j hj => hmax j hj)
      _ = _ := by simp
  have hpower : (q i) ^ m ≤ fourierWeight m k := by
    fin_cases i
    · simpa [q] using one_le_fourierWeight m k
    · simpa [q] using
        pureAxis_pow_le_fourierWeight m 0 k
    · simpa [q] using
        pureAxis_pow_le_fourierWeight m 1 k
    · simpa [q] using
        pureAxis_pow_le_fourierWeight m 2 k
  calc
    (1 + ‖k‖ ^ 2) ^ m ≤ (4 * q i) ^ m :=
      pow_le_pow_left₀ (by positivity) hB m
    _ = (4 : ℝ) ^ m * (q i) ^ m := mul_pow _ _ _
    _ ≤ (4 : ℝ) ^ m * fourierWeight m k :=
      mul_le_mul_of_nonneg_left hpower (by positivity)

end StrongCoupling.Analysis.Sobolev

end

section

open MeasureTheory Finset Filter
open scoped Topology
namespace StrongCoupling.Analysis.Sobolev

def polynomialWeight (m : ℕ) (k : ℝ³) : ℝ :=
  (1 + ‖k‖ ^ 2) ^ ((m : ℝ) / 2)

lemma polynomialWeight_nonneg (m : ℕ) (k : ℝ³) :
    0 ≤ polynomialWeight m k := Real.rpow_nonneg (by positivity) _

lemma continuous_polynomialWeight (m : ℕ) : Continuous (polynomialWeight m) :=
  (continuous_const.add (continuous_norm.pow 2)).rpow_const
    (fun k => Or.inl (by positivity : (1 + ‖k‖ ^ 2 : ℝ) ≠ 0))

lemma polynomialWeight_sq (m : ℕ) (k : ℝ³) :
    polynomialWeight m k ^ 2 = (1 + ‖k‖ ^ 2) ^ m := by
  calc
    _ = ((1 + ‖k‖ ^ 2) ^ ((m : ℝ) / 2)) ^ (2 : ℝ) := (Real.rpow_two _).symm
    _ = (1 + ‖k‖ ^ 2) ^ (((m : ℝ) / 2) * 2) :=
      (Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + ‖k‖ ^ 2) _ _).symm
    _ = (1 + ‖k‖ ^ 2) ^ (m : ℝ) := by congr 1; ring
    _ = _ := Real.rpow_natCast _ _

/-- The physical Fourier transform multiplied by the polynomial weight. -/
def weightedFourier (m : ℕ) (u : L²₃)
    (k : ℝ³) : ℂ :=
  (polynomialWeight m k : ℂ) * (physicalFourier ℝ³ ℂ) u k

lemma aestronglyMeasurable_weightedFourier (m : ℕ) (u : L²₃) :
    AEStronglyMeasurable (weightedFourier m u) volume :=
  (Complex.continuous_ofReal.comp (continuous_polynomialWeight m)).aestronglyMeasurable.mul
    (Lp.memLp ((physicalFourier ℝ³ ℂ) u)).aestronglyMeasurable

lemma weightedFourier_norm_sq (m : ℕ) (u : L²₃)
    (k : ℝ³) :
    ‖weightedFourier m u k‖ ^ 2 =
      (1 + ‖k‖ ^ 2) ^ m * ‖(physicalFourier ℝ³ ℂ) u k‖ ^ 2 := by
  rw [weightedFourier, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (polynomialWeight_nonneg m k), mul_pow,
    polynomialWeight_sq]

lemma aestronglyMeasurable_coordinateMoment {m : ℕ} (β : MultiIndex m)
    (u : L²₃) :
    AEStronglyMeasurable (fun k => (coordinateMonomial β k : ℂ) *
      (physicalFourier ℝ³ ℂ) u k) volume :=
  (Complex.continuous_ofReal.comp (continuous_coordinateMonomial β)).aestronglyMeasurable.mul
    (Lp.memLp ((physicalFourier ℝ³ ℂ) u)).aestronglyMeasurable

lemma coordinateMoment_norm_le_weighted {m : ℕ} (β : MultiIndex m)
    (u : L²₃) (k : ℝ³) :
    ‖(coordinateMonomial β k : ℂ) * (physicalFourier ℝ³ ℂ) u k‖ ≤
      ‖weightedFourier m u k‖ := by
  have hb := coordinateMonomial_norm_sq_le β k
  rw [← polynomialWeight_sq] at hb
  have hnorm : ‖(coordinateMonomial β k : ℂ)‖ ≤ polynomialWeight m k := by
    nlinarith [norm_nonneg (coordinateMonomial β k : ℂ),
      polynomialWeight_nonneg m k]
  rw [norm_mul, weightedFourier, norm_mul]
  simp only [Complex.norm_real] at hnorm ⊢
  rw [Real.norm_of_nonneg (polynomialWeight_nonneg m k)]
  exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)

lemma weightedFourier_norm_sq_le_sum (m : ℕ) (u : L²₃)
    (k : ℝ³) :
    ‖weightedFourier m u k‖ ^ 2 ≤ (4 : ℝ) ^ m *
      ∑ β : MultiIndex m,
        ‖(coordinateMonomial β k : ℂ) * (physicalFourier ℝ³ ℂ) u k‖ ^ 2 := by
  rw [weightedFourier_norm_sq]
  have hb := mul_le_mul_of_nonneg_right (polynomialWeight_le_fourierWeight m k)
    (sq_nonneg ‖(physicalFourier ℝ³ ℂ) u k‖)
  unfold fourierWeight at hb
  simpa only [Finset.sum_mul, norm_mul, mul_pow, mul_assoc] using hb

/-- The weighted `L²` condition is equivalent to all the Fourier moments. -/
theorem memLp_weightedFourier_iff (m : ℕ) (u : L²₃) :
    MemLp (weightedFourier m u) 2 volume ↔
      ∀ β : MultiIndex m,
        MemLp (fun k => (coordinateMonomial β k : ℂ) *
          (physicalFourier ℝ³ ℂ) u k) 2 volume := by
  constructor
  · intro hw β
    have hb : ∀ᵐ k ∂(volume : Measure ℝ³),
        ‖(coordinateMonomial β k : ℂ) * (physicalFourier ℝ³ ℂ) u k‖ ≤
          1 * ‖weightedFourier m u k‖ :=
      Eventually.of_forall (fun k => by simpa only [one_mul] using
        (coordinateMoment_norm_le_weighted β u k))
    exact hw.of_le_mul (aestronglyMeasurable_coordinateMoment β u) hb
  · intro hm
    have hi (β : MultiIndex m) : Integrable (fun k =>
        ‖(coordinateMonomial β k : ℂ) * (physicalFourier ℝ³ ℂ) u k‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm
        (aestronglyMeasurable_coordinateMoment β u)).mp (hm β)
    have hsum : Integrable (fun k => ∑ β : MultiIndex m,
        ‖(coordinateMonomial β k : ℂ) * (physicalFourier ℝ³ ℂ) u k‖ ^ 2) volume :=
      integrable_finsetSum Finset.univ (fun β _ => hi β)
    apply (memLp_two_iff_integrable_sq_norm
      (aestronglyMeasurable_weightedFourier m u)).mpr
    apply (hsum.const_mul ((4 : ℝ) ^ m)).mono'
      ((aestronglyMeasurable_weightedFourier m u).norm.pow 2)
    exact Eventually.of_forall (fun k => by
      change ‖‖weightedFourier m u k‖ ^ 2‖ ≤ (4 : ℝ) ^ m *
        ∑ β : MultiIndex m,
          ‖(coordinateMonomial β k : ℂ) * (physicalFourier ℝ³ ℂ) u k‖ ^ 2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact weightedFourier_norm_sq_le_sum m u k)

/-- The exact polynomial-weight characterization of the complex weak Sobolev graph. -/
theorem exists_weakSpace_iff_weightedFourier (m : ℕ) (u : L²₃) :
    (∃ g : WeakSpace m, g.val (MultiIndex.zero m) = u) ↔
      MemLp (fun k => (((1 + ‖k‖ ^ 2) ^ ((m : ℝ) / 2) : ℝ) : ℂ) *
        (physicalFourier ℝ³ ℂ) u k) 2 volume := by
  rw [exists_weakSpace_iff_coordinate_moments]
  exact (memLp_weightedFourier_iff m u).symm

end StrongCoupling.Analysis.Sobolev

end
