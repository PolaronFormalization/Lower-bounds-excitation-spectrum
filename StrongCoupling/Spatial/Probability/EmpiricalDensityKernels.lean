module
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import StrongCoupling.Spatial.Analysis.RadialIntegrals

@[expose] public section

/-!
# Empirical Density Kernels
-/

section

/-! The literal repeated-index count and pointwise empirical-sum error.
Kernels are actual bounded functions, so diagonal values are controlled.
No Fock-space or cutoff-operator assertion is assumed here. -/
noncomputable section
open Finset
namespace Spatial.Analysis

private abbrev RepeatedPositionPair (k : ℕ) := Σ j : Fin k, Fin j.val

private def repeatedPositionLow {k : ℕ} (p : RepeatedPositionPair k) : Fin k :=
  ⟨p.2.val, p.2.isLt.trans p.1.isLt⟩

private lemma card_repeatedPositionPair (k : ℕ) :
    Fintype.card (RepeatedPositionPair k) = k.choose 2 := by
  calc
    _ = ∑ j : Fin k, j.val := by simp only [Fintype.card_sigma, Fintype.card_fin]
    _ = ∑ j ∈ range k, j := Fin.sum_univ_eq_sum_range (fun j : ℕ => j) k
    _ = _ := by rw [Finset.sum_range_id, Nat.choose_two_right]

private lemma card_fixed_collision_le (k m : ℕ) (p : RepeatedPositionPair k) :
    (univ.filter (fun a : Fin k → Fin m => a (repeatedPositionLow p) = a p.1)).card ≤
      m ^ (k - 1) := by
  classical
  have hij : repeatedPositionLow p ≠ p.1 := ne_of_lt p.2.isLt
  let R : {a : Fin k → Fin m // a (repeatedPositionLow p) = a p.1} →
      ({j : Fin k // j ≠ p.1} → Fin m) := fun a j => a.val j.val
  have hR : Function.Injective R := by
    intro a b hab
    apply Subtype.ext
    funext j
    by_cases hj : j = p.1
    · subst j
      calc
        a.val p.1 = a.val (repeatedPositionLow p) := a.property.symm
        _ = b.val (repeatedPositionLow p) := congrFun hab ⟨_, hij⟩
        _ = b.val p.1 := b.property
    · exact congrFun hab ⟨j, hj⟩
  have hc : Fintype.card {j : Fin k // j ≠ p.1} = k - 1 := by
    simpa only [Fintype.card_fin, Fintype.card_subtype_eq] using
      Fintype.card_subtype_compl (fun j : Fin k => j = p.1)
  have hb := Fintype.card_le_of_injective R hR
  rw [Fintype.card_fun, Fintype.card_fin, hc] at hb
  simpa only [Fintype.card_subtype] using hb

private lemma exists_repeatedPositionPair {k m : ℕ} (a : Fin k → Fin m)
    (ha : ¬ Function.Injective a) :
    ∃ p : RepeatedPositionPair k, a (repeatedPositionLow p) = a p.1 := by
  have hex : ∃ i j, i ≠ j ∧ a i = a j := by
    by_contra hn
    apply ha
    intro i j hij
    by_contra hne
    exact hn ⟨i, j, hne, hij⟩
  obtain ⟨i, j, hij, he⟩ := hex
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact ⟨⟨j, ⟨i.val, hlt⟩⟩, he⟩
  · exact ⟨⟨i, ⟨j.val, hlt⟩⟩, he.symm⟩

/-- Union over unordered position pairs gives the exact source constant.
This also includes the empty and one-position cases. -/
theorem card_noninjective_tuples_le (k m : ℕ) :
    (univ.filter (fun a : Fin k → Fin m => ¬ Function.Injective a)).card ≤
      k.choose 2 * m ^ (k - 1) := by
  classical
  let S : RepeatedPositionPair k → Finset (Fin k → Fin m) :=
    fun p => univ.filter (fun a => a (repeatedPositionLow p) = a p.1)
  have hsub : univ.filter (fun a : Fin k → Fin m => ¬ Function.Injective a) ⊆
      univ.biUnion S := by
    intro a ha
    obtain ⟨p, hp⟩ := exists_repeatedPositionPair a (mem_filter.mp ha).2
    exact mem_biUnion.mpr ⟨p, mem_univ _, mem_filter.mpr ⟨mem_univ _, hp⟩⟩
  calc
    _ ≤ (univ.biUnion S).card := card_le_card hsub
    _ ≤ ∑ p : RepeatedPositionPair k, (S p).card := card_biUnion_le
    _ ≤ ∑ _p : RepeatedPositionPair k, m ^ (k - 1) :=
      sum_le_sum (fun p _ => card_fixed_collision_le k m p)
    _ = k.choose 2 * m ^ (k - 1) := by simp only [sum_const, card_univ,
      nsmul_eq_mul, card_repeatedPositionPair, Nat.cast_id]

/-- The empirical sum uses the actual kernel values on every tuple. -/
def empiricalTupleSum {X : Type*} {k m : ℕ} (F : (Fin k → X) → ℝ) (y : Fin m → X) : ℝ :=
  ∑ a : Fin k → Fin m, F (y ∘ a)

def empiricalDistinctTupleSum {X : Type*} {k m : ℕ}
    (F : (Fin k → X) → ℝ) (y : Fin m → X) : ℝ := by
  classical
  exact ∑ a ∈ univ.filter (fun a : Fin k → Fin m => Function.Injective a), F (y ∘ a)

/-- This bound requires a pointwise bound, including collision diagonals;
an essential supremum would not suffice. -/
theorem abs_empiricalTupleSum_sub_distinct_le {X : Type*} {k m : ℕ}
    (F : (Fin k → X) → ℝ) (y : Fin m → X) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ z, |F z| ≤ C) :
    |empiricalTupleSum F y - empiricalDistinctTupleSum F y| ≤
      (k.choose 2 : ℝ) * (m : ℝ) ^ (k - 1) * C := by
  classical
  have hsplit := sum_filter_add_sum_filter_not (univ : Finset (Fin k → Fin m))
    (fun a => Function.Injective a) (fun a => F (y ∘ a))
  have he : empiricalTupleSum F y - empiricalDistinctTupleSum F y =
      ∑ a ∈ univ.filter (fun a : Fin k → Fin m => ¬ Function.Injective a), F (y ∘ a) := by
    unfold empiricalTupleSum empiricalDistinctTupleSum
    linarith [hsplit]
  rw [he]
  calc
    _ = ‖∑ a ∈ univ.filter (fun a : Fin k → Fin m => ¬ Function.Injective a), F (y ∘ a)‖ :=
      (Real.norm_eq_abs _).symm
    _ ≤ ∑ a ∈ univ.filter (fun a : Fin k → Fin m => ¬ Function.Injective a), ‖F (y ∘ a)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _a ∈ univ.filter (fun a : Fin k → Fin m => ¬ Function.Injective a), C := by
      apply sum_le_sum
      intro a ha
      simpa only [Real.norm_eq_abs] using hF (y ∘ a)
    _ = ((univ.filter (fun a : Fin k → Fin m => ¬ Function.Injective a)).card : ℝ) * C := by
      simp only [sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_noninjective_tuples_le k m) hC

/-- The source's number-cutoff repeated-index estimate, at the literal
configuration level, with α⁻² represented exactly by (α²)⁻¹. -/
theorem empirical_repeatedIndex_error {X : Type*} {k m : ℕ} (hk : 0 < k)
    (F : (Fin k → X) → ℝ) (y : Fin m → X) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ z, |F z| ≤ C) (α C₀ : ℝ) (hα : 0 < α) (hC₀ : 0 ≤ C₀)
    (hcut : (m : ℝ) / α ^ 2 ≤ C₀) :
    |((α ^ 2)⁻¹) ^ k * empiricalTupleSum F y -
      ((α ^ 2)⁻¹) ^ k * empiricalDistinctTupleSum F y| ≤
      (k.choose 2 : ℝ) * C₀ ^ (k - 1) * (α ^ 2)⁻¹ * C := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  let t : ℝ := (α ^ 2)⁻¹
  have ht : 0 ≤ t := inv_nonneg.mpr (sq_nonneg α)
  have htm : t * (m : ℝ) ≤ C₀ := by simpa only [t, div_eq_mul_inv, mul_comm] using hcut
  have hp : (t * (m : ℝ)) ^ n ≤ C₀ ^ n :=
    pow_le_pow_left₀ (mul_nonneg ht (Nat.cast_nonneg m)) htm n
  have hb := abs_empiricalTupleSum_sub_distinct_le F y C hC hF
  have hs := mul_le_mul_of_nonneg_left hb (pow_nonneg ht (n + 1))
  have hp' := mul_le_mul_of_nonneg_left hp
    (show 0 ≤ ((n + 1).choose 2 : ℝ) * t * C by positivity)
  change |t ^ (n + 1) * empiricalTupleSum F y - t ^ (n + 1) * empiricalDistinctTupleSum F y| ≤ _
  rw [← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg ht _)]
  have he : t ^ (n + 1) * (((n + 1).choose 2 : ℝ) * (m : ℝ) ^ n * C) =
      ((n + 1).choose 2 : ℝ) * t * (t * (m : ℝ)) ^ n * C := by
    rw [pow_succ, mul_pow]
    ring
  simp only [Nat.succ_sub_one] at hs ⊢
  rw [he] at hs
  nlinarith [hp']

/-- At degree one there is literally no repeated-index contribution. -/
theorem empiricalTupleSum_eq_distinct_one {X : Type*} {m : ℕ}
    (F : (Fin 1 → X) → ℝ) (y : Fin m → X) :
    empiricalTupleSum F y = empiricalDistinctTupleSum F y := by
  classical
  unfold empiricalTupleSum empiricalDistinctTupleSum
  have hi (a : Fin 1 → Fin m) : Function.Injective a :=
    fun i j _ => Subsingleton.elim i j
  rw [filter_true_of_mem (fun a _ => hi a)]

end Spatial.Analysis

end
end

section

/-! Change of variables on precisely `Spatial.EuclideanSpace3`
with its retained Euclidean volume. The ball-volume arguments are reused. -/

noncomputable section
open MeasureTheory Metric
open scoped ENNReal Pointwise

namespace Spatial.Analysis
open Spatial.Analysis

theorem space_translation_preserving (b : Spatial.EuclideanSpace3) :
    MeasurePreserving (fun x : Spatial.EuclideanSpace3 => x + b) volume volume :=
  measurePreserving_add_right volume b

theorem space_negation_preserving :
    MeasurePreserving (fun x : Spatial.EuclideanSpace3 => -x) volume volume :=
  (LinearIsometryEquiv.neg ℝ : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3).measurePreserving

/-- A reflection in any selected coordinate, on the actual Euclidean carrier. -/
def coordinateReflection (i : Fin 3) : Spatial.EuclideanSpace3 ≃ₗᵢ[ℝ] Spatial.EuclideanSpace3 :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun j : Fin 3 =>
    if j = i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

theorem coordinateReflection_apply (i j : Fin 3) (x : Spatial.EuclideanSpace3) :
    coordinateReflection i x j = if j = i then -x j else x j := by
  by_cases h : j = i <;> simp [coordinateReflection, h]

theorem coordinateReflection_preserving (i : Fin 3) :
    MeasurePreserving (coordinateReflection i) volume volume :=
  (coordinateReflection i).measurePreserving

theorem space_dilation_map (a : ℝ) (ha : a ≠ 0) :
    Measure.map (fun x : Spatial.EuclideanSpace3 => a • x) volume =
      ENNReal.ofReal ((|a| ^ 3)⁻¹) • volume := by
  simpa [Spatial.EuclideanSpace3, abs_inv, abs_pow] using Measure.map_addHaar_smul
    (volume : Measure Spatial.EuclideanSpace3) ha

theorem space_dilation_measure (a : ℝ) (s : Set Spatial.EuclideanSpace3) :
    volume (a • s) = ENNReal.ofReal (|a| ^ 3) * volume s := by
  simpa [Spatial.EuclideanSpace3, abs_pow] using Measure.addHaar_smul (volume : Measure Spatial.EuclideanSpace3) a s

theorem space_lintegral_dilation (f : Spatial.EuclideanSpace3 → ℝ≥0∞) (hf : Measurable f)
    (a : ℝ) (ha : a ≠ 0) :
    (∫⁻ x : Spatial.EuclideanSpace3, f (a • x)) =
      ENNReal.ofReal ((|a| ^ 3)⁻¹) * ∫⁻ y : Spatial.EuclideanSpace3, f y := by
  rw [← lintegral_map hf (measurable_const_smul a), space_dilation_map a ha,
    lintegral_smul_measure, smul_eq_mul]

theorem space_lintegral_affine (f : Spatial.EuclideanSpace3 → ℝ≥0∞) (hf : Measurable f)
    (a : ℝ) (ha : a ≠ 0) (b : Spatial.EuclideanSpace3) :
    (∫⁻ x : Spatial.EuclideanSpace3, f (a • x + b)) =
      ENNReal.ofReal ((|a| ^ 3)⁻¹) * ∫⁻ y : Spatial.EuclideanSpace3, f y := by
  rw [space_lintegral_dilation (fun y => f (y + b))
    (hf.comp (measurable_id.add measurable_const)) a ha,
    lintegral_add_right_eq_self]

theorem space_integral_affine (f : Spatial.EuclideanSpace3 → ℂ) (a : ℝ) (b : Spatial.EuclideanSpace3) :
    (∫ x : Spatial.EuclideanSpace3, f (a • x + b)) = (|a| ^ 3)⁻¹ • ∫ y : Spatial.EuclideanSpace3, f y := by
  have h := Measure.integral_comp_smul (volume : Measure Spatial.EuclideanSpace3)
    (fun y => f (y + b)) a
  simpa [Spatial.EuclideanSpace3, abs_inv, abs_pow, integral_add_right_eq_self] using h

theorem space_unitBallVolume_pos : 0 < Spatial.Analysis.unitBallVolume :=
  Spatial.Analysis.unitBallVolume_pos

theorem space_unitBallVolume_finite : volume (ball (0 : Spatial.EuclideanSpace3) 1) < ∞ :=
  measure_ball_lt_top

theorem space_ball_volume (x : Spatial.EuclideanSpace3) (r : ℝ) (hr : 0 < r) :
    volume (ball x r) = ENNReal.ofReal (Spatial.Analysis.unitBallVolume * r ^ 3) := by
  rw [Measure.addHaar_ball_center (volume : Measure Spatial.EuclideanSpace3)]
  exact Spatial.Analysis.spaceBallVolume r hr

theorem space_sphere_volume (r : ℝ) : volume (sphere (0 : Spatial.EuclideanSpace3) r) = 0 :=
  Spatial.Analysis.spaceSphereVolume r

theorem space_closedBall_volume (r : ℝ) (hr : 0 < r) :
    volume (closedBall (0 : Spatial.EuclideanSpace3) r) =
      ENNReal.ofReal (Spatial.Analysis.unitBallVolume * r ^ 3) :=
  Spatial.Analysis.spaceClosedBallVolume r hr

theorem space_singleton_volume (x : Spatial.EuclideanSpace3) : volume ({x} : Set Spatial.EuclideanSpace3) = 0 :=
  measure_singleton x

end Spatial.Analysis

end
end

section

/-! Actual finite empirical measures and their polynomial observables. Kernel
values on diagonals are retained; no essential-supremum quotient is used. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal Classical
namespace Spatial.Analysis

def empiricalConfigurationMeasure {n : ℕ} (c : ℝ≥0)
    (y : Fin n → Spatial.EuclideanSpace3) : Measure Spatial.EuclideanSpace3 :=
  c • ∑ i : Fin n, Measure.dirac (y i)

instance instIsFiniteMeasureEmpiricalConfigurationMeasure {n : ℕ} (c : ℝ≥0)
    (y : Fin n → Spatial.EuclideanSpace3) : IsFiniteMeasure (empiricalConfigurationMeasure c y) := by
  unfold empiricalConfigurationMeasure
  infer_instance

/-- Literal finite product of the actual atomic empirical measure. -/
theorem pi_empiricalConfigurationMeasure {k n : ℕ} (c : ℝ≥0)
    (y : Fin n → Spatial.EuclideanSpace3) :
    Measure.pi (fun _ : Fin k => empiricalConfigurationMeasure c y) =
      c^k • ∑ a : Fin k → Fin n, Measure.dirac (y ∘ a) := by
  classical
  apply Measure.pi_eq
  intro s hs
  have hrect : MeasurableSet (Set.pi Set.univ s) := MeasurableSet.univ_pi hs
  have hi (a : Fin k → Fin n) :
      (if y ∘ a ∈ Set.pi Set.univ s then (1:ℝ≥0∞) else 0) =
        ∏ j : Fin k, if y (a j) ∈ s j then (1:ℝ≥0∞) else 0 := by
    by_cases h : ∀ j, y (a j) ∈ s j
    · simp [Set.mem_pi,Function.comp_def,h]
    · have hm : y ∘ a ∉ Set.pi Set.univ s := by simpa only [Set.mem_univ_pi,Function.comp_apply] using h
      rw [ite_eq_right hm]
      obtain ⟨j,hj⟩ := not_forall.mp h
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [hj]
  simp only [empiricalConfigurationMeasure,smul_apply,sum_apply,
    Measure.dirac_apply' _ hrect]
  simp_rw [Measure.dirac_apply' _ (hs _)]
  simp only [ENNReal.smul_def,ENNReal.coe_pow,smul_eq_mul,Set.indicator_apply,Pi.one_apply]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Fintype.prod_sum]
  congr 1
  exact Finset.sum_congr rfl (fun a _ => hi a)

/-- Integrating against the actual empirical product includes repeated indices. -/
theorem integral_pi_empiricalConfigurationMeasure {k n : ℕ} (c : ℝ≥0)
    (y : Fin n → Spatial.EuclideanSpace3) (F : (Fin k → Spatial.EuclideanSpace3) → ℝ) :
    (∫ x, F x ∂Measure.pi (fun _ : Fin k => empiricalConfigurationMeasure c y)) =
      (c:ℝ)^k * empiricalTupleSum F y := by
  rw [pi_empiricalConfigurationMeasure,integral_smul_nnreal_measure,
    integral_finsetSum_measure (fun a _ => integrable_dirac (by simp))]
  simp only [integral_dirac,NNReal.coe_pow,NNReal.smul_def,smul_eq_mul,empiricalTupleSum]

/-- The sector observable is Borel even at repeated-coordinate tuples. -/
theorem measurable_empiricalTupleSum {k n : ℕ}
    (F : (Fin k → Spatial.EuclideanSpace3) → ℝ) (hF : Measurable F) :
    Measurable (fun y : Fin n → Spatial.EuclideanSpace3 => empiricalTupleSum F y) := by
  unfold empiricalTupleSum
  exact Finset.measurable_sum _ (fun a _ => hF.comp
    (Measurable.of_eval (fun j => measurable_pi_apply (a j))))

/-- Reindexing spectator particles leaves the observable unchanged. -/
theorem empiricalTupleSum_permutation {k n : ℕ}
    (F : (Fin k → Spatial.EuclideanSpace3) → ℝ)
    (y : Fin n → Spatial.EuclideanSpace3) (σ : Equiv.Perm (Fin n)) :
    empiricalTupleSum F (y ∘ σ) = empiricalTupleSum F y := by
  let e : (Fin k → Fin n) ≃ (Fin k → Fin n) := Equiv.piCongrRight (fun _ => σ)
  exact e.sum_comp (fun a => F (y ∘ a))

theorem abs_empiricalTupleSum_le {k n : ℕ}
    (F : (Fin k → Spatial.EuclideanSpace3) → ℝ)
    (y : Fin n → Spatial.EuclideanSpace3) (A : ℝ) (_hA : 0 ≤ A)
    (hF : ∀ x, |F x| ≤ A) : |empiricalTupleSum F y| ≤ (n:ℝ)^k*A := by
  calc
    _ ≤ ∑ a : Fin k → Fin n, |F (y ∘ a)| := by
      simpa only [empiricalTupleSum,Real.norm_eq_abs] using
        (norm_sum_le (Finset.univ : Finset (Fin k → Fin n)) (fun a => F (y ∘ a)))
    _ ≤ ∑ _a : Fin k → Fin n, A := Finset.sum_le_sum (fun a _ => hF _)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]

/-- The polynomial observable of an actual finite density measure. -/
def densityPolynomialObservable {k : ℕ}
    (F : (Fin k → Spatial.EuclideanSpace3) → ℝ) (ρ : Measure Spatial.EuclideanSpace3) : ℝ :=
  ∫ x, F x ∂Measure.pi (fun _ : Fin k => ρ)

def scaledEmpiricalConfigurationMeasure {n : ℕ} (α : ℝ)
    (y : Fin n → Spatial.EuclideanSpace3) : Measure Spatial.EuclideanSpace3 :=
  empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) y

theorem densityPolynomialObservable_empirical_eq_sum {k n : ℕ} (α : ℝ)
    (F : (Fin k → Spatial.EuclideanSpace3) → ℝ) (y : Fin n → Spatial.EuclideanSpace3) :
    densityPolynomialObservable F (scaledEmpiricalConfigurationMeasure α y) =
      ((α^2)⁻¹)^k * empiricalTupleSum F y := by
  have hi := integral_pi_empiricalConfigurationMeasure (Real.toNNReal ((α^2)⁻¹)) y F
  simpa only [densityPolynomialObservable,scaledEmpiricalConfigurationMeasure,Real.coe_toNNReal _ (inv_nonneg.mpr (sq_nonneg _))] using hi

theorem measurable_densityPolynomialObservable_empirical {k n : ℕ} (α : ℝ)
    (F : (Fin k → Spatial.EuclideanSpace3) → ℝ) (hF : Measurable F) :
    Measurable (fun y : Fin n → Spatial.EuclideanSpace3 =>
      densityPolynomialObservable F (scaledEmpiricalConfigurationMeasure α y)) := by
  simp_rw [densityPolynomialObservable_empirical_eq_sum]
  exact measurable_const.mul (measurable_empiricalTupleSum F hF)

theorem densityPolynomialObservable_empirical_permutation {k n : ℕ} (α : ℝ)
    (F : (Fin k → Spatial.EuclideanSpace3) → ℝ) (y : Fin n → Spatial.EuclideanSpace3)
    (σ : Equiv.Perm (Fin n)) :
    densityPolynomialObservable F (scaledEmpiricalConfigurationMeasure α (y ∘ σ)) =
      densityPolynomialObservable F (scaledEmpiricalConfigurationMeasure α y) := by
  simp only [densityPolynomialObservable_empirical_eq_sum,empiricalTupleSum_permutation]

theorem densityPolynomialObservable_empirical_abs_le {k n : ℕ} (α : ℝ)
    (F : (Fin k → Spatial.EuclideanSpace3) → ℝ) (y : Fin n → Spatial.EuclideanSpace3)
    (A : ℝ) (hA : 0 ≤ A) (hF : ∀ x, |F x| ≤ A) :
    |densityPolynomialObservable F (scaledEmpiricalConfigurationMeasure α y)| ≤
      A*((n:ℝ)/α^2)^k := by
  rw [densityPolynomialObservable_empirical_eq_sum,abs_mul,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (sq_nonneg _)) _)]
  calc
    _ ≤ ((α^2)⁻¹)^k*((n:ℝ)^k*A) := mul_le_mul_of_nonneg_left
      (abs_empiricalTupleSum_le F y A hA hF) (pow_nonneg (inv_nonneg.mpr (sq_nonneg _)) _)
    _ = _ := by rw [div_eq_mul_inv,mul_pow]; ring

/-- The full collision estimate for the actual empirical product
integral, with pointwise control of diagonal values. -/
theorem empiricalDensityPolynomial_collision_bound {k n : ℕ} (hk : 0 < k)
    (α C₀ : ℝ) (hα : 0 < α) (hC₀ : 0 ≤ C₀)
    (F : (Fin k → Spatial.EuclideanSpace3) → ℝ) (y : Fin n → Spatial.EuclideanSpace3)
    (A : ℝ) (hA : 0 ≤ A) (hF : ∀ x, |F x| ≤ A)
    (hcut : (n:ℝ)/α^2 ≤ C₀) :
    |densityPolynomialObservable F (scaledEmpiricalConfigurationMeasure α y) -
      ((α^2)⁻¹)^k*empiricalDistinctTupleSum F y| ≤
      (k.choose 2:ℝ)*C₀^(k-1)*(α^2)⁻¹*A := by
  rw [densityPolynomialObservable_empirical_eq_sum]
  exact empirical_repeatedIndex_error hk F y A hA hF α C₀ hα hC₀ hcut

theorem densityPolynomialObservable_empirical_degree_one {n : ℕ} (α : ℝ)
    (F : (Fin 1 → Spatial.EuclideanSpace3) → ℝ) (y : Fin n → Spatial.EuclideanSpace3) :
    densityPolynomialObservable F (scaledEmpiricalConfigurationMeasure α y) =
      (α^2)⁻¹*empiricalDistinctTupleSum F y := by
  rw [densityPolynomialObservable_empirical_eq_sum,empiricalTupleSum_eq_distinct_one,pow_one]

/-- The diagonal kernel is an actual Borel function, including its diagonal. -/
def empiricalDiagonalKernel (x : Fin 2 → Spatial.EuclideanSpace3) : ℝ :=
  if x 0 = x 1 then 1 else 0

theorem measurable_empiricalDiagonalKernel : Measurable empiricalDiagonalKernel := by
  have he : empiricalDiagonalKernel =
      ({x : Fin 2 → Spatial.EuclideanSpace3 | x 0 = x 1}.indicator (fun _ => (1:ℝ))) := by
    funext x
    simp only [empiricalDiagonalKernel,Set.indicator_apply,Set.mem_ofPred_eq]
  rw [he]
  exact measurable_const.indicator ((isClosed_eq (continuous_apply 0) (continuous_apply 1)).measurableSet)

theorem empiricalDiagonalKernel_abs_le (x : Fin 2 → Spatial.EuclideanSpace3) :
    |empiricalDiagonalKernel x| ≤ 1 := by
  unfold empiricalDiagonalKernel
  split_ifs <;> norm_num

/-- Zero in the product-Lebesgue AE class, despite nonzero empirical values. -/
theorem empiricalDiagonalKernel_ae_zero :
    empiricalDiagonalKernel =ᵐ[Measure.pi (fun _ : Fin 2 => (volume : Measure Spatial.EuclideanSpace3))]
      (fun _ => 0) := by
  have hp : ∀ᵐ p : Spatial.EuclideanSpace3 × Spatial.EuclideanSpace3
      ∂(volume : Measure Spatial.EuclideanSpace3).prod volume, p.1 ≠ p.2 := by
    apply (Measure.ae_prod_iff_ae_ae (isClosed_eq continuous_fst continuous_snd).isOpen_compl.measurableSet).mpr
    exact Filter.Eventually.of_forall (fun x => (volume.ae_ne x).mono (fun y hy => Ne.symm hy))
  have hπ := (measurePreserving_piFinTwo (fun _ : Fin 2 =>
    (volume : Measure Spatial.EuclideanSpace3))).quasiMeasurePreserving.ae hp
  filter_upwards [hπ] with x hx
  change x 0 ≠ x 1 at hx
  simp only [empiricalDiagonalKernel,ite_eq_right hx]

theorem empiricalDiagonalKernel_one_particle :
    densityPolynomialObservable empiricalDiagonalKernel
      (scaledEmpiricalConfigurationMeasure 1 (fun _ : Fin 1 => (0 : Spatial.EuclideanSpace3))) = 1 := by
  rw [densityPolynomialObservable_empirical_eq_sum]
  simp [empiricalTupleSum,empiricalDiagonalKernel]

/-- In degree one, Lebesgue-AE changes of the kernel DO preserve the actual
sector multiplier's product-Lebesgue AE class. -/
theorem oneBodySectorSum_congr_ae {n : ℕ} (f g : Spatial.EuclideanSpace3 → ℝ)
    (hfg : f =ᵐ[(volume : Measure Spatial.EuclideanSpace3)] g) :
    (fun y : Fin n → Spatial.EuclideanSpace3 => ∑ i : Fin n, f (y i)) =ᵐ[
      Measure.pi (fun _ : Fin n => (volume : Measure Spatial.EuclideanSpace3))]
      (fun y => ∑ i : Fin n, g (y i)) := by
  have hi (i : Fin n) : (fun y : Fin n → Spatial.EuclideanSpace3 => f (y i)) =ᵐ[
      Measure.pi (fun _ : Fin n => (volume : Measure Spatial.EuclideanSpace3))] (fun y => g (y i)) :=
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure Spatial.EuclideanSpace3)) i).ae hfg
  filter_upwards [ae_all_iff.mpr hi] with y hy
  exact Finset.sum_congr rfl (fun i _ => hy i)

end Spatial.Analysis

end
end
