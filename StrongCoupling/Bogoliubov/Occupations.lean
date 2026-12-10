module

public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Finsupp.Fintype
public import Mathlib.Data.Nat.Cast.Order.Ring
public import StrongCoupling.Classical.Hessian.Trace

/-!
# Occupation levels below the continuum threshold

An occupation records how many quanta occupy each internal mode. Its energy
is the sum of their frequencies, before adding the Bogoliubov correction.
The positive frequency gap bounds each occupation number. Convergence of
the frequencies to one bounds the support of occupations with energy at
most any fixed `a < 1`. This gives finite sublevel sets.

Successively selecting a lowest unused occupation enumerates all energies
below one with multiplicity. Index zero denotes the vacuum. The first
positive level equals the frequency gap. Each finite initial segment
persists under all sufficiently large mode cutoffs.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter StrongCoupling.Pekar

namespace StrongCoupling.Bogoliubov

/-- Finitely supported occupation numbers of the internal modes. -/
abbrev Occupation := ℕ →₀ ℕ

/-- Total number of occupied quanta. -/
def occupationNumber (m : Occupation) : ℕ := m.sum (fun _ k => k)

/-- Energy from the internal modes, without the Bogoliubov correction. -/
def occupationEnergy (m : Occupation) : ℝ :=
  m.sum (fun j k => internalModeFrequency j * k)

lemma occupationEnergy_nonneg (m : Occupation) : 0 ≤ occupationEnergy m :=
  Finsupp.sum_nonneg (fun j _ => mul_nonneg (le_of_lt (internalModeFrequency_pos j)) (Nat.cast_nonneg _))

lemma occupationEnergy_coordinate_le (m : Occupation) (j : ℕ) :
    internalModeFrequency j * m j ≤ occupationEnergy m := by
  classical
  by_cases hj : j ∈ m.support
  · exact Finset.single_le_sum
      (fun i _ => mul_nonneg (internalModeFrequency_pos i).le (Nat.cast_nonneg _)) hj
  · rw [Finsupp.notMem_support_iff.mp hj, Nat.cast_zero, mul_zero]
    exact occupationEnergy_nonneg m

lemma occupationEnergy_number_bounds (m : Occupation) :
    internalHessianFrequency * occupationNumber m ≤ occupationEnergy m ∧
      occupationEnergy m ≤ occupationNumber m := by
  classical
  change _ ≤ ∑ j ∈ m.support, internalModeFrequency j * (m j : ℝ) ∧ _
  have hn : (occupationNumber m : ℝ) = ∑ j ∈ m.support, (m j : ℝ) := by
    simp [occupationNumber, Finsupp.sum]
  rw [hn, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_right (internalModeFrequency_ge_gap j) (Nat.cast_nonneg _))
  · exact Finset.sum_le_sum (fun j _ => by
      simpa using mul_le_mul_of_nonneg_right (le_of_lt (internalModeFrequency_lt_one j)) (Nat.cast_nonneg (m j)))

@[simp] lemma occupationEnergy_zero : occupationEnergy 0 = 0 := by
  simp [occupationEnergy]

@[simp] lemma occupationEnergy_single (j k : ℕ) :
    occupationEnergy (Finsupp.single j k) = internalModeFrequency j * k := by
  classical
  simp [occupationEnergy]

/-- Subthreshold energy constrains both the number of active modes and every
occupation number, hence admits only finitely many occupations. -/
theorem occupationEnergy_finite_sublevel (a : ℝ) (ha : a < 1) :
    Set.Finite {m : Occupation | occupationEnergy m ≤ a} := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_order.1 internalModeFrequency_tendsto_one).1 a ha)
  obtain ⟨B, hB⟩ := exists_nat_gt (a / internalHessianFrequency)
  have hcoord (m : Occupation) (hm : occupationEnergy m ≤ a) (j : ℕ) : m j < B := by
    have hh := (occupationEnergy_coordinate_le m j).trans hm
    have hmul : internalHessianFrequency * (m j : ℝ) ≤ a :=
      (mul_le_mul_of_nonneg_right (internalModeFrequency_ge_gap j) (Nat.cast_nonneg _)).trans hh
    have hb : (m j : ℝ) < B :=
      (le_div_iff₀ internalHessianFrequency_pos).2 (by simpa [mul_comm] using hmul) |>.trans_lt hB
    exact_mod_cast hb
  have htail (m : Occupation) (hm : occupationEnergy m ≤ a) (j : ℕ) (hj : N ≤ j) : m j = 0 := by
    by_contra hn
    have hone : (1 : ℝ) ≤ m j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hh := (mul_le_mul_of_nonneg_left hone (le_of_lt (internalModeFrequency_pos j))).trans
      ((occupationEnergy_coordinate_le m j).trans hm)
    rw [mul_one] at hh
    exact (hN j hj).not_ge hh
  let enc : {m : Occupation // occupationEnergy m ≤ a} → (Fin N → Fin B) :=
    fun m j => ⟨m.val j, hcoord m.val m.property j⟩
  have hinj : Function.Injective enc := by
    intro m p h
    apply Subtype.ext
    apply Finsupp.ext
    intro j
    by_cases hj : j < N
    · exact congrArg Fin.val (congrFun h ⟨j, hj⟩)
    · rw [htail m.val m.property j (Nat.le_of_not_gt hj), htail p.val p.property j (Nat.le_of_not_gt hj)]
  have : Finite {m : Occupation // occupationEnergy m ≤ a} :=
    Finite.of_injective enc hinj
  exact Set.toFinite _

lemma occupationEnergy_eq_zero_iff (m : Occupation) :
    occupationEnergy m = 0 ↔ m = 0 := by
  classical
  constructor
  · intro h
    apply Finsupp.ext
    intro j
    have hx := occupationEnergy_coordinate_le m j
    rw [h] at hx
    have hz : (m j : ℝ) = 0 := by
      nlinarith [internalModeFrequency_pos j, (Nat.cast_nonneg (m j) : (0 : ℝ) ≤ m j)]
    simpa using hz
  · rintro rfl
    exact occupationEnergy_zero

lemma occupationEnergy_nonvacuum (m : Occupation) (hm : m ≠ 0) :
    internalHessianFrequency ≤ occupationEnergy m := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
    by_contra h
    push Not at h
    exact hm (Finsupp.ext h)
  have hh : (1 : ℝ) ≤ m j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
  calc
    internalHessianFrequency ≤ internalModeFrequency j := internalModeFrequency_ge_gap j
    _ ≤ internalModeFrequency j * m j := by
      simpa using mul_le_mul_of_nonneg_left hh (le_of_lt (internalModeFrequency_pos j))
    _ ≤ occupationEnergy m := occupationEnergy_coordinate_le m j

lemma occupationEnergy_first_single :
    occupationEnergy (Finsupp.single 0 1) = internalHessianFrequency := by
  simp [internalModeFrequency_zero]

lemma occupationEnergy_infinite_below_one :
    Set.Infinite {m : Occupation | occupationEnergy m < 1} := by
  have hi : Function.Injective (fun j : ℕ => (Finsupp.single j 1 : Occupation)) :=
    Finsupp.single_left_injective (by decide)
  apply Set.Infinite.mono _ (Set.infinite_range_of_injective hi)
  rintro _ ⟨j, rfl⟩
  simpa using internalModeFrequency_lt_one j

/-- A least unused occupation exists after any finite deletion. -/
lemma exists_nextOccupation (s : Finset Occupation) :
    ∃ m, occupationEnergy m < 1 ∧ m ∉ s ∧
      ∀ p, occupationEnergy p < 1 → p ∉ s →
        occupationEnergy m ≤ occupationEnergy p := by
  classical
  obtain ⟨b, hb, hbs⟩ := occupationEnergy_infinite_below_one.exists_notMem_finset s
  let t := {m : Occupation | occupationEnergy m ≤ occupationEnergy b ∧ m ∉ s}
  have ht : t.Finite := (occupationEnergy_finite_sublevel _ hb).subset (fun _ h => h.1)
  obtain ⟨m, hm, hmin⟩ := Set.exists_min_image t occupationEnergy ht ⟨b, le_rfl, hbs⟩
  refine ⟨m, hm.1.trans_lt hb, hm.2, ?_⟩
  intro p _ hps
  by_cases hp : occupationEnergy p ≤ occupationEnergy b
  · exact hmin p ⟨hp, hps⟩
  · exact hm.1.trans (le_of_lt (lt_of_not_ge hp))

/-- A lowest energy occupation below one outside the finite set `s`. -/
def nextOccupation (s : Finset Occupation) : Occupation :=
  Classical.choose (exists_nextOccupation s)

lemma nextOccupation_spec (s : Finset Occupation) :
    occupationEnergy (nextOccupation s) < 1 ∧ nextOccupation s ∉ s ∧
      ∀ p, occupationEnergy p < 1 → p ∉ s →
        occupationEnergy (nextOccupation s) ≤ occupationEnergy p :=
  Classical.choose_spec (exists_nextOccupation s)

/-- Occupations selected at indices strictly below `n`. -/
def occupationStage : ℕ → Finset Occupation
  | 0 => ∅
  | n + 1 => insert (nextOccupation (occupationStage n)) (occupationStage n)

/-- The occupation selected at index `n`. Ties between distinct occupations are allowed. -/
def orderedOccupation (n : ℕ) : Occupation :=
  nextOccupation (occupationStage n)

/-- The ordered energy at index `n`, corresponding to Λₙ₊₁ in the manuscript. -/
def occupationLevel (n : ℕ) : ℝ := occupationEnergy (orderedOccupation n)

lemma occupationStage_mono : Monotone occupationStage := by
  classical
  apply monotone_nat_of_le_succ
  intro n
  exact Finset.subset_insert _ _

lemma orderedOccupation_mem_stage {n k : ℕ} (h : n < k) :
    orderedOccupation n ∈ occupationStage k := by
  classical
  apply occupationStage_mono (Nat.succ_le_of_lt h)
  exact Finset.mem_insert_self _ _

lemma orderedOccupation_injective : Function.Injective orderedOccupation := by
  intro n k h
  have hne (i j : ℕ) (hij : i < j) : orderedOccupation i ≠ orderedOccupation j := by
    intro he
    have hh := orderedOccupation_mem_stage hij
    rw [he] at hh
    exact (nextOccupation_spec (occupationStage j)).2.1 hh
  exact le_antisymm (le_of_not_gt (fun hk => hne k n hk h.symm))
    (le_of_not_gt (fun hn => hne n k hn h))

lemma occupationLevel_lt_one (n : ℕ) : occupationLevel n < 1 :=
  (nextOccupation_spec (occupationStage n)).1

lemma orderedOccupation_surjective_subthreshold (m : Occupation)
    (hm : occupationEnergy m < 1) : ∃ n, orderedOccupation n = m := by
  classical
  by_contra hn
  have hnever : ∀ n, m ∉ occupationStage n := by
    intro n
    induction n with
    | zero => simp [occupationStage]
    | succ n ih =>
      simp only [occupationStage, Finset.mem_insert, not_or]
      exact ⟨fun h => hn ⟨n, h.symm⟩, ih⟩
  have hsub : Set.range orderedOccupation ⊆ {p | occupationEnergy p ≤ occupationEnergy m} := by
    rintro _ ⟨n, rfl⟩
    exact (nextOccupation_spec (occupationStage n)).2.2 m hm (hnever n)
  exact (Set.infinite_range_of_injective orderedOccupation_injective)
    ((occupationEnergy_finite_sublevel _ hm).subset hsub)

lemma occupationLevel_monotone : Monotone occupationLevel := by
  intro n k hnk
  apply (nextOccupation_spec (occupationStage n)).2.2
    (orderedOccupation k) (occupationLevel_lt_one k)
  intro hk
  exact (nextOccupation_spec (occupationStage k)).2.1
    (occupationStage_mono hnk hk)

lemma orderedOccupation_zero : orderedOccupation 0 = 0 := by
  apply (occupationEnergy_eq_zero_iff _).1
  apply le_antisymm _ (occupationEnergy_nonneg _)
  have h := (nextOccupation_spec (occupationStage 0)).2.2 0
    (by simp) (by simp [occupationStage])
  exact h.trans_eq occupationEnergy_zero

@[simp] lemma occupationLevel_zero : occupationLevel 0 = 0 := by
  simp [occupationLevel, orderedOccupation_zero]

lemma occupationLevel_one : occupationLevel 1 = internalHessianFrequency := by
  classical
  have hm : orderedOccupation 1 ≠ 0 := by
    rw [← orderedOccupation_zero]
    exact fun h => Nat.one_ne_zero (orderedOccupation_injective h)
  apply le_antisymm _ (occupationEnergy_nonvacuum _ hm)
  have htest : (Finsupp.single 0 1 : Occupation) ∉ occupationStage 1 := by
    change _ ∉ insert (orderedOccupation 0) ∅
    rw [orderedOccupation_zero]
    simp
  have ht := (nextOccupation_spec (occupationStage 1)).2.2
    (Finsupp.single 0 1) (by simpa using internalModeFrequency_lt_one 0) htest
  exact ht.trans_eq occupationEnergy_first_single

lemma occupationLevel_pos {n : ℕ} (hn : 0 < n) : 0 < occupationLevel n := by
  have h := occupationLevel_monotone (Nat.succ_le_of_lt hn)
  rw [occupationLevel_one] at h
  exact internalHessianFrequency_pos.trans_le h

lemma occupationLevel_tendsto_one : Tendsto occupationLevel atTop (nhds 1) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    have hf : Set.Finite {n : ℕ | occupationLevel n ≤ a} :=
      (occupationEnergy_finite_sublevel a ha).preimage
        orderedOccupation_injective.injOn
    obtain ⟨N, hN⟩ := hf.bddAbove
    apply eventually_atTop.2 ⟨N + 1, ?_⟩
    intro n hn
    by_contra h
    have hb := hN (show n ∈ {n : ℕ | occupationLevel n ≤ a} from le_of_not_gt h)
    omega
  · intro a ha
    exact Filter.Eventually.of_forall (fun n => (occupationLevel_lt_one n).trans ha)

/-- Each subthreshold occupation appears once,
with the vacuum first, the gap second, and accumulation at one. -/
theorem orderedOccupationLevels_spec :
    Function.Injective orderedOccupation ∧
    (∀ m, occupationEnergy m < 1 ↔ ∃ n, orderedOccupation n = m) ∧
    Monotone occupationLevel ∧ occupationLevel 0 = 0 ∧
    occupationLevel 1 = internalHessianFrequency ∧
    (∀ n, occupationLevel n < 1) ∧
    Tendsto occupationLevel atTop (nhds 1) := by
  refine ⟨orderedOccupation_injective, ?_, occupationLevel_monotone,
    occupationLevel_zero, occupationLevel_one, occupationLevel_lt_one,
    occupationLevel_tendsto_one⟩
  intro m
  constructor
  · exact orderedOccupation_surjective_subthreshold m
  · rintro ⟨n, rfl⟩
    exact occupationLevel_lt_one n

lemma mem_occupationStage_iff (m : Occupation) (n : ℕ) :
    m ∈ occupationStage n ↔ ∃ k < n, orderedOccupation k = m := by
  classical
  induction n with
  | zero => simp [occupationStage]
  | succ n ih =>
    rw [occupationStage, Finset.mem_insert, ih]
    constructor
    · rintro (h | ⟨k, hk, he⟩)
      · exact ⟨n, Nat.lt_succ_self n, h.symm⟩
      · exact ⟨k, Nat.lt_succ_of_lt hk, he⟩
    · rintro ⟨k, hk, he⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hkn | rfl
      · exact Or.inr ⟨k, hkn, he⟩
      · exact Or.inl he.symm

/-- The lower cutoff inequality also covers occupations of energy at least one. -/
lemma occupationLevel_le_unused (n : ℕ) (m : Occupation)
    (hm : ∀ k < n, orderedOccupation k ≠ m) :
    occupationLevel n ≤ occupationEnergy m := by
  classical
  by_cases he : occupationEnergy m < 1
  · apply (nextOccupation_spec (occupationStage n)).2.2 m he
    rw [mem_occupationStage_iff]
    rintro ⟨k, hk, hkm⟩
    exact hm k hk hkm
  · exact (occupationLevel_lt_one n).le.trans (le_of_not_gt he)

/-- One finite mode cutoff contains every occupation in the first n levels. -/
lemma orderedOccupation_finite_mode_cutoff (n : ℕ) :
    ∃ M : ℕ, ∀ k < n, (orderedOccupation k).support ⊆ Finset.range M := by
  classical
  let s := (Finset.range n).biUnion (fun k => (orderedOccupation k).support)
  refine ⟨s.sup id + 1, ?_⟩
  intro k hk j hj
  apply Finset.mem_range.2
  have hjs : j ∈ s := Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 hk, hj⟩
  have hh : j ≤ s.sup id := Finset.le_sup (f := id) hjs
  omega

/-- The first n occupation weights stabilize in every sufficiently large
finite-mode restriction, with unchanged multiplicities. -/
theorem occupationLevels_finite_mode_stabilization (n : ℕ) :
    ∃ M : ℕ, ∀ L ≥ M,
      (∀ k < n, (orderedOccupation k).support ⊆ Finset.range L) ∧
      (∀ m : Occupation, m.support ⊆ Finset.range L →
        (∀ k < n, orderedOccupation k ≠ m) →
        occupationLevel n ≤ occupationEnergy m) := by
  obtain ⟨M, hM⟩ := orderedOccupation_finite_mode_cutoff n
  refine ⟨M, ?_⟩
  intro L hL
  constructor
  · intro k hk
    exact (hM k hk).trans (Finset.range_mono hL)
  · intro m _ hm
    exact occupationLevel_le_unused n m hm

end StrongCoupling.Bogoliubov
