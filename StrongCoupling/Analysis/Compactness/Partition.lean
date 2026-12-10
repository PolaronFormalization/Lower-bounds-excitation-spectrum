module

public import StrongCoupling.Analysis.Compactness.Translation
public import Mathlib.Order.Interval.Set.Union
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.NhdsWithin

/-!
# A half-open cubical partition

A uniform mesh divides a half-open cube into disjoint measurable cells. Passing to the
closure of each cell only adds faces of zero volume.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

open StrongCoupling.Analysis.Sobolev

open MeasureTheory Set
namespace StrongCoupling.Analysis.Compactness

/-- The half-open cube with specified lower corner. -/
def halfOpenCoordinateCube (x₀ : ℝ³) (h : ℝ) :
    Set ℝ³ := {x | ∀ j : Fin 3, x j ∈ Ico (x₀ j) (x₀ j + h)}

lemma measurableSet_halfOpenCoordinateCube (x₀ : ℝ³) (h : ℝ) :
    MeasurableSet (halfOpenCoordinateCube x₀ h) := by
  have he : halfOpenCoordinateCube x₀ h =
      ⋂ j : Fin 3, (fun x : ℝ³ => x j) ⁻¹' Ico (x₀ j) (x₀ j + h) := by
    ext x
    simp [halfOpenCoordinateCube]
  rw [he]
  exact MeasurableSet.iInter (fun j => measurableSet_Ico.preimage
    (EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ).continuous.measurable)

lemma closure_halfOpenCoordinateCube (x₀ : ℝ³) (h : ℝ) (hh : 0 < h) :
    closure (halfOpenCoordinateCube x₀ h) = translatedCoordinateCube x₀ h := by
  let e := PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)
  have he : halfOpenCoordinateCube x₀ h =
      e ⁻¹' Set.pi univ (fun j : Fin 3 => Ico (x₀ j) (x₀ j + h)) := by
    ext x
    change (∀ j : Fin 3, x j ∈ Ico (x₀ j) (x₀ j + h)) ↔
      ∀ j ∈ (univ : Set (Fin 3)), x j ∈ Ico (x₀ j) (x₀ j + h)
    simp only [mem_univ, true_implies]
  rw [he, ← e.preimage_closure, closure_pi_set]
  have hi (j : Fin 3) : closure (Ico (x₀ j) (x₀ j + h)) = Icc (x₀ j) (x₀ j + h) :=
    closure_Ico (ne_of_lt (by linarith))
  simp_rw [hi]
  ext x
  simp only [mem_preimage, mem_pi, mem_univ, true_implies]
  exact (mem_translatedCoordinateCube x₀ x h).symm

/-- Every coordinate level hyperplane has zero ℝ³ volume. -/
lemma volume_coordinateLevelSet (j : Fin 3) (c : ℝ) :
    (volume : Measure ℝ³) {x | x j = c} = 0 := by
  let T : ℝ³ →L[ℝ] ℝ := EuclideanSpace.proj j
  have hproper : T.toLinearMap.ker ≠ ⊤ := by
    intro htop
    have hv : EuclideanSpace.single j (1 : ℝ) ∈ T.toLinearMap.ker := by
      rw [htop]
      trivial
    have he := LinearMap.mem_ker.mp hv
    simp [T] at he
  have hn := MeasureTheory.Measure.addHaar_submodule
    (volume : Measure ℝ³) T.toLinearMap.ker hproper
  let v : ℝ³ := EuclideanSpace.single j c
  have he : {x : ℝ³ | x j = c} =
      (fun x : ℝ³ => x - v) ⁻¹' (T.toLinearMap.ker : Set _) := by
    ext x
    change x j = c ↔ T (x - v) = 0
    simp [T, v, sub_eq_zero]
  rw [he, (measurePreserving_sub_right (volume : Measure ℝ³) v).measure_preimage
    T.isClosed_ker.measurableSet.nullMeasurableSet]
  exact hn

/-- Closed and half-open cubes differ only on their finitely many upper faces. -/
lemma halfOpenCoordinateCube_ae_eq_closed (x₀ : ℝ³) (h : ℝ) :
    halfOpenCoordinateCube x₀ h =ᵐ[(volume : Measure ℝ³)]
      translatedCoordinateCube x₀ h := by
  have hj (j : Fin 3) : ∀ᵐ x : ℝ³ ∂volume, x j ≠ x₀ j + h := by
    rw [ae_iff]
    simpa only [not_not] using volume_coordinateLevelSet j (x₀ j + h)
  have hall : ∀ᵐ x : ℝ³ ∂volume, ∀ j : Fin 3, x j ≠ x₀ j + h :=
    ae_all_iff.mpr hj
  filter_upwards [hall] with x hx
  change (∀ j : Fin 3, x j ∈ Ico (x₀ j) (x₀ j + h)) ↔ _
  rw [mem_translatedCoordinateCube]
  constructor
  · intro hmem j
    exact ⟨(hmem j).1, (hmem j).2.le⟩
  · intro hmem j
    exact ⟨(hmem j).1, lt_of_le_of_ne (hmem j).2 (hx j)⟩

/-- Mesh side length, with the positive mesh count stated by the theorems. -/
def mesh (a b : ℝ) (N : ℕ) : ℝ := (b - a) / (N : ℝ)

/-- Actual lower corner for one of the `N³` cells. -/
def lowerCorner (a b : ℝ) (N : ℕ) (i : Fin 3 → Fin N) :
    ℝ³ :=
  WithLp.toLp 2 (fun j => a + (i j : ℝ) * mesh a b N)

/-- One half-open cell in the finite uniform partition. -/
def cell (a b : ℝ) (N : ℕ) (i : Fin 3 → Fin N) :
    Set ℝ³ :=
  halfOpenCoordinateCube (lowerCorner a b N i) (mesh a b N)

lemma mesh_pos (a b : ℝ) (N : ℕ) (hab : a < b) (hN : 0 < N) :
    0 < mesh a b N := div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hN)

private lemma mesh_mul_count (a b : ℝ) (N : ℕ) (hN : 0 < N) :
    (N : ℝ) * mesh a b N = b - a := by
  unfold mesh
  field_simp [(Nat.cast_pos.mpr hN).ne']

lemma measurableSet_cell (a b : ℝ) (N : ℕ) (i : Fin 3 → Fin N) :
    MeasurableSet (cell a b N i) :=
  measurableSet_halfOpenCoordinateCube _ _

lemma closure_cell (a b : ℝ) (N : ℕ) (hab : a < b) (hN : 0 < N)
    (i : Fin 3 → Fin N) :
    closure (cell a b N i) =
      translatedCoordinateCube (lowerCorner a b N i) (mesh a b N) :=
  closure_halfOpenCoordinateCube _ _ (mesh_pos a b N hab hN)

lemma cell_ae_eq_closed (a b : ℝ) (N : ℕ) (i : Fin 3 → Fin N) :
    cell a b N i =ᵐ[(volume : Measure ℝ³)]
      translatedCoordinateCube (lowerCorner a b N i) (mesh a b N) :=
  halfOpenCoordinateCube_ae_eq_closed _ _

lemma volume_cell (a b : ℝ) (N : ℕ) (hab : a < b) (hN : 0 < N)
    (i : Fin 3 → Fin N) :
    (volume : Measure ℝ³) (cell a b N i) =
      ENNReal.ofReal (mesh a b N ^ 3) := by
  rw [measure_congr (cell_ae_eq_closed a b N i)]
  exact volume_translatedCoordinateCube _ _ (mesh_pos a b N hab hN).le

lemma measurableSet_cell_omittedFaces (a b : ℝ) (N : ℕ)
    (hab : a < b) (hN : 0 < N) (i : Fin 3 → Fin N) :
    MeasurableSet (translatedCoordinateCube (lowerCorner a b N i)
      (mesh a b N) \ cell a b N i) := by
  rw [← closure_cell a b N hab hN i]
  exact isClosed_closure.measurableSet.diff (measurableSet_cell a b N i)

lemma volume_cell_omittedFaces (a b : ℝ) (N : ℕ) (i : Fin 3 → Fin N) :
    (volume : Measure ℝ³)
      (translatedCoordinateCube (lowerCorner a b N i) (mesh a b N) \
        cell a b N i) = 0 := by
  have hn : ∀ᵐ x : ℝ³ ∂volume,
      x ∉ translatedCoordinateCube (lowerCorner a b N i) (mesh a b N) \
        cell a b N i := by
    filter_upwards [cell_ae_eq_closed a b N i] with x hx
    simp only [Set.mem_sdiff]
    exact fun h => h.2 (hx.mpr h.1)
  simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.mp hn

/-- Distinct cells are exactly disjoint, including their half-open boundaries. -/
lemma pairwise_disjoint_cell (a b : ℝ) (N : ℕ) (hab : a < b) (hN : 0 < N) :
    Pairwise (fun i k : Fin 3 → Fin N => Disjoint (cell a b N i) (cell a b N k)) := by
  intro i k hik
  apply Set.disjoint_left.mpr
  intro x hxi hxk
  apply hik
  funext j
  apply Fin.ext
  have hi := hxi j
  have hk := hxk j
  change a + (i j : ℝ) * mesh a b N ≤ x j ∧
    x j < a + (i j : ℝ) * mesh a b N + mesh a b N at hi
  change a + (k j : ℝ) * mesh a b N ≤ x j ∧
    x j < a + (k j : ℝ) * mesh a b N + mesh a b N at hk
  have hh := mesh_pos a b N hab hN
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hc : (i j : ℝ) + 1 ≤ (k j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) hh.le]
  · have hc : (k j : ℝ) + 1 ≤ (i j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) hh.le]

/-- Exact coverage by the finite `N³` family of half-open cells. -/
theorem iUnion_cell (a b : ℝ) (N : ℕ) (hab : a < b) (hN : 0 < N) :
    (⋃ i : Fin 3 → Fin N, cell a b N i) =
      {x : ℝ³ | ∀ j : Fin 3, x j ∈ Ico a b} := by
  classical
  have hh := mesh_pos a b N hab hN
  have hcount := mesh_mul_count a b N hN
  ext x
  constructor
  · intro hiUnion
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hiUnion
    intro j
    have hx := hi j
    change a + (i j : ℝ) * mesh a b N ≤ x j ∧
      x j < a + (i j : ℝ) * mesh a b N + mesh a b N at hx
    have hlo : (0 : ℝ) ≤ (i j : ℝ) := by positivity
    have hupper : (i j : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (i j).isLt
    constructor
    · nlinarith [mul_nonneg hlo hh.le]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hupper) hh.le]
  · intro hx
    have hchoose (j : Fin 3) : ∃ i : Fin N,
        x j ∈ Ico (a + (i : ℝ) * mesh a b N)
          (a + (i : ℝ) * mesh a b N + mesh a b N) := by
      have hmem : x j ∈ Ico (a + ((0 : ℕ) : ℝ) * mesh a b N)
          (a + (N : ℝ) * mesh a b N) := by
        simpa only [Nat.cast_zero, zero_mul, add_zero, hcount, add_sub_cancel] using hx j
      have hu := Ico_subset_biUnion_Ico N
        (fun n : ℕ => a + (n : ℝ) * mesh a b N) hmem
      rcases Set.mem_iUnion.mp hu with ⟨n, hn⟩
      rcases Set.mem_iUnion.mp hn with ⟨hn, hxn⟩
      have hnN : n < N := Finset.mem_range.mp hn
      refine ⟨⟨n, hnN⟩, ?_⟩
      convert hxn using 1
      push_cast
      ring_nf
    choose i hi using hchoose
    exact Set.mem_iUnion.mpr ⟨i, hi⟩

end StrongCoupling.Analysis.Compactness
