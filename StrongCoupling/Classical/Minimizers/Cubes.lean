module

public import StrongCoupling.Analysis.Sobolev.Profiles
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Lattice cubes and localized integration

Half-open unit cubes partition ℝ³. Enlarging them by one unit in each
coordinate gives overlap at most 27. Smooth translates supported in these
larger cubes equal one on the original cubes and share a derivative bound.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set Classical
open scoped ContDiff
open StrongCoupling.Analysis.Sobolev

namespace StrongCoupling.Pekar

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

def latticeCorner (a : Fin 3 → ℤ) : ℝ³ := WithLp.toLp 2 (fun j => (a j : ℝ))

@[simp] lemma latticeCorner_apply (a : Fin 3 → ℤ) (j : Fin 3) :
    latticeCorner a j = (a j : ℝ) := rfl

def latticeCube (a : Fin 3 → ℤ) : Set ℝ³ :=
  {x | ∀ j, (a j : ℝ) ≤ x j ∧ x j < (a j : ℝ) + 1}

def closedLatticeCube (a : Fin 3 → ℤ) : Set ℝ³ :=
  {x | ∀ j, (a j : ℝ) ≤ x j ∧ x j ≤ (a j : ℝ) + 1}

def enlargedLatticeCube (a : Fin 3 → ℤ) : Set ℝ³ :=
  {x | ∀ j, (a j : ℝ) - 1 ≤ x j ∧ x j < (a j : ℝ) + 2}

lemma latticeCube_subset_closed (a : Fin 3 → ℤ) :
    latticeCube a ⊆ closedLatticeCube a := by
  intro x hx j
  exact ⟨(hx j).1, (hx j).2.le⟩

lemma measurableSet_latticeCube (a : Fin 3 → ℤ) :
    MeasurableSet (latticeCube a) := by
  have he : latticeCube a = ⋂ j : Fin 3,
      (fun x : ℝ³ => x j) ⁻¹' Ico (a j : ℝ) ((a j : ℝ) + 1) := by
    ext x
    simp [latticeCube]
  rw [he]
  exact MeasurableSet.iInter fun j => measurableSet_Ico.preimage
    (EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ).continuous.measurable

lemma latticeCube_floor (x : ℝ³) :
    x ∈ latticeCube (fun j => ⌊x j⌋) := by
  intro j
  exact ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

lemma iUnion_latticeCube : (⋃ a : Fin 3 → ℤ, latticeCube a) = univ := by
  apply eq_univ_of_forall
  intro x
  exact mem_iUnion.mpr ⟨fun j => ⌊x j⌋, latticeCube_floor x⟩

lemma pairwiseDisjoint_latticeCube :
    Pairwise (fun a b => Disjoint (latticeCube a) (latticeCube b)) := by
  intro a b hab
  apply disjoint_left.mpr
  intro x ha hb
  apply hab
  funext j
  have hfa := Int.floor_eq_on_Ico (a j) (x j) (ha j)
  have hfb := Int.floor_eq_on_Ico (b j) (x j) (hb j)
  exact hfa.symm.trans hfb

def intervalCutoff (x : ℝ) : ℝ := Real.smoothTransition ((4 - x ^ 2) / 3)

private lemma intervalCutoff_contDiff : ContDiff ℝ ∞ intervalCutoff :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const 3)

private lemma intervalCutoff_nonneg (x : ℝ) : 0 ≤ intervalCutoff x := Real.smoothTransition.nonneg _
private lemma intervalCutoff_le_one (x : ℝ) : intervalCutoff x ≤ 1 := Real.smoothTransition.le_one _

private lemma intervalCutoff_eq_one {x : ℝ} (hx : |x| ≤ 1) : intervalCutoff x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hsq : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
  nlinarith

private lemma intervalCutoff_eq_zero {x : ℝ} (hx : 2 ≤ |x|) : intervalCutoff x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hsq : 4 ≤ x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
  nlinarith

/-- Product of one-dimensional cutoffs centered at the cube midpoint. -/
def unitCubeCutoff (x : ℝ³) : ℝ :=
  ∏ j : Fin 3, intervalCutoff (2 * (x j - 1 / 2))

lemma unitCubeCutoff_contDiff : ContDiff ℝ ∞ unitCubeCutoff := by
  apply contDiff_prod
  intro j hj
  apply intervalCutoff_contDiff.comp
  exact contDiff_const.mul ((EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ).contDiff.sub contDiff_const)

lemma unitCubeCutoff_nonneg (x : ℝ³) : 0 ≤ unitCubeCutoff x :=
  Finset.prod_nonneg fun _ _ => intervalCutoff_nonneg _

lemma unitCubeCutoff_le_one (x : ℝ³) : unitCubeCutoff x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => intervalCutoff_nonneg _)
    (fun _ _ => intervalCutoff_le_one _)

lemma unitCubeCutoff_eq_one {x : ℝ³} (hx : x ∈ closedLatticeCube 0) :
    unitCubeCutoff x = 1 := by
  apply Finset.prod_eq_one
  intro j hj
  apply intervalCutoff_eq_one
  have hxj := hx j
  simp only [Pi.zero_apply, Int.cast_zero] at hxj
  rw [abs_le]
  constructor <;> linarith [hxj.1, hxj.2]

lemma unitCubeCutoff_support : Function.support unitCubeCutoff ⊆
    {x : ℝ³ | ∀ j, x j ∈ Icc (-1 / 2 : ℝ) (3 / 2 : ℝ)} := by
  intro x hx j
  have hne : intervalCutoff (2 * (x j - 1 / 2)) ≠ 0 := by
    intro hz
    apply hx
    exact Finset.prod_eq_zero (Finset.mem_univ j) hz
  have ht : |2 * (x j - 1 / 2)| < 2 := by
    by_contra hn
    exact hne (intervalCutoff_eq_zero (le_of_not_gt hn))
  rw [abs_lt] at ht
  constructor <;> linarith [ht.1, ht.2]

lemma unitCubeCutoff_hasCompactSupport : HasCompactSupport unitCubeCutoff := by
  let e := PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)
  have hk : IsCompact {x : ℝ³ | ∀ j, x j ∈ Icc (-1 / 2 : ℝ) (3 / 2 : ℝ)} := by
    have he : {x : ℝ³ | ∀ j, x j ∈ Icc (-1 / 2 : ℝ) (3 / 2 : ℝ)} =
        e ⁻¹' Set.pi univ (fun _ : Fin 3 => Icc (-1 / 2 : ℝ) (3 / 2 : ℝ)) := by
      ext x
      change (∀ j, x j ∈ Icc (-1 / 2 : ℝ) (3 / 2 : ℝ)) ↔
        ∀ j ∈ (univ : Set (Fin 3)), x j ∈ Icc (-1 / 2 : ℝ) (3 / 2 : ℝ)
      simp only [mem_univ, true_implies]
    rw [he]
    exact e.isCompact_preimage.mpr (isCompact_univ_pi fun _ => isCompact_Icc)
  exact HasCompactSupport.of_support_subset_isCompact hk unitCubeCutoff_support

def cubeCutoff (a : Fin 3 → ℤ) (x : ℝ³) : ℝ :=
  unitCubeCutoff (x - latticeCorner a)

lemma cubeCutoff_contDiff (a : Fin 3 → ℤ) : ContDiff ℝ ∞ (cubeCutoff a) :=
  unitCubeCutoff_contDiff.comp (contDiff_id.sub contDiff_const)

lemma cubeCutoff_hasCompactSupport (a : Fin 3 → ℤ) :
    HasCompactSupport (cubeCutoff a) := by
  change HasCompactSupport (fun x : ℝ³ => unitCubeCutoff (x - latticeCorner a))
  simpa only [Function.comp_def, Homeomorph.coe_addRight, sub_eq_add_neg] using
    unitCubeCutoff_hasCompactSupport.comp_homeomorph
      (Homeomorph.addRight (-latticeCorner a))

def cubeCutoffTest (a : Fin 3 → ℤ) : Test :=
  Test.ofRealFunction (cubeCutoff a)
    (cubeCutoff_contDiff a) (cubeCutoff_hasCompactSupport a)

lemma cubeCutoff_nonneg (a : Fin 3 → ℤ) (x : ℝ³) : 0 ≤ cubeCutoff a x :=
  unitCubeCutoff_nonneg _

lemma cubeCutoff_le_one (a : Fin 3 → ℤ) (x : ℝ³) : cubeCutoff a x ≤ 1 :=
  unitCubeCutoff_le_one _

lemma cubeCutoff_eq_one (a : Fin 3 → ℤ) {x : ℝ³}
    (hx : x ∈ closedLatticeCube a) : cubeCutoff a x = 1 := by
  apply unitCubeCutoff_eq_one
  intro j
  simp only [PiLp.sub_apply, latticeCorner_apply, Pi.zero_apply, Int.cast_zero, zero_add]
  change (0 : ℝ) ≤ x j - (a j : ℝ) ∧ x j - (a j : ℝ) ≤ 1
  constructor <;> linarith [(hx j).1, (hx j).2]

lemma cubeCutoff_support (a : Fin 3 → ℤ) :
    Function.support (cubeCutoff a) ⊆ enlargedLatticeCube a := by
  intro x hx j
  have ht := unitCubeCutoff_support hx j
  simp only [mem_Icc, PiLp.sub_apply, latticeCorner_apply] at ht
  change (-1 / 2 : ℝ) ≤ x j - (a j : ℝ) ∧ x j - (a j : ℝ) ≤ 3 / 2 at ht
  constructor <;> linarith [ht.1, ht.2]

/-- The same global differential bound works for every integer translate. -/
lemma cubeCutoff_derivative_bound : ∃ C : ℝ, 0 ≤ C ∧
    ∀ a : Fin 3 → ℤ, ∀ x : ℝ³, ‖fderiv ℝ (cubeCutoff a) x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (unitCubeCutoff_hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (unitCubeCutoff_contDiff.continuous_fderiv (by simp))
  refine ⟨C, (norm_nonneg (fderiv ℝ unitCubeCutoff 0)).trans (hC 0), ?_⟩
  intro a x
  change ‖fderiv ℝ (fun y => unitCubeCutoff (y - latticeCorner a)) x‖ ≤ C
  rw [fderiv_comp_sub]
  exact hC _

/-- The only possible lower corners of an enlarged cube containing x. -/
def cubeNeighbors (x : ℝ³) : Finset (Fin 3 → ℤ) :=
  Finset.univ.image (fun d : Fin 3 → Fin 3 => fun j => ⌊x j⌋ + (d j : ℕ) - 1)

lemma card_cubeNeighbors_le (x : ℝ³) : (cubeNeighbors x).card ≤ 27 := by
  calc
    _ ≤ (Finset.univ : Finset (Fin 3 → Fin 3)).card := Finset.card_image_le
    _ = 27 := by norm_num

lemma mem_cubeNeighbors_of_mem_enlarged (a : Fin 3 → ℤ) {x : ℝ³}
    (hx : x ∈ enlargedLatticeCube a) : a ∈ cubeNeighbors x := by
  have hb (j : Fin 3) : ⌊x j⌋ - 1 ≤ a j ∧ a j ≤ ⌊x j⌋ + 1 := by
    have hfloor := Int.floor_le (x j)
    have hceil := Int.lt_floor_add_one (x j)
    have hleft : (⌊x j⌋ : ℝ) < ((a j + 2 : ℤ) : ℝ) := by
      push_cast
      linarith [(hx j).2]
    have hright : (a j : ℝ) < ((⌊x j⌋ + 2 : ℤ) : ℝ) := by
      push_cast
      linarith [(hx j).1]
    have hleft' : ⌊x j⌋ < a j + 2 := by exact_mod_cast hleft
    have hright' : a j < ⌊x j⌋ + 2 := by exact_mod_cast hright
    omega
  let d : Fin 3 → Fin 3 := fun j =>
    ⟨(a j - ⌊x j⌋ + 1).toNat, by have := hb j; omega⟩
  apply Finset.mem_image.mpr
  refine ⟨d, Finset.mem_univ _, ?_⟩
  funext j
  change ⌊x j⌋ + ((a j - ⌊x j⌋ + 1).toNat : ℤ) - 1 = a j
  have := hb j
  omega

/-- A point lies in at most 3³ enlarged cubes, independently of the collection. -/
theorem enlargedLatticeCube_overlap (s : Finset (Fin 3 → ℤ)) (x : ℝ³) :
    ∑ a ∈ s, (if x ∈ enlargedLatticeCube a then (1 : ℝ) else 0) ≤ 27 := by
  have hsub : s.filter (fun a => x ∈ enlargedLatticeCube a) ⊆ cubeNeighbors x := by
    intro a ha
    exact mem_cubeNeighbors_of_mem_enlarged a (Finset.mem_filter.mp ha).2
  have hc := (Finset.card_le_card hsub).trans (card_cubeNeighbors_le x)
  simpa only [Finset.sum_boole] using (show
    ((s.filter (fun a => x ∈ enlargedLatticeCube a)).card : ℝ) ≤ 27 by exact_mod_cast hc)

lemma measurableSet_enlargedLatticeCube (a : Fin 3 → ℤ) :
    MeasurableSet (enlargedLatticeCube a) := by
  have he : enlargedLatticeCube a = ⋂ j : Fin 3,
      (fun x : ℝ³ => x j) ⁻¹' Ico ((a j : ℝ) - 1) ((a j : ℝ) + 2) := by
    ext x
    simp only [enlargedLatticeCube, mem_ofPred_eq, mem_iInter, mem_preimage, mem_Ico]
  rw [he]
  exact MeasurableSet.iInter (fun j => measurableSet_Ico.preimage
    (EuclideanSpace.proj j : ℝ³ →L[ℝ] ℝ).continuous.measurable)

/-- Finite sums of local integrals cost at most the overlap factor. -/
theorem sum_integral_enlargedLatticeCube_le
    (s : Finset (Fin 3 → ℤ)) {f : ℝ³ → ℝ}
    (hf : Integrable f volume) (hpos : ∀ᵐ x ∂volume, 0 ≤ f x) :
    (∑ a ∈ s, ∫ x in enlargedLatticeCube a, f x) ≤ 27 * ∫ x, f x := by
  have hi (a : Fin 3 → ℤ) : Integrable ((enlargedLatticeCube a).indicator f) volume :=
    hf.indicator (measurableSet_enlargedLatticeCube a)
  calc
    _ = ∫ x, ∑ a ∈ s, (enlargedLatticeCube a).indicator f x := by
      rw [integral_finsetSum s (fun a _ => hi a)]
      apply Finset.sum_congr rfl
      intro a _
      exact (integral_indicator (measurableSet_enlargedLatticeCube a)).symm
    _ ≤ ∫ x, (27 : ℝ) * f x := by
      apply integral_mono_ae (integrable_finsetSum s (fun a _ => hi a)) (hf.const_mul 27)
      filter_upwards [hpos] with x hx
      calc
        (∑ a ∈ s, (enlargedLatticeCube a).indicator f x) =
            (∑ a ∈ s, if x ∈ enlargedLatticeCube a then (1 : ℝ) else 0) * f x := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro a _
          by_cases ha : x ∈ enlargedLatticeCube a
          · rw [Set.indicator_of_mem ha, ite_eq_left ha, one_mul]
          · rw [Set.indicator_of_notMem ha, ite_eq_right ha, zero_mul]
        _ ≤ 27 * f x := mul_le_mul_of_nonneg_right (enlargedLatticeCube_overlap s x) hx
    _ = _ := integral_const_mul _ _

theorem summable_integral_enlargedLatticeCube
    {f : ℝ³ → ℝ} (hf : Integrable f volume)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ f x) :
    Summable (fun a : Fin 3 → ℤ => ∫ x in enlargedLatticeCube a, f x) := by
  apply summable_of_sum_le
    (fun a => integral_nonneg_of_ae (ae_restrict_of_ae hpos))
  intro s
  exact sum_integral_enlargedLatticeCube_le s hf hpos

theorem tsum_integral_enlargedLatticeCube_le
    {f : ℝ³ → ℝ} (hf : Integrable f volume)
    (hpos : ∀ᵐ x ∂volume, 0 ≤ f x) :
    (∑' a : Fin 3 → ℤ, ∫ x in enlargedLatticeCube a, f x) ≤ 27 * ∫ x, f x := by
  apply Real.tsum_le_of_sum_le (fun a => integral_nonneg_of_ae (ae_restrict_of_ae hpos))
  intro s
  exact sum_integral_enlargedLatticeCube_le s hf hpos

/-- The disjoint half-open lattice cubes decompose the global integral exactly. -/
theorem integral_eq_tsum_latticeCube
    {f : ℝ³ → ℝ} (hf : Integrable f volume) :
    (∫ x, f x) = ∑' a : Fin 3 → ℤ, ∫ x in latticeCube a, f x := by
  have h := integral_iUnion measurableSet_latticeCube
    pairwiseDisjoint_latticeCube hf.integrableOn
  simpa only [iUnion_latticeCube, setIntegral_univ] using h

theorem summable_integral_latticeCube
    {f : ℝ³ → ℝ} (hf : Integrable f volume) :
    Summable (fun a : Fin 3 → ℤ => ∫ x in latticeCube a, f x) :=
  (hasSum_integral_iUnion measurableSet_latticeCube
    pairwiseDisjoint_latticeCube hf.integrableOn).summable

end StrongCoupling.Pekar
